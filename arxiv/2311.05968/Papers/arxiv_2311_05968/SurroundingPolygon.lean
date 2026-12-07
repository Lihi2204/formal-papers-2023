module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charalampos Charitos, Ioannis
   Papadoperakis, Georgios Tsapogas, "Geometries on Polygons in the unit disc",
   arXiv:2311.05968, https://arxiv.org/abs/2311.05968. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Geometry.Horofunction.Visual
public import PaperLib.Geometry.Metric.Busemann
public import PaperLib.Geometry.Metric.CatZeroIsometry
public import Papers.arxiv_2311_05968.CurveModels
public import Papers.arxiv_2311_05968.HilbertGeometry
public import Papers.arxiv_2311_05968.ProjectionContinuity

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.Compactness.Compact
import Papers.arxiv_2311_05968.HilbertBoundary

/-!
# Surrounding Convex Polygons and Geodesic Planes `(G1)–(G3)`

Formalizes Section 4 and Subsection 4.1 of Charalampos Charitos, Ioannis Papadoperakis, and
Georgios Tsapogas, *Geometries on Polygons in the unit disc* (`arXiv:2311.05968`), under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2311_05968.exists_surrounding_convexPolygon`: Section 4.1 Lemma — every convex
  polygon $P$ in $\mathbb{D}^2$ with respect to a curve system $\mathcal{C}$ is strictly contained
  (together with $\partial P$) in a surrounding convex polygon $K$ ($\overline{P} \subset K$).
- `Papers.arxiv_2311_05968.GeodesicPlaneG123`,
  `Papers.arxiv_2311_05968.GeodesicPlaneG123.toCurveSystem`,
  `Papers.arxiv_2311_05968.GeodesicPlaneG123.exists_surrounding_convexPolygon`: proper uniquely
  geodesic planes $(X, \rho)$ satisfying `(G1)–(G3)` with visual compactification
  $X \cup \partial X \simeq_t \overline{\mathbb{D}^2}$ and their induced curve system.
-/

public section

open Filter Set Topology
open scoped unitInterval

namespace Papers.arxiv_2311_05968

/-! ### 1. Section 4.1 Lemma: Surrounding Convex Polygon -/

section SurroundingPolygon

private def shiftFin {m : ℕ} (hm : 0 < m) (j : Fin m) (d : ℕ) : Fin m :=
  ⟨(j.val + d) % m, Nat.mod_lt _ hm⟩

private lemma shiftFin_zero {m : ℕ} (hm : 0 < m) (j : Fin m) :
    shiftFin hm j 0 = j := by
  ext; simp [shiftFin, Nat.mod_eq_of_lt j.isLt]

private lemma shiftFin_add {m : ℕ} (hm : 0 < m) (j : Fin m) (a b : ℕ) :
    shiftFin hm (shiftFin hm j a) b = shiftFin hm j (a + b) := by
  ext; simp [shiftFin, Nat.add_assoc]

private lemma shiftFin_self_sub_add {m : ℕ} (hm : 0 < m) (j : Fin m) :
    shiftFin hm (shiftFin hm j (m - 1)) 1 = j := by
  rw [shiftFin_add]; ext; simp only [shiftFin]
  have h1 : j.val + (m - 1 + 1) = j.val + m := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

private lemma shiftFin_eq_iff {m : ℕ} (hm : 0 < m) (j : Fin m) (a b : ℕ) :
    shiftFin hm j a = shiftFin hm j b ↔ a % m = b % m := by
  constructor
  · intro h
    have hv : (j.val + a) % m = (j.val + b) % m := congrArg Fin.val h
    have h1 : (a + j.val) % m = (b + j.val) % m := by rwa [Nat.add_comm a, Nat.add_comm b]
    have h2 : ((a + j.val) + (m - j.val)) % m = ((b + j.val) + (m - j.val)) % m := by
      rw [Nat.add_mod, h1, ← Nat.add_mod]
    have ha : a + j.val + (m - j.val) = a + m := by omega
    have hb : b + j.val + (m - j.val) = b + m := by omega
    rw [ha, hb, Nat.add_mod_right, Nat.add_mod_right] at h2
    exact h2
  · intro h; ext; simp only [shiftFin]; rw [Nat.add_mod, h, ← Nat.add_mod]

private noncomputable def regCirclePt (m : ℕ) (j : Fin m) : CirclePt :=
  ⟨Complex.exp ((-(2 * Real.pi * (j.val : ℝ) / (m : ℝ)) : ℝ) * Complex.I), by
    rw [mem_sphere_zero_iff_norm]
    exact Complex.norm_exp_ofReal_mul_I _⟩

private lemma cwArcLen_regCirclePt_shift {m : ℕ} (hm : 0 < m) (j : Fin m) (d : ℕ) :
    cwArcLen (regCirclePt m j) (regCirclePt m (shiftFin hm j d)) =
      2 * Real.pi * ((d % m : ℕ) : ℝ) / (m : ℝ) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hr_lt : d % m < m := Nat.mod_lt d hm
  have ht_mem : 2 * Real.pi * ((d % m : ℕ) : ℝ) / (m : ℝ) ∈ Ico (0 : ℝ) (2 * Real.pi) := by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_iff₀ hmR]
    have hlt : ((d % m : ℕ) : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hr_lt
    nlinarith [Real.pi_pos]
  symm
  refine eq_cwArcLen_of_mem_Ico ht_mem ?_
  change Complex.exp (Complex.I * ((2 * Real.pi * ((d % m : ℕ) : ℝ) / (m : ℝ) : ℝ) : ℂ)) =
    Complex.exp ((-(2 * Real.pi * (j.val : ℝ) / (m : ℝ)) : ℝ) * Complex.I) /
    Complex.exp ((-(2 * Real.pi * (((j.val + d) % m : ℕ) : ℝ) / (m : ℝ)) : ℝ) * Complex.I)
  rw [← Complex.exp_sub]
  have hmod : (j.val + d) % m = (j.val + d % m) % m := by simp [Nat.add_mod]
  by_cases hlt : j.val + d % m < m
  · have heq : (j.val + d) % m = j.val + d % m := by rw [hmod, Nat.mod_eq_of_lt hlt]
    rw [heq]; congr 1; push_cast; field_simp [hmC]; ring
  · have hge : m ≤ j.val + d % m := le_of_not_gt hlt
    have hlt2 : j.val + d % m - m < m := by omega
    have heq : (j.val + d) % m = j.val + d % m - m := by
      rw [hmod]
      have hsub : j.val + d % m = (j.val + d % m - m) + m := by omega
      conv_lhs => rw [hsub]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
    rw [heq, Nat.cast_sub hge]
    have harg : ((-(2 * Real.pi * (j.val : ℝ) / (m : ℝ)) : ℝ) : ℂ) * Complex.I -
        ((-(2 * Real.pi * (((j.val + d % m : ℕ) : ℝ) - (m : ℝ)) / (m : ℝ)) : ℝ) : ℂ) *
          Complex.I =
        Complex.I * ((2 * Real.pi * ((d % m : ℕ) : ℝ) / (m : ℝ) : ℝ) : ℂ) -
          2 * Real.pi * Complex.I := by
      push_cast; field_simp [hmC]; ring
    rw [harg, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

private lemma regCirclePt_shift_ne {m : ℕ} (hm : 0 < m) (j : Fin m) {d : ℕ}
    (hd : d % m ≠ 0) : regCirclePt m j ≠ regCirclePt m (shiftFin hm j d) := by
  intro heq
  have h0 : cwArcLen (regCirclePt m j) (regCirclePt m (shiftFin hm j d)) = 0 :=
    cwArcLen_eq_zero_iff.mpr heq
  rw [cwArcLen_regCirclePt_shift hm j d] at h0
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hdR : (0 : ℝ) < ((d % m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  have hpos : 0 < 2 * Real.pi * ((d % m : ℕ) : ℝ) / (m : ℝ) := by positivity
  linarith

private lemma regCirclePt_injective {m : ℕ} (hm : 0 < m) :
    Function.Injective (regCirclePt m) := by
  intro j k heq
  set r : ℕ := (k.val + m - j.val) % m
  have hk_eq : k = shiftFin hm j r := by
    ext; simp only [shiftFin, r]
    have hsum : (j.val + (k.val + m - j.val) % m) % m = (j.val + (k.val + m - j.val)) % m := by
      simp [Nat.add_mod]
    rw [hsum, show j.val + (k.val + m - j.val) = k.val + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
  have hr0 : r = 0 := by
    by_contra hne
    have hmod : r % m ≠ 0 := by rwa [Nat.mod_eq_of_lt (Nat.mod_lt _ hm)]
    exact regCirclePt_shift_ne hm j hmod (hk_eq ▸ heq)
  rw [hk_eq, hr0, shiftFin_zero]

private lemma regCirclePt_mem_openCwArc {m : ℕ} (hm : 0 < m) (j : Fin m) {a b : ℕ}
    (ha : 0 < a) (hab : a < b) (hb : b < m) :
    regCirclePt m (shiftFin hm j a) ∈
      openCwArc (regCirclePt m j) (regCirclePt m (shiftFin hm j b)) := by
  rw [mem_openCwArc_iff, cwArcLen_regCirclePt_shift, cwArcLen_regCirclePt_shift,
    Nat.mod_eq_of_lt (lt_trans hab hb), Nat.mod_eq_of_lt hb]
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have habR : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
  refine ⟨by positivity, ?_⟩
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left habR (by positivity)) hmR

private lemma regCirclePt_mem_cwArc {m : ℕ} (hm : 0 < m) (j : Fin m) {a b : ℕ}
    (hab : a ≤ b) (hb : b < m) :
    regCirclePt m (shiftFin hm j a) ∈
      cwArc (regCirclePt m j) (regCirclePt m (shiftFin hm j b)) := by
  rw [mem_cwArc_iff_le, cwArcLen_regCirclePt_shift, cwArcLen_regCirclePt_shift,
    Nat.mod_eq_of_lt (lt_of_le_of_lt hab hb), Nat.mod_eq_of_lt hb]
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have habR : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left habR (by positivity)) hmR.le

private lemma mem_openCwArc_of_cwArcLen_lt {a b c : CirclePt} (hab : a ≠ b)
    (h : cwArcLen a b < cwArcLen a c) : c ∈ openCwArc b a := by
  have hadd := cwArcLen_add_of_le h.le
  have hsymm := cwArcLen_add_symm hab
  rw [mem_openCwArc_iff]
  exact ⟨by linarith, by linarith [cwArcLen_lt_two_pi a c]⟩

private lemma exists_regCirclePt_openCwArc_cover {m : ℕ} (hm : 5 ≤ m) (ζ : CirclePt) :
    ∃ j : Fin m, ζ ∈ openCwArc (regCirclePt m j)
      (regCirclePt m (shiftFin (by omega : 0 < m) j 2)) := by
  have hm0 : 0 < m := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  let j0 : Fin m := ⟨0, hm0⟩
  set α : ℝ := cwArcLen (regCirclePt m j0) ζ
  have hα0 : 0 ≤ α := cwArcLen_nonneg _ _
  have hα2 : α < 2 * Real.pi := cwArcLen_lt_two_pi _ _
  set i : ℕ := ⌊α * (m : ℝ) / (2 * Real.pi)⌋₊
  have hi_lt : i < m := by
    rw [Nat.floor_lt (by positivity), div_lt_iff₀ (by positivity)]
    nlinarith
  have hi_le : (i : ℝ) ≤ α * (m : ℝ) / (2 * Real.pi) := Nat.floor_le (by positivity)
  have hlt_i1 : α * (m : ℝ) / (2 * Real.pi) < (i : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlo : 2 * Real.pi * (i : ℝ) / (m : ℝ) ≤ α := by
    rw [le_div_iff₀ (by positivity)] at hi_le
    rw [div_le_iff₀ hmR]; linarith
  have hhi : α < 2 * Real.pi * ((i : ℝ) + 1) / (m : ℝ) := by
    rw [div_lt_iff₀ (by positivity)] at hlt_i1
    rw [lt_div_iff₀ hmR]; linarith
  let ji : Fin m := ⟨i, hi_lt⟩
  let j : Fin m := shiftFin hm0 ji (m - 1)
  have hji_eq : shiftFin hm0 j 1 = ji := shiftFin_self_sub_add hm0 ji
  have hlen1 : cwArcLen (regCirclePt m j) (regCirclePt m ji) = 2 * Real.pi / (m : ℝ) := by
    rw [← hji_eq, cwArcLen_regCirclePt_shift, Nat.mod_eq_of_lt (by omega : 1 < m)]
    simp
  have hlen2 : cwArcLen (regCirclePt m j) (regCirclePt m (shiftFin hm0 j 2)) =
      4 * Real.pi / (m : ℝ) := by
    rw [cwArcLen_regCirclePt_shift, Nat.mod_eq_of_lt (by omega : 2 < m)]
    push_cast; ring
  have hlen_j0_ji : cwArcLen (regCirclePt m j0) (regCirclePt m ji) =
      2 * Real.pi * (i : ℝ) / (m : ℝ) := by
    have hsh : ji = shiftFin hm0 j0 i := by
      ext; simp [shiftFin, j0, ji, Nat.mod_eq_of_lt hi_lt]
    rw [hsh, cwArcLen_regCirclePt_shift, Nat.mod_eq_of_lt hi_lt]
  have hadd_ji : cwArcLen (regCirclePt m ji) ζ = α - 2 * Real.pi * (i : ℝ) / (m : ℝ) := by
    have h := cwArcLen_add_of_le (show cwArcLen (regCirclePt m j0) (regCirclePt m ji) ≤ α by
      rw [hlen_j0_ji]; exact hlo)
    linarith [hlen_j0_ji]
  have hji_ζ_nonneg : 0 ≤ cwArcLen (regCirclePt m ji) ζ := cwArcLen_nonneg _ _
  have hji_ζ_lt : cwArcLen (regCirclePt m ji) ζ < 2 * Real.pi / (m : ℝ) := by
    rw [hadd_ji]
    have hrew : 2 * Real.pi * ((i : ℝ) + 1) / (m : ℝ) - 2 * Real.pi * (i : ℝ) / (m : ℝ) =
        2 * Real.pi / (m : ℝ) := by ring
    linarith
  have h4eq : (4 : ℝ) * Real.pi / (m : ℝ) = 2 * Real.pi / (m : ℝ) + 2 * Real.pi / (m : ℝ) := by
    ring
  have hj_ζ : cwArcLen (regCirclePt m j) ζ =
      cwArcLen (regCirclePt m j) (regCirclePt m ji) + cwArcLen (regCirclePt m ji) ζ := by
    rcases cwArcLen_add_cases (regCirclePt m j) (regCirclePt m ji) ζ with ⟨_, h1⟩ | ⟨_, h2⟩
    · exact h1.symm
    · exfalso
      have hsum : cwArcLen (regCirclePt m j) (regCirclePt m ji) +
          cwArcLen (regCirclePt m ji) ζ < 2 * Real.pi := by
        rw [hlen1]
        have h4lt : (4 : ℝ) * Real.pi / (m : ℝ) < 2 * Real.pi := by
          rw [div_lt_iff₀ hmR]
          have hm5 : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          nlinarith [Real.pi_pos]
        linarith
      linarith [cwArcLen_nonneg (regCirclePt m j) ζ]
  refine ⟨j, ?_⟩
  rw [mem_openCwArc_iff, hj_ζ, hlen1, hlen2]
  exact ⟨by positivity, by linarith⟩

private lemma diskTrace_subset_ccwSide_of_endpoints {𝒞 : CurveSystem} {c d : ProperDiskCurve}
    (hc : 𝒞.Represents c) (hd : 𝒞.Represents d) (hne : c.image ≠ d.image)
    (hs : c.startPt ∈ cwArc d.endPt d.startPt) (he : c.endPt ∈ cwArc d.endPt d.startPt) :
    c.diskTrace ⊆ d.ccwSide := by
  have hdisj : c.diskTrace ∩ d.diskTrace = ∅ := by
    by_contra hne_int
    have hnon : (c.diskTrace ∩ d.diskTrace).Nonempty := Set.nonempty_iff_ne_empty.mpr hne_int
    have halt := (𝒞.alternatingOnCircle_of_inter_diskTrace_nonempty hc hd hne hnon).symm_pairs
    rcases halt with h1 | h2
    · obtain ⟨_, hs_open, _⟩ := (strictCyclicOrder4_iff_mem_openCwArc _ _ _ _).mp h1
      exact ((not_mem_cwArc_iff d.startPt_ne_endPt (openCwArc.ne_left hs_open)
        (openCwArc.ne_right hs_open)).mpr hs) hs_open.1
    · obtain ⟨_, he_open, _⟩ := (strictCyclicOrder4_iff_mem_openCwArc _ _ _ _).mp h2
      exact ((not_mem_cwArc_iff d.startPt_ne_endPt (openCwArc.ne_left he_open)
        (openCwArc.ne_right he_open)).mpr he) he_open.1
  have hsub : c.diskTrace ⊆ d.cwSide ∪ d.ccwSide := fun z hz ↦ by
    rw [← d.disk_sdiff_image_eq_union]
    exact ⟨hz.2, fun hzd ↦ Set.eq_empty_iff_forall_notMem.mp hdisj z ⟨hz, hzd, hz.2⟩⟩
  have hopen_or : c.startPt ∈ openCwArc d.endPt d.startPt ∨
      c.endPt ∈ openCwArc d.endPt d.startPt := by
    by_contra hnot
    push Not at hnot
    have hs_in : c.startPt ∈ d.endpoints := by
      by_contra hns
      refine hnot.1 ⟨hs, ?_⟩
      simp only [mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨fun h ↦ hns (Or.inr h), fun h ↦ hns (Or.inl h)⟩
    have he_in : c.endPt ∈ d.endpoints := by
      by_contra hne'
      refine hnot.2 ⟨he, ?_⟩
      simp only [mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨fun h ↦ hne' (Or.inr h), fun h ↦ hne' (Or.inl h)⟩
    have hends : c.endpoints = d.endpoints := by
      rcases hs_in with h1 | h1 <;> rcases he_in with h2 | h2
      · exact (c.startPt_ne_endPt (h1.trans h2.symm)).elim
      · rw [ProperDiskCurve.endpoints_def, ProperDiskCurve.endpoints_def, h1, h2]
      · rw [ProperDiskCurve.endpoints_def, ProperDiskCurve.endpoints_def, h1, h2, pair_comm]
      · exact (c.startPt_ne_endPt (h1.trans h2.symm)).elim
    exact hne (𝒞.unique_of_circle' hc hd d.startPt_ne_endPt hends rfl)
  have hmeet : (c.diskTrace ∩ d.ccwSide).Nonempty := by
    rcases hopen_or with hs_open | he_open
    · obtain ⟨δ, hδ, hnear⟩ := ProperDiskCurve.eventually_mem_ccwSide_at_zero (c₁ := d) (c₂ := c)
        hs_open
      let t : I := ⟨min (δ / 2) (1 / 2), by positivity, le_trans (min_le_right _ _) (by norm_num)⟩
      have ht0 : 0 < (t : ℝ) := lt_min (by linarith) (by norm_num)
      have ht1 : (t : ℝ) < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      exact ⟨c.toFun t, ⟨⟨t, rfl⟩, c.toFun_mem_disk_of_mem_Ioo ⟨ht0, ht1⟩⟩,
        hnear t ht0 (lt_of_le_of_lt (min_le_left _ _) (by linarith))⟩
    · obtain ⟨δ, hδ, hnear⟩ := ProperDiskCurve.eventually_mem_ccwSide_at_one (c₁ := d) (c₂ := c)
        he_open
      let t : I := ⟨max (1 - δ / 2) (1 / 2), le_trans (by norm_num) (le_max_right _ _),
        max_le (by linarith) (by norm_num)⟩
      have ht0 : 0 < (t : ℝ) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
      have ht1 : (t : ℝ) < 1 := max_lt (by linarith) (by norm_num)
      exact ⟨c.toFun t, ⟨⟨t, rfl⟩, c.toFun_mem_disk_of_mem_Ioo ⟨ht0, ht1⟩⟩,
        hnear t (lt_of_lt_of_le (by linarith) (le_max_left _ _)) ht1⟩
  exact c.isConnected_diskTrace.isPreconnected.subset_right_of_subset_union
    d.cwSide_isOpen d.ccwSide_isOpen d.disjoint_cwSide_ccwSide hsub hmeet

private lemma openSubsegment_subset_side_of_endpoints {c d : ProperDiskCurve}
    {s t : I} (hst : s < t) (hs0 : 0 < s) (ht1 : t < 1)
    (hdisj : ∀ u ∈ Ioo s t, c.toFun u ∉ d.diskTrace)
    (hmeet : (c.toFun '' Ioo s t ∩ d.ccwSide).Nonempty) :
    c.toFun '' Ioo s t ⊆ d.ccwSide := by
  have hsub : c.toFun '' Ioo s t ⊆ d.cwSide ∪ d.ccwSide := by
    rintro _ ⟨u, hu, rfl⟩
    rw [← d.disk_sdiff_image_eq_union]
    have huD : c.toFun u ∈ Disk2D :=
      c.toFun_mem_disk_of_mem_Ioo ⟨lt_trans hs0 hu.1, lt_trans hu.2 ht1⟩
    exact ⟨huD, fun hzd ↦ hdisj u hu ⟨hzd, huD⟩⟩
  have hconn : IsConnected (c.toFun '' Ioo s t) :=
    (isConnected_Ioo hst).image c.toFun c.continuous_toFun.continuousOn
  exact hconn.isPreconnected.subset_right_of_subset_union
    d.cwSide_isOpen d.ccwSide_isOpen d.disjoint_cwSide_ccwSide hsub hmeet

private lemma image_Ioo_subset_cwSide_at_zero {𝒞 : CurveSystem} {c d : ProperDiskCurve}
    (hc : 𝒞.Represents c) (hd : 𝒞.Represents d) (hne : c.image ≠ d.image)
    (hs_open : c.startPt ∈ openCwArc d.startPt d.endPt)
    {s : I} (hs0 : 0 < s) (hs1 : s < 1) (hsd : c.toFun s ∈ d.diskTrace) :
    c.toFun '' Ioo 0 s ⊆ d.cwSide := by
  have hs0R : (0 : ℝ) < (s : ℝ) := hs0
  have huniq := 𝒞.inter_diskTrace_subsingleton_of_image_ne hc hd hne
  have hsub : c.toFun '' Ioo 0 s ⊆ d.cwSide ∪ d.ccwSide := by
    rintro _ ⟨u, hu, rfl⟩
    rw [← d.disk_sdiff_image_eq_union]
    have huD : c.toFun u ∈ Disk2D := c.toFun_mem_disk_of_mem_Ioo ⟨hu.1, lt_trans hu.2 hs1⟩
    refine ⟨huD, fun hzd ↦ ?_⟩
    have heq : c.toFun u = c.toFun s := huniq ⟨⟨⟨u, rfl⟩, huD⟩, ⟨hzd, huD⟩⟩
      ⟨⟨⟨s, rfl⟩, c.toFun_mem_disk_of_mem_Ioo ⟨hs0, hs1⟩⟩, hsd⟩
    exact hu.2.ne (c.injective_toFun heq)
  obtain ⟨δ, hδ, hnear⟩ := ProperDiskCurve.eventually_mem_cwSide_at_zero (c₁ := d) (c₂ := c) hs_open
  let u₀ : I := ⟨min (δ / 2) ((s : ℝ) / 2), le_min (by linarith) (by linarith),
    le_trans (min_le_right _ _) (by linarith [s.2.2])⟩
  have hu₀_pos : 0 < (u₀ : ℝ) := lt_min (by linarith) (by linarith)
  have hu₀_lt_s : u₀ < s := Subtype.mk_lt_mk.mpr (lt_of_le_of_lt (min_le_right _ _) (by linarith))
  have hmeet : (c.toFun '' Ioo 0 s ∩ d.cwSide).Nonempty :=
    ⟨c.toFun u₀, ⟨u₀, ⟨hu₀_pos, hu₀_lt_s⟩, rfl⟩,
      hnear u₀ hu₀_pos (lt_of_le_of_lt (min_le_left _ _) (by linarith))⟩
  have hconn : IsConnected (c.toFun '' Ioo 0 s) :=
    (isConnected_Ioo hs0).image c.toFun c.continuous_toFun.continuousOn
  exact hconn.isPreconnected.subset_left_of_subset_union
    d.cwSide_isOpen d.ccwSide_isOpen d.disjoint_cwSide_ccwSide hsub hmeet

private lemma image_Ioo_subset_cwSide_at_one {𝒞 : CurveSystem} {c d : ProperDiskCurve}
    (hc : 𝒞.Represents c) (hd : 𝒞.Represents d) (hne : c.image ≠ d.image)
    (he_open : c.endPt ∈ openCwArc d.startPt d.endPt)
    {s : I} (hs0 : 0 < s) (hs1 : s < 1) (hsd : c.toFun s ∈ d.diskTrace) :
    c.toFun '' Ioo s 1 ⊆ d.cwSide := by
  have hs1R : (s : ℝ) < 1 := hs1
  have huniq := 𝒞.inter_diskTrace_subsingleton_of_image_ne hc hd hne
  have hsub : c.toFun '' Ioo s 1 ⊆ d.cwSide ∪ d.ccwSide := by
    rintro _ ⟨u, hu, rfl⟩
    rw [← d.disk_sdiff_image_eq_union]
    have huD : c.toFun u ∈ Disk2D := c.toFun_mem_disk_of_mem_Ioo ⟨lt_trans hs0 hu.1, hu.2⟩
    refine ⟨huD, fun hzd ↦ ?_⟩
    have heq : c.toFun u = c.toFun s := huniq ⟨⟨⟨u, rfl⟩, huD⟩, ⟨hzd, huD⟩⟩
      ⟨⟨⟨s, rfl⟩, c.toFun_mem_disk_of_mem_Ioo ⟨hs0, hs1⟩⟩, hsd⟩
    exact hu.1.ne' (c.injective_toFun heq)
  obtain ⟨δ, hδ, hnear⟩ := ProperDiskCurve.eventually_mem_cwSide_at_one (c₁ := d) (c₂ := c) he_open
  let u₀ : I := ⟨max (1 - δ / 2) (((s : ℝ) + 1) / 2),
    le_trans (by linarith [s.2.1]) (le_max_right _ _), max_le (by linarith) (by linarith)⟩
  have hu₀_gt_s : s < u₀ := Subtype.mk_lt_mk.mpr (lt_of_lt_of_le (by linarith) (le_max_right _ _))
  have hu₀_lt1 : (u₀ : ℝ) < 1 := max_lt (by linarith) (by linarith)
  have hmeet : (c.toFun '' Ioo s 1 ∩ d.cwSide).Nonempty :=
    ⟨c.toFun u₀, ⟨u₀, ⟨hu₀_gt_s, hu₀_lt1⟩, rfl⟩,
      hnear u₀ (lt_of_lt_of_le (by linarith) (le_max_left _ _)) hu₀_lt1⟩
  have hconn : IsConnected (c.toFun '' Ioo s 1) :=
    (isConnected_Ioo hs1).image c.toFun c.continuous_toFun.continuousOn
  exact hconn.isPreconnected.subset_left_of_subset_union
    d.cwSide_isOpen d.ccwSide_isOpen d.disjoint_cwSide_ccwSide hsub hmeet

private lemma exists_pos_min_proj_cwArcLen {𝒞 : CurveSystem} (P : ConvexPolygonInDisk 𝒞) :
    ∃ δ₀ > 0, ∀ z : ℂ, ∀ hz : z ∈ closure P.carrier, ∀ θ : CirclePt,
      δ₀ ≤ cwArcLen θ (𝒞.projPt ⟨z, P.mem_disk_of_mem_closure hz⟩ θ) := by
  let M : Set ℂ := closure P.carrier
  have : CompactSpace ↥M := isCompact_iff_compactSpace.mp P.isCompact_closure
  have : CompactSpace CirclePt := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : ℂ) 1)
  let g : ↥M × CirclePt → CirclePt × CirclePt :=
    fun p ↦ (p.2, projMap 𝒞 (⟨p.1.1, P.mem_disk_of_mem_closure p.1.2⟩, p.2))
  have hg_cont : Continuous g :=
    continuous_snd.prodMk ((continuous_projMap 𝒞).comp
      (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd))
  let f : ↥M × CirclePt → ℝ := fun p ↦ cwArcLen (g p).1 (g p).2
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro p
    have hne : (g p).1 ≠ (g p).2 := by
      change p.2 ≠ projMap 𝒞 (⟨p.1.1, P.mem_disk_of_mem_closure p.1.2⟩, p.2)
      rw [projMap_apply]
      exact (𝒞.projPt_ne_self ⟨p.1.1, P.mem_disk_of_mem_closure p.1.2⟩ p.2).symm
    exact ContinuousAt.comp (g := fun q : CirclePt × CirclePt ↦ cwArcLen q.1 q.2)
      (continuousAt_cwArcLen hne) hg_cont.continuousAt
  obtain ⟨x₀, hx₀⟩ := P.nonempty
  have hne_univ : (Set.univ : Set (↥M × CirclePt)).Nonempty :=
    ⟨(⟨x₀, subset_closure hx₀⟩, ⟨1, by simp⟩), trivial⟩
  obtain ⟨p₀, -, hp₀_min⟩ := isCompact_univ.exists_isMinOn hne_univ hf_cont.continuousOn
  have hpos : 0 < f p₀ := by
    change 0 < cwArcLen p₀.2 (projMap 𝒞 (⟨p₀.1.1, P.mem_disk_of_mem_closure p₀.1.2⟩, p₀.2))
    rw [projMap_apply]
    exact cwArcLen_pos_iff.mpr (𝒞.projPt_ne_self _ _).symm
  refine ⟨f p₀, hpos, fun z hz θ ↦ ?_⟩
  have hle := hp₀_min (mem_univ (⟨z, hz⟩, θ))
  change f p₀ ≤ cwArcLen θ (projMap 𝒞 (⟨z, P.mem_disk_of_mem_closure hz⟩, θ)) at hle
  rwa [projMap_apply] at hle

private lemma openSeg_subset_ccwSide_of_mem_diskTrace_of_mem_ccwSide {𝒞 : CurveSystem}
    {d : ProperDiskCurve} (hd : 𝒞.Represents d) {x y : DiskPt}
    (hx : x.1 ∈ d.diskTrace) (hy : y.1 ∈ d.ccwSide) :
    𝒞.openSeg x y ⊆ d.ccwSide := by
  have hxy : x ≠ y := fun h ↦ by
    subst h; exact disjoint_left.mp d.ccwSide_disjoint_image hy hx.1
  let c := 𝒞.curveThrough hxy
  have hc : 𝒞.Represents c := 𝒞.curveThrough_represents hxy
  obtain ⟨s, hs⟩ := 𝒞.left_mem_curveThrough hxy
  obtain ⟨t, ht⟩ := 𝒞.right_mem_curveThrough hxy
  have hne : c.image ≠ d.image := fun himg ↦
    disjoint_left.mp d.ccwSide_disjoint_image hy (himg ▸ ⟨t, ht⟩)
  have hst : s ≠ t := fun h ↦ hxy (Subtype.ext (hs.symm.trans (h ▸ ht)))
  have hs_ioo : s ∈ Ioo (0 : I) 1 := (c.toFun_mem_disk_iff s).mp (hs ▸ x.2)
  have ht_ioo : t ∈ Ioo (0 : I) 1 := (c.toFun_mem_disk_iff t).mp (ht ▸ y.2)
  rw [𝒞.openSeg_eq_openSubsegment_of_represents hc hs ht, ProperDiskCurve.openSubsegment_def]
  have huniq := 𝒞.inter_diskTrace_subsingleton_of_image_ne hc hd hne
  have hdisj : ∀ u ∈ uIoo s t, c.toFun u ∉ d.diskTrace := fun u hu hud ↦ by
    have huD : c.toFun u ∈ Disk2D :=
      c.toFun_mem_disk_of_mem_Ioo
        ⟨lt_of_lt_of_le (lt_min hs_ioo.1 ht_ioo.1) hu.1.le,
         lt_of_le_of_lt hu.2.le (max_lt hs_ioo.2 ht_ioo.2)⟩
    have heq : c.toFun u = x.1 := huniq ⟨⟨⟨u, rfl⟩, huD⟩, hud⟩ ⟨⟨⟨s, hs⟩, x.2⟩, hx⟩
    have hus : u = s := c.injective_toFun (heq.trans hs.symm)
    subst hus
    rcases lt_or_gt_of_ne hst with hlt | hgt
    · rw [uIoo_of_le hlt.le] at hu; exact hu.1.false
    · rw [uIoo_comm, uIoo_of_le hgt.le] at hu; exact hu.2.false
  have hopen_pre : IsOpen (c.toFun ⁻¹' d.ccwSide) := d.ccwSide_isOpen.preimage c.continuous_toFun
  obtain ⟨r, hr, hball⟩ :=
    Metric.isOpen_iff.mp hopen_pre t (show c.toFun t ∈ d.ccwSide from ht ▸ hy)
  rcases lt_or_gt_of_ne hst with hlt | hgt
  · rw [uIoo_of_le hlt.le]
    let u₀ : I := ⟨max ((s : ℝ) + ((t : ℝ) - (s : ℝ)) / 2) ((t : ℝ) - r / 2),
      le_trans (by linarith [s.2.1, show (s : ℝ) < (t : ℝ) from hlt]) (le_max_left _ _),
      max_le (by linarith [t.2.2, show (s : ℝ) < (t : ℝ) from hlt]) (by linarith [t.2.2])⟩
    have hu₀_mem : u₀ ∈ Ioo s t := by
      refine ⟨Subtype.mk_lt_mk.mpr (lt_of_lt_of_le (by linarith [show (s : ℝ) < (t : ℝ) from hlt])
        (le_max_left _ _)),
        Subtype.mk_lt_mk.mpr (max_lt (by linarith [show (s : ℝ) < (t : ℝ) from hlt])
          (by linarith))⟩
    have hu₀_ccw : c.toFun u₀ ∈ d.ccwSide := hball <| by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
        abs_of_neg (sub_neg.mpr (show (u₀ : ℝ) < (t : ℝ) from hu₀_mem.2))]
      have hge : (t : ℝ) - r / 2 ≤ (u₀ : ℝ) := le_max_right _ _
      linarith
    exact openSubsegment_subset_side_of_endpoints hlt hs_ioo.1 ht_ioo.2
      (fun u hu ↦ hdisj u (by rwa [uIoo_of_le hlt.le])) ⟨c.toFun u₀, ⟨u₀, hu₀_mem, rfl⟩, hu₀_ccw⟩
  · rw [uIoo_comm, uIoo_of_le hgt.le]
    let u₀ : I := ⟨min ((t : ℝ) + ((s : ℝ) - (t : ℝ)) / 2) ((t : ℝ) + r / 2),
      le_min (by linarith [t.2.1, show (t : ℝ) < (s : ℝ) from hgt]) (by linarith [t.2.1]),
      le_trans (min_le_left _ _) (by linarith [s.2.2, show (t : ℝ) < (s : ℝ) from hgt])⟩
    have hu₀_mem : u₀ ∈ Ioo t s := by
      refine ⟨Subtype.mk_lt_mk.mpr (lt_min (by linarith [show (t : ℝ) < (s : ℝ) from hgt])
        (by linarith)),
        Subtype.mk_lt_mk.mpr (lt_of_le_of_lt (min_le_left _ _)
          (by linarith [show (t : ℝ) < (s : ℝ) from hgt]))⟩
    have hu₀_ccw : c.toFun u₀ ∈ d.ccwSide := hball <| by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
        abs_of_pos (sub_pos.mpr (show (t : ℝ) < (u₀ : ℝ) from hu₀_mem.1))]
      have hle : (u₀ : ℝ) ≤ (t : ℝ) + r / 2 := min_le_right _ _
      linarith
    exact openSubsegment_subset_side_of_endpoints hgt ht_ioo.1 hs_ioo.2
      (fun u hu ↦ hdisj u (by rwa [uIoo_comm, uIoo_of_le hgt.le]))
      ⟨c.toFun u₀, ⟨u₀, hu₀_mem, rfl⟩, hu₀_ccw⟩

/-- **Section 4.1 Lemma** (Lemma 10, `polygon_metic_charitos_etal_final.tex:829-831`) of
`arXiv:2311.05968`, strengthened with pairwise disjoint half-open boundary sides: given any convex
polygon $P \subset \mathbb{D}^2$ with respect to a curve system $\mathcal{C}$, there exists a
convex polygon $K \subset \mathbb{D}^2$ strictly containing $\overline{P}$ whose half-open sides
`K.sideSeg j \ {(K.verts (K.nextIdx j)).1}` are pairwise disjoint. -/
theorem exists_surrounding_convexPolygon_disjoint_sides {𝒞 : CurveSystem}
    (P : ConvexPolygonInDisk 𝒞) :
    ∃ K : ConvexPolygonInDisk 𝒞, closure P.carrier ⊆ K.carrier ∧
      Pairwise fun j k : Fin K.numSides ↦
        Disjoint (K.sideSeg j \ {(K.verts (K.nextIdx j)).1})
          (K.sideSeg k \ {(K.verts (K.nextIdx k)).1}) := by
  obtain ⟨δ₀, hδ₀, hmin⟩ := exists_pos_min_proj_cwArcLen P
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * Real.pi / δ₀)
  let m : ℕ := max 5 n
  have hm5 : 5 ≤ m := le_max_left 5 n
  have hm0 : 0 < m := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have h4pi : 4 * Real.pi / (m : ℝ) < δ₀ := by
    have hmn : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (le_max_right 5 n)
    have hlt : 4 * Real.pi / δ₀ < (m : ℝ) := lt_of_lt_of_le hn hmn
    rw [div_lt_iff₀ hδ₀] at hlt
    rw [div_lt_iff₀ hmR]; linarith
  have hθ2 : ∀ j : Fin m, regCirclePt m j ≠ regCirclePt m (shiftFin hm0 j 2) := fun j ↦
    regCirclePt_shift_ne hm0 j (by rw [Nat.mod_eq_of_lt (by omega : 2 < m)]; omega)
  let ℓ : Fin m → ProperDiskCurve := fun j ↦ 𝒞.line (hθ2 j)
  have hℓ_rep : ∀ j : Fin m, 𝒞.Represents (ℓ j) := fun j ↦ 𝒞.line_represents (hθ2 j)
  have hℓ_start : ∀ j : Fin m, (ℓ j).startPt = regCirclePt m j := fun j ↦ 𝒞.line_startPt (hθ2 j)
  have hℓ_end : ∀ j : Fin m, (ℓ j).endPt = regCirclePt m (shiftFin hm0 j 2) :=
    fun j ↦ 𝒞.line_endPt (hθ2 j)
  have hℓ_img_ne : ∀ {j k : Fin m}, j ≠ k → (ℓ j).image ≠ (ℓ k).image := by
    intro j k hjk himg
    have he := ProperDiskCurve.endpoints_eq_of_image_eq himg
    have hmem : regCirclePt m j ∈ (ℓ k).endpoints :=
      he ▸ (hℓ_start j ▸ (ℓ j).startPt_mem_endpoints)
    rw [ProperDiskCurve.endpoints_def, hℓ_start k, hℓ_end k] at hmem
    rcases hmem with h1 | h2
    · exact hjk (regCirclePt_injective hm0 h1)
    · have hmem2 : regCirclePt m (shiftFin hm0 j 2) ∈ (ℓ k).endpoints :=
        he ▸ (hℓ_end j ▸ (ℓ j).endPt_mem_endpoints)
      rw [ProperDiskCurve.endpoints_def, hℓ_start k, hℓ_end k] at hmem2
      rcases hmem2 with h3 | h4
      · have hjk2 : shiftFin hm0 j 2 = k := regCirclePt_injective hm0 h3
        have hj4 : j = shiftFin hm0 j 4 := by
          have := regCirclePt_injective hm0 h2
          rw [← hjk2, shiftFin_add] at this
          exact this
        have hmod := (shiftFin_eq_iff hm0 j 0 4).mp ((shiftFin_zero hm0 j).trans hj4)
        rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega : 4 < m)] at hmod; omega
      · exact (hθ2 j) (h2.trans h4.symm)
  -- Step 1: closure P.carrier ⊆ (ℓ j).ccwSide for all j
  have hP_sub : ∀ j : Fin m, closure P.carrier ⊆ (ℓ j).ccwSide := by
    intro j z hz
    let z' : DiskPt := ⟨z, P.mem_disk_of_mem_closure hz⟩
    rw [mem_ccwSide_line_iff_projPt_mem_openCwArc 𝒞 (hθ2 j) z']
    refine mem_openCwArc_of_cwArcLen_lt (hθ2 j) ?_
    have hlen : cwArcLen (regCirclePt m j) (regCirclePt m (shiftFin hm0 j 2)) =
        4 * Real.pi / (m : ℝ) := by
      rw [cwArcLen_regCirclePt_shift, Nat.mod_eq_of_lt (by omega : 2 < m)]
      push_cast; ring
    exact lt_of_lt_of_le (hlen.symm ▸ h4pi) (hmin z hz (regCirclePt m j))
  -- Step 2: Consecutive lines ℓ j and ℓ (shiftFin hm0 j 1) intersect in a unique interior point V j
  have hconsec_inter : ∀ j : Fin m,
      ((ℓ j).diskTrace ∩ (ℓ (shiftFin hm0 j 1)).diskTrace).Nonempty := by
    intro j
    have hne_idx : j ≠ shiftFin hm0 j 1 := by
      intro h; have := (shiftFin_eq_iff hm0 j 0 1).mp ((shiftFin_zero hm0 j).trans h)
      rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega : 1 < m)] at this; omega
    rw [𝒞.inter_diskTrace_nonempty_iff_alternatingOnCircle (hℓ_rep j) (hℓ_rep (shiftFin hm0 j 1))
      (hℓ_img_ne hne_idx)]
    left
    rw [hℓ_start j, hℓ_end j, hℓ_start (shiftFin hm0 j 1), hℓ_end (shiftFin hm0 j 1), shiftFin_add,
      strictCyclicOrder4_iff_mem_openCwArc]
    refine ⟨hθ2 j, regCirclePt_mem_openCwArc hm0 j (by omega) (by omega) (by omega), ?_⟩
    have hsh1 : shiftFin hm0 (shiftFin hm0 j 2) 1 = shiftFin hm0 j 3 := shiftFin_add hm0 j 2 1
    have hshm2 : shiftFin hm0 (shiftFin hm0 j 2) (m - 2) = j := by
      rw [shiftFin_add]; ext; simp only [shiftFin]
      rw [show j.val + (2 + (m - 2)) = j.val + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    have hmem := regCirclePt_mem_openCwArc hm0 (shiftFin hm0 j 2) (a := 1) (b := m - 2)
      (by omega) (by omega) (by omega)
    rwa [hsh1, hshm2] at hmem
  let V : Fin m → DiskPt := fun j ↦
    ⟨(hconsec_inter j).choose, ((hconsec_inter j).choose_spec).1.2⟩
  have hV_left : ∀ j : Fin m, (V j).1 ∈ (ℓ j).diskTrace := fun j ↦
    ((hconsec_inter j).choose_spec).1
  have hV_right : ∀ j : Fin m, (V j).1 ∈ (ℓ (shiftFin hm0 j 1)).diskTrace := fun j ↦
    ((hconsec_inter j).choose_spec).2
  -- Step 3: V j ∈ (ℓ k).ccwSide for all k ∉ {j, shiftFin hm0 j 1}
  have hV_ccw : ∀ j k : Fin m, k ≠ j → k ≠ shiftFin hm0 j 1 → (V j).1 ∈ (ℓ k).ccwSide := by
    intro j k hkj hkj1
    set r : ℕ := (k.val + m - j.val) % m
    have hr_lt : r < m := Nat.mod_lt _ hm0
    have hk_eq : k = shiftFin hm0 j r := by
      ext; simp only [shiftFin, r]
      have hsum : (j.val + (k.val + m - j.val) % m) % m = (j.val + (k.val + m - j.val)) % m := by
        simp [Nat.add_mod]
      rw [hsum, show j.val + (k.val + m - j.val) = k.val + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
    have hr0 : r ≠ 0 := fun h0 ↦ hkj (by rw [hk_eq, h0, shiftFin_zero])
    have hr1 : r ≠ 1 := fun h1 ↦ hkj1 (by rw [hk_eq, h1])
    have hmem_cw : ∀ d : ℕ, d = 0 ∨ (2 ≤ d ∧ d < m) →
        regCirclePt m (shiftFin hm0 k d) ∈ cwArc (ℓ k).endPt (ℓ k).startPt := by
      intro d hd
      rw [hℓ_start k, hℓ_end k]
      rcases hd with rfl | ⟨hd2, hdm⟩
      · rw [shiftFin_zero]; exact right_mem_cwArc _ _
      · have hsh1 : shiftFin hm0 (shiftFin hm0 k 2) (d - 2) = shiftFin hm0 k d := by
          rw [shiftFin_add, show 2 + (d - 2) = d by omega]
        have hshm2 : shiftFin hm0 (shiftFin hm0 k 2) (m - 2) = k := by
          rw [shiftFin_add]; ext; simp only [shiftFin]
          rw [show k.val + (2 + (m - 2)) = k.val + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
        rw [← hsh1]
        have hmem := regCirclePt_mem_cwArc hm0 (shiftFin hm0 k 2)
          (show d - 2 ≤ m - 2 by omega) (by omega)
        rwa [hshm2] at hmem
    by_cases hrm1 : r = m - 1
    · have hj1_eq : shiftFin hm0 j 1 = shiftFin hm0 k 2 := by
        rw [hk_eq, shiftFin_add, hrm1]; ext; simp only [shiftFin]
        rw [show j.val + (m - 1 + 2) = (j.val + 1) + m by omega, Nat.add_mod_right]
      have hsub : (ℓ (shiftFin hm0 j 1)).diskTrace ⊆ (ℓ k).ccwSide := by
        refine diskTrace_subset_ccwSide_of_endpoints (hℓ_rep (shiftFin hm0 j 1)) (hℓ_rep k)
          (hℓ_img_ne hkj1.symm) ?_ ?_
        · rw [hℓ_start (shiftFin hm0 j 1), hj1_eq]; exact hmem_cw 2 (Or.inr ⟨le_rfl, by omega⟩)
        · rw [hℓ_end (shiftFin hm0 j 1), hj1_eq, shiftFin_add]
          exact hmem_cw 4 (Or.inr ⟨by omega, by omega⟩)
      exact hsub (hV_right j)
    · have hj_eq : j = shiftFin hm0 k (m - r) := by
        rw [hk_eq, shiftFin_add]; ext; simp only [shiftFin]
        rw [show j.val + (r + (m - r)) = j.val + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      have hsub : (ℓ j).diskTrace ⊆ (ℓ k).ccwSide := by
        refine diskTrace_subset_ccwSide_of_endpoints (hℓ_rep j) (hℓ_rep k)
          (hℓ_img_ne hkj.symm) ?_ ?_
        · rw [hℓ_start j, hj_eq]; exact hmem_cw (m - r) (Or.inr ⟨by omega, by omega⟩)
        · rw [hℓ_end j, hj_eq, shiftFin_add]
          by_cases hr2 : r = 2
          · have heq0 : shiftFin hm0 k (m - r + 2) = shiftFin hm0 k 0 := by
              rw [hr2, shiftFin_eq_iff, show m - 2 + 2 = m by omega, Nat.mod_self, Nat.zero_mod]
            rw [heq0]; exact hmem_cw 0 (Or.inl rfl)
          · exact hmem_cw (m - r + 2) (Or.inr ⟨by omega, by omega⟩)
      exact hsub (hV_left j)
  -- Step 4: Define K and prove all ConvexPolygonInDisk fields
  let Kcarrier : Set ℂ := ⋂ j : Fin m, (ℓ j).ccwSide
  let verts : Fin m → DiskPt := fun j ↦ V (shiftFin hm0 j (m - 1))
  have hnext_vert : ∀ j : Fin m,
      verts ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩ = V j := fun j ↦ by
    change V (shiftFin hm0 (shiftFin hm0 j 1) (m - 1)) = V j
    congr 1; rw [shiftFin_add]; ext; simp only [shiftFin]
    rw [show j.val + (1 + (m - 1)) = j.val + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  have hverts_on : ∀ j : Fin m, (verts j).1 ∈ (ℓ j).diskTrace := fun j ↦ by
    have h := hV_right (shiftFin hm0 j (m - 1))
    rwa [shiftFin_self_sub_add hm0 j] at h
  have hverts_ne : ∀ j : Fin m,
      verts j ≠ verts ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
    intro j heq
    rw [hnext_vert j] at heq
    have hne_prev1 : shiftFin hm0 j (m - 1) ≠ j := by
      intro h; have := (shiftFin_eq_iff hm0 j (m - 1) 0).mp (h.trans (shiftFin_zero hm0 j).symm)
      rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega : m - 1 < m)] at this; omega
    have hne_prev2 : shiftFin hm0 j (m - 1) ≠ shiftFin hm0 j 1 := by
      intro h; have := (shiftFin_eq_iff hm0 j (m - 1) 1).mp h
      rw [Nat.mod_eq_of_lt (by omega : m - 1 < m), Nat.mod_eq_of_lt (by omega : 1 < m)] at this
      omega
    have hccw : (V j).1 ∈ (ℓ (shiftFin hm0 j (m - 1))).ccwSide :=
      hV_ccw j (shiftFin hm0 j (m - 1)) hne_prev1 hne_prev2
    have htr : (verts j).1 ∈ (ℓ (shiftFin hm0 j (m - 1))).diskTrace :=
      hV_left (shiftFin hm0 j (m - 1))
    rw [heq] at htr
    exact disjoint_left.mp (ℓ (shiftFin hm0 j (m - 1))).ccwSide_disjoint_image hccw htr.1
  have hK_open : IsOpen Kcarrier := isOpen_iInter_of_finite fun j ↦ (ℓ j).ccwSide_isOpen
  have hP_sub_K : closure P.carrier ⊆ Kcarrier := subset_iInter hP_sub
  have hK_sub_disk : Kcarrier ⊆ Disk2D :=
    (iInter_subset (fun j ↦ (ℓ j).ccwSide) ⟨0, hm0⟩).trans (ℓ ⟨0, hm0⟩).ccwSide_subset_disk
  have hK_nonempty : Kcarrier.Nonempty := (P.nonempty.mono subset_closure).mono hP_sub_K
  have hK_convex : 𝒞.IsConvex Kcarrier := by
    refine ⟨hK_sub_disk, fun x y hx hy ↦ subset_iInter fun j ↦ ?_⟩
    exact (isConvex_ccwSide 𝒞 (hℓ_rep j)).2 x y (mem_iInter.mp hx j) (mem_iInter.mp hy j)
  have hfront : frontier Kcarrier =
      ⋃ j : Fin m, 𝒞.seg (verts j) (verts ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
    apply Subset.antisymm
    · intro z hz
      rw [frontier, hK_open.interior_eq] at hz
      have hz_cl_each : ∀ k : Fin m, z ∈ (ℓ k).ccwClosedSide := fun k ↦ by
        rw [← (ℓ k).closure_ccwSide]
        exact closure_mono (iInter_subset (fun i ↦ (ℓ i).ccwSide) k) hz.1
      have hz_disk : z ∈ Disk2D := by
        have hz_clD : z ∈ ClosedDisk2D := by
          change z ∈ Metric.closedBall (0 : ℂ) 1
          rw [← closure_ball (0 : ℂ) one_ne_zero]
          exact closure_mono hK_sub_disk hz.1
        rcases lt_or_eq_of_le (Metric.mem_closedBall.mp hz_clD) with hlt | heq
        · exact Metric.mem_ball.mpr hlt
        · exfalso
          let ζ : CirclePt := ⟨z, Metric.mem_sphere.mpr heq⟩
          obtain ⟨j, hζ⟩ := exists_regCirclePt_openCwArc_cover hm5 ζ
          have hcl : ζ.1 ∈ closure (ℓ j).ccwSide ∩ Circle2D :=
            ⟨(ℓ j).closure_ccwSide.symm ▸ hz_cl_each j, ζ.2⟩
          rw [(ℓ j).closure_ccwSide_inter_circle, hℓ_start j, hℓ_end j] at hcl
          obtain ⟨w, hw, hweq⟩ := hcl
          have hζw : ζ ∈ cwArc (regCirclePt m (shiftFin hm0 j 2)) (regCirclePt m j) :=
            (Subtype.ext hweq.symm) ▸ hw
          exact ((not_mem_cwArc_iff (hθ2 j) (openCwArc.ne_left hζ)
            (openCwArc.ne_right hζ)).mpr hζw) hζ.1
      have hex_j : ∃ j : Fin m, z ∉ (ℓ j).ccwSide := by
        by_contra hnot; push Not at hnot; exact hz.2 (mem_iInter.mpr hnot)
      obtain ⟨j, hj_not⟩ := hex_j
      have hz_tr : z ∈ (ℓ j).diskTrace := by
        have hcov : z ∈ (ℓ j).cwSide ∪ (ℓ j).ccwSide ∨ z ∈ (ℓ j).diskTrace := by
          by_cases hzi : z ∈ (ℓ j).image
          · exact Or.inr ⟨hzi, hz_disk⟩
          · exact Or.inl ((ℓ j).disk_sdiff_image_eq_union ▸ ⟨hz_disk, hzi⟩)
        rcases hcov with (hcw | hccw) | htr
        · exfalso
          have hdisj : Disjoint (ℓ j).cwSide (closure (ℓ j).ccwSide) :=
            (ℓ j).disjoint_cwSide_ccwSide.closure_right (ℓ j).cwSide_isOpen
          exact disjoint_left.mp hdisj hcw ((ℓ j).closure_ccwSide.symm ▸ hz_cl_each j)
        · exact (hj_not hccw).elim
        · exact htr
      obtain ⟨s₁, hs₁⟩ := (hverts_on j).1
      obtain ⟨s₂, hs₂⟩ := (hV_left j).1
      obtain ⟨t, ht⟩ := hz_tr.1
      have hs₁_ioo : s₁ ∈ Ioo (0 : I) 1 := ((ℓ j).toFun_mem_disk_iff s₁).mp (hs₁ ▸ (verts j).2)
      have hs₂_ioo : s₂ ∈ Ioo (0 : I) 1 := ((ℓ j).toFun_mem_disk_iff s₂).mp (hs₂ ▸ (V j).2)
      have ht_ioo : t ∈ Ioo (0 : I) 1 := ((ℓ j).toFun_mem_disk_iff t).mp (ht ▸ hz_disk)
      have hle_t : s₁ ≤ t := by
        by_contra hlt; push Not at hlt
        let jp : Fin m := shiftFin hm0 j (m - 1)
        have hjp_ne : j ≠ jp := by
          intro h; have := (shiftFin_eq_iff hm0 j 0 (m - 1)).mp ((shiftFin_zero hm0 j).trans h)
          rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega : m - 1 < m)] at this; omega
        have hopen0 : (ℓ j).startPt ∈ openCwArc (ℓ jp).startPt (ℓ jp).endPt := by
          rw [hℓ_start j, hℓ_start jp, hℓ_end jp]
          have hsh1 : shiftFin hm0 jp 1 = j := shiftFin_self_sub_add hm0 j
          rw [← hsh1]
          exact regCirclePt_mem_openCwArc hm0 jp (by omega) (by omega) (by omega)
        have hcw : z ∈ (ℓ jp).cwSide :=
          ht ▸ image_Ioo_subset_cwSide_at_zero (hℓ_rep j) (hℓ_rep jp) (hℓ_img_ne hjp_ne)
            hopen0 hs₁_ioo.1 hs₁_ioo.2 (hs₁ ▸ hV_left jp) ⟨t, ⟨ht_ioo.1, hlt⟩, rfl⟩
        have hdisj : Disjoint (ℓ jp).cwSide (closure (ℓ jp).ccwSide) :=
          (ℓ jp).disjoint_cwSide_ccwSide.closure_right (ℓ jp).cwSide_isOpen
        exact disjoint_left.mp hdisj hcw ((ℓ jp).closure_ccwSide.symm ▸ hz_cl_each jp)
      have ht_le : t ≤ s₂ := by
        by_contra hlt; push Not at hlt
        let jn : Fin m := shiftFin hm0 j 1
        have hjn_ne : j ≠ jn := by
          intro h; have := (shiftFin_eq_iff hm0 j 0 1).mp ((shiftFin_zero hm0 j).trans h)
          rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega : 1 < m)] at this; omega
        have hopen1 : (ℓ j).endPt ∈ openCwArc (ℓ jn).startPt (ℓ jn).endPt := by
          rw [hℓ_end j, hℓ_start jn, hℓ_end jn]
          have hsh1 : shiftFin hm0 jn 1 = shiftFin hm0 j 2 := shiftFin_add hm0 j 1 1
          rw [← hsh1]
          exact regCirclePt_mem_openCwArc hm0 jn (by omega) (by omega) (by omega)
        have hcw : z ∈ (ℓ jn).cwSide :=
          ht ▸ image_Ioo_subset_cwSide_at_one (hℓ_rep j) (hℓ_rep jn) (hℓ_img_ne hjn_ne)
            hopen1 hs₂_ioo.1 hs₂_ioo.2 (hs₂ ▸ hV_right j) ⟨t, ⟨hlt, ht_ioo.2⟩, rfl⟩
        have hdisj : Disjoint (ℓ jn).cwSide (closure (ℓ jn).ccwSide) :=
          (ℓ jn).disjoint_cwSide_ccwSide.closure_right (ℓ jn).cwSide_isOpen
        exact disjoint_left.mp hdisj hcw ((ℓ jn).closure_ccwSide.symm ▸ hz_cl_each jn)
      refine mem_iUnion.mpr ⟨j, ?_⟩
      rw [hnext_vert j, 𝒞.seg_eq_subsegment_of_represents (hℓ_rep j) hs₁ hs₂]
      exact ⟨t, mem_uIcc.mpr (Or.inl ⟨hle_t, ht_le⟩), ht⟩
    · refine iUnion_subset fun j ↦ ?_
      rw [hnext_vert j]
      have hopen_sub_cl : 𝒞.openSeg (verts j) (V j) ⊆ closure Kcarrier := by
        intro z hz
        have hopen_each : ∀ k : Fin m, k ≠ j → z ∈ (ℓ k).ccwSide := by
          intro k hkj
          by_cases hkp : k = shiftFin hm0 j (m - 1)
          · subst hkp
            have hne2 : shiftFin hm0 j (m - 1) ≠ shiftFin hm0 j 1 := by
              intro h; have := (shiftFin_eq_iff hm0 j (m - 1) 1).mp h
              rw [Nat.mod_eq_of_lt (by omega : m - 1 < m),
                Nat.mod_eq_of_lt (by omega : 1 < m)] at this; omega
            exact openSeg_subset_ccwSide_of_mem_diskTrace_of_mem_ccwSide
              (hℓ_rep (shiftFin hm0 j (m - 1))) (hV_left (shiftFin hm0 j (m - 1)))
              (hV_ccw j (shiftFin hm0 j (m - 1)) hkj hne2) hz
          · by_cases hkn : k = shiftFin hm0 j 1
            · subst hkn
              have hne1 : shiftFin hm0 j 1 ≠ shiftFin hm0 j (m - 1) := by
                intro h; have := (shiftFin_eq_iff hm0 j 1 (m - 1)).mp h
                rw [Nat.mod_eq_of_lt (by omega : 1 < m),
                  Nat.mod_eq_of_lt (by omega : m - 1 < m)] at this; omega
              have hne2 : shiftFin hm0 j 1 ≠ shiftFin hm0 (shiftFin hm0 j (m - 1)) 1 := by
                rwa [shiftFin_self_sub_add hm0 j]
              rw [𝒞.openSeg_symm] at hz
              exact openSeg_subset_ccwSide_of_mem_diskTrace_of_mem_ccwSide
                (hℓ_rep (shiftFin hm0 j 1)) (hV_right j)
                (hV_ccw (shiftFin hm0 j (m - 1)) (shiftFin hm0 j 1) hne1 hne2) hz
            · have hv1 : (verts j).1 ∈ (ℓ k).ccwSide :=
                hV_ccw (shiftFin hm0 j (m - 1)) k hkp (by rwa [shiftFin_self_sub_add hm0 j])
              have hv2 : (V j).1 ∈ (ℓ k).ccwSide := hV_ccw j k hkj hkn
              exact (isConvex_ccwSide 𝒞 (hℓ_rep k)).2 (verts j) (V j) hv1 hv2
                (𝒞.openSeg_subset_seg _ _ hz)
        have hU_open' : IsOpen (⋂ k : {k : Fin m // k ≠ j}, (ℓ k.1).ccwSide) :=
          isOpen_iInter_of_finite fun k ↦ (ℓ k.1).ccwSide_isOpen
        have hzU : z ∈ ⋂ k : {k : Fin m // k ≠ j}, (ℓ k.1).ccwSide :=
          mem_iInter.mpr fun k ↦ hopen_each k.1 k.2
        have hz_cl_j : z ∈ closure (ℓ j).ccwSide := by
          obtain ⟨s₁, hs₁⟩ := (hverts_on j).1
          obtain ⟨s₂, hs₂⟩ := (hV_left j).1
          rw [𝒞.openSeg_eq_openSubsegment_of_represents (hℓ_rep j) hs₁ hs₂] at hz
          obtain ⟨u, _, rfl⟩ := hz
          exact frontier_subset_closure ((ℓ j).frontier_ccwSide ▸ Or.inr ⟨u, rfl⟩)
        rw [mem_closure_iff]
        intro W hW hzW
        obtain ⟨w, ⟨hwW, hwU⟩, hwj⟩ := mem_closure_iff.mp hz_cl_j
          (W ∩ ⋂ k : {k : Fin m // k ≠ j}, (ℓ k.1).ccwSide) (hW.inter hU_open') ⟨hzW, hzU⟩
        refine ⟨w, hwW, mem_iInter.mpr fun k ↦ ?_⟩
        by_cases hkj : k = j
        · exact hkj ▸ hwj
        · exact mem_iInter.mp hwU ⟨k, hkj⟩
      have hseg_sub_cl : 𝒞.seg (verts j) (V j) ⊆ closure Kcarrier := by
        obtain ⟨s₁, hs₁⟩ := (hverts_on j).1
        obtain ⟨s₂, hs₂⟩ := (hV_left j).1
        have hs12 : s₁ ≠ s₂ := fun h ↦
          hverts_ne j (by rw [hnext_vert j]; exact Subtype.ext (hs₁.symm.trans (h ▸ hs₂)))
        rw [𝒞.seg_eq_subsegment_of_represents (hℓ_rep j) hs₁ hs₂, ProperDiskCurve.subsegment_def]
        have hcl_uIoo : closure (uIoo s₁ s₂) = uIcc s₁ s₂ := by
          rcases lt_or_gt_of_ne hs12 with hlt | hgt
          · rw [uIoo_of_le hlt.le, uIcc_of_le hlt.le, closure_Ioo hlt.ne]
          · rw [uIoo_comm, uIcc_comm, uIoo_of_le hgt.le, uIcc_of_le hgt.le, closure_Ioo hgt.ne]
        rw [← hcl_uIoo]
        refine (image_closure_subset_closure_image (ℓ j).continuous_toFun).trans ?_
        rw [← ProperDiskCurve.openSubsegment_def,
          ← 𝒞.openSeg_eq_openSubsegment_of_represents (hℓ_rep j) hs₁ hs₂]
        exact closure_minimal hopen_sub_cl isClosed_closure
      intro z hz
      rw [frontier, hK_open.interior_eq]
      refine ⟨hseg_sub_cl hz, fun hzK ↦ ?_⟩
      obtain ⟨s₁, hs₁⟩ := (hverts_on j).1
      obtain ⟨s₂, hs₂⟩ := (hV_left j).1
      rw [𝒞.seg_eq_subsegment_of_represents (hℓ_rep j) hs₁ hs₂] at hz
      obtain ⟨u, _, rfl⟩ := hz
      exact disjoint_left.mp (ℓ j).ccwSide_disjoint_image (mem_iInter.mp hzK j) ⟨u, rfl⟩
  let K : ConvexPolygonInDisk 𝒞 :=
    ⟨Kcarrier, hK_sub_disk, hK_open, hK_nonempty, hK_convex, m, by omega,
      verts, hverts_ne, hfront⟩
  refine ⟨K, hP_sub_K, ?_⟩
  intro j k hjk
  rw [Set.disjoint_left]
  rintro z ⟨hzj, hzj_ne⟩ ⟨hzk, hzk_ne⟩
  have hnext_K : ∀ i : Fin m, K.verts (K.nextIdx i) = V i := fun i ↦ by
    change verts (K.nextIdx i) = V i
    rw [ConvexPolygonInDisk.nextIdx_def]
    exact hnext_vert i
  have hside_sub_trace : ∀ i : Fin m, K.sideSeg i ⊆ (ℓ i).diskTrace := by
    intro i w hw
    rw [ConvexPolygonInDisk.sideSeg_def, hnext_K i] at hw
    obtain ⟨s₁, hs₁⟩ := (hverts_on i).1
    obtain ⟨s₂, hs₂⟩ := (hV_left i).1
    rw [𝒞.seg_eq_subsegment_of_represents (hℓ_rep i) hs₁ hs₂] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    have hs₁_ioo := ((ℓ i).toFun_mem_disk_iff s₁).mp (hs₁ ▸ (verts i).2)
    have hs₂_ioo := ((ℓ i).toFun_mem_disk_iff s₂).mp (hs₂ ▸ (V i).2)
    have hu_ioo : u ∈ Ioo (0 : I) 1 := by
      rcases mem_uIcc.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨lt_of_lt_of_le hs₁_ioo.1 h1, lt_of_le_of_lt h2 hs₂_ioo.2⟩
      · exact ⟨lt_of_lt_of_le hs₂_ioo.1 h1, lt_of_le_of_lt h2 hs₁_ioo.2⟩
    exact ⟨⟨u, rfl⟩, (ℓ i).toFun_mem_disk_of_mem_Ioo hu_ioo⟩
  have hsub : ((ℓ j).image ∩ (ℓ k).image).Subsingleton :=
    𝒞.inter_subsingleton_of_image_ne (hℓ_rep j) (hℓ_rep k) (hℓ_img_ne hjk)
  by_cases hkj1 : k = shiftFin hm0 j 1
  · subst hkj1
    have hV_mem : (V j).1 ∈ (ℓ j).image ∩ (ℓ (shiftFin hm0 j 1)).image :=
      ⟨(hV_left j).1, (hV_right j).1⟩
    have hz_eq : z = (V j).1 := hsub ⟨(hside_sub_trace j hzj).1, (hside_sub_trace _ hzk).1⟩ hV_mem
    exact hzj_ne (by rw [hnext_K j]; exact hz_eq)
  · by_cases hjk1 : j = shiftFin hm0 k 1
    · subst hjk1
      have hV_mem : (V k).1 ∈ (ℓ (shiftFin hm0 k 1)).image ∩ (ℓ k).image :=
        ⟨(hV_right k).1, (hV_left k).1⟩
      have hz_eq : z = (V k).1 := hsub ⟨(hside_sub_trace _ hzj).1, (hside_sub_trace k hzk).1⟩ hV_mem
      exact hzk_ne (by rw [hnext_K k]; exact hz_eq)
    · have hk_prev : k ≠ shiftFin hm0 j (m - 1) := fun h ↦ by
        apply hjk1; rw [h, shiftFin_add]; ext; simp only [shiftFin]
        rw [show j.val + ((m - 1) + 1) = j.val + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      have hv1 : (verts j).1 ∈ (ℓ k).ccwSide :=
        hV_ccw (shiftFin hm0 j (m - 1)) k hk_prev
          (by rw [shiftFin_self_sub_add hm0 j]; exact hjk.symm)
      have hv2 : (V j).1 ∈ (ℓ k).ccwSide := hV_ccw j k hjk.symm hkj1
      have hmem_ccw : z ∈ (ℓ k).ccwSide :=
        (isConvex_ccwSide 𝒞 (hℓ_rep k)).2 (verts j) (V j) hv1 hv2
          (by simpa [ConvexPolygonInDisk.sideSeg_def, hnext_K j] using hzj)
      exact disjoint_left.mp (ℓ k).ccwSide_disjoint_image hmem_ccw (hside_sub_trace k hzk).1

/-- **Section 4.1 Lemma** (Lemma 10, `polygon_metic_charitos_etal_final.tex:829-831`) of
`arXiv:2311.05968`: given any convex polygon $P \subset \mathbb{D}^2$ with respect to a curve
system $\mathcal{C}$, there exists a convex polygon $K \subset \mathbb{D}^2$ strictly containing
$P$ together with its boundary ($\overline{P} \subseteq K$). -/
theorem exists_surrounding_convexPolygon {𝒞 : CurveSystem} (P : ConvexPolygonInDisk 𝒞) :
    ∃ K : ConvexPolygonInDisk 𝒞, closure P.carrier ⊆ K.carrier :=
  let ⟨K, hsub, _⟩ := exists_surrounding_convexPolygon_disjoint_sides P
  ⟨K, hsub⟩

end SurroundingPolygon

/-! ### 2. Section 4: Geodesic Planes `(G1)–(G3)` and Induced Curve System -/

section GeodesicPlane

/-- A proper uniquely geodesic metric plane `(X, ρ)` satisfying properties `(G1)–(G3)` from
Section 4 of `arXiv:2311.05968`, together with a visual compactification
`X ∪ ∂X ≃ₜ ClosedDiskPt` identifying `X` with `Disk2D` and `∂X` with `Circle2D`. -/
structure GeodesicPlaneG123 (X : Type*) [MetricSpace X] where
  /-- Properness of `(X, ρ)`. -/
  properSpace : ProperSpace X
  /-- `(G1)`: unique geodesic segments and unique bi-infinite isometric lines. -/
  isStraight : Metric.IsStraightSpace X
  /-- Geodesic completeness: every geodesic segment extends to a bi-infinite isometric line. -/
  isGeodesicallyComplete : TauCeti.IsGeodesicallyComplete X
  /-- Visual compactification carrier `X ∪ ∂X`. -/
  Xbar : Type*
  /-- Topology on `X ∪ ∂X`. -/
  topXbar : TopologicalSpace Xbar
  /-- Canonical inclusion `X ↪ X ∪ ∂X`. -/
  emb : X → Xbar
  /-- Homeomorphism `X ∪ ∂X ≃ₜ ClosedDiskPt`. -/
  homeo : Xbar ≃ₜ ClosedDiskPt
  /-- `emb` is an open topological embedding of `X` into `X ∪ ∂X`. -/
  isOpenEmbedding_emb : Topology.IsOpenEmbedding emb
  /-- `homeo ∘ emb` maps `X` onto the open unit disk `Disk2D`. -/
  range_homeo_emb : Set.range (fun x : X ↦ (homeo (emb x) : ℂ)) = Disk2D
  /-- Every bi-infinite geodesic line compactifies to a `ProperDiskCurve` whose interior trace
  is the image of `γ` and whose endpoints are its limits at `∓∞`. -/
  line_compactifies : ∀ {γ : ℝ → X}, Metric.IsIsometricLine γ →
    ∃ c : ProperDiskCurve,
      c.diskTrace = (fun x : X ↦ (homeo (emb x) : ℂ)) '' Set.range γ ∧
      Tendsto (fun t : ℝ ↦ (homeo (emb (γ t)) : ℂ)) atBot (𝓝 c.startPt.1) ∧
      Tendsto (fun t : ℝ ↦ (homeo (emb (γ t)) : ℂ)) atTop (𝓝 c.endPt.1)
  /-- `(G2)` existence: any two distinct boundary points are joined by a geodesic line. -/
  exists_line_boundary : ∀ {ξ η : CirclePt}, ξ ≠ η →
    ∃ γ : ℝ → X, Metric.IsIsometricLine γ ∧
      Tendsto (fun t : ℝ ↦ (homeo (emb (γ t)) : ℂ)) atBot (𝓝 ξ.1) ∧
      Tendsto (fun t : ℝ ↦ (homeo (emb (γ t)) : ℂ)) atTop (𝓝 η.1)
  /-- `(G2)` uniqueness: two geodesic lines with the same boundary endpoints have the same image. -/
  unique_line_boundary : ∀ {γ₁ γ₂ : ℝ → X} {ξ η : CirclePt}, ξ ≠ η →
    Metric.IsIsometricLine γ₁ → Metric.IsIsometricLine γ₂ →
    Tendsto (fun t : ℝ ↦ (homeo (emb (γ₁ t)) : ℂ)) atBot (𝓝 ξ.1) →
    Tendsto (fun t : ℝ ↦ (homeo (emb (γ₁ t)) : ℂ)) atTop (𝓝 η.1) →
    Tendsto (fun t : ℝ ↦ (homeo (emb (γ₂ t)) : ℂ)) atBot (𝓝 ξ.1) →
    Tendsto (fun t : ℝ ↦ (homeo (emb (γ₂ t)) : ℂ)) atTop (𝓝 η.1) →
    Set.range γ₁ = Set.range γ₂
  /-- `(G3)` existence: any `x ∈ X` and `ξ ∈ ∂X` are joined by a geodesic ray. -/
  exists_ray_boundary : ∀ (x : X) (ξ : CirclePt),
    ∃ γ : ℝ → X, Metric.IsIsometricRay γ ∧ γ 0 = x ∧
      Tendsto (fun t : ℝ ↦ (homeo (emb (γ t)) : ℂ)) atTop (𝓝 ξ.1)
  /-- `(G3)` uniqueness: two geodesic rays from `x` to `ξ` agree for all `t ≥ 0`. -/
  unique_ray_boundary : ∀ {γ₁ γ₂ : ℝ → X} {x : X} {ξ : CirclePt},
    Metric.IsIsometricRay γ₁ → Metric.IsIsometricRay γ₂ →
    γ₁ 0 = x → γ₂ 0 = x →
    Tendsto (fun t : ℝ ↦ (homeo (emb (γ₁ t)) : ℂ)) atTop (𝓝 ξ.1) →
    Tendsto (fun t : ℝ ↦ (homeo (emb (γ₂ t)) : ℂ)) atTop (𝓝 ξ.1) →
    ∀ t : ℝ, 0 ≤ t → γ₁ t = γ₂ t

attribute [local instance] GeodesicPlaneG123.topXbar

namespace GeodesicPlaneG123

variable {X : Type*} [MetricSpace X]

/-- The induced coordinate map `X → ℂ` landing onto `Disk2D`. -/
def diskMap (G : GeodesicPlaneG123 X) (x : X) : ℂ := (G.homeo (G.emb x) : ℂ)

theorem diskMap_def (G : GeodesicPlaneG123 X) :
    G.diskMap = fun x ↦ (G.homeo (G.emb x) : ℂ) := by rfl

@[simp]
theorem diskMap_apply (G : GeodesicPlaneG123 X) (x : X) :
    G.diskMap x = (G.homeo (G.emb x) : ℂ) := by rfl

theorem diskMap_injective (G : GeodesicPlaneG123 X) : Function.Injective G.diskMap :=
  Subtype.val_injective.comp (G.homeo.injective.comp G.isOpenEmbedding_emb.injective)

theorem diskMap_mem_disk (G : GeodesicPlaneG123 X) (x : X) : G.diskMap x ∈ Disk2D :=
  G.range_homeo_emb ▸ ⟨x, rfl⟩

theorem properDiskCurve_image_eq_closure_diskTrace (c : ProperDiskCurve) :
    c.image = closure c.diskTrace := by
  rw [c.diskTrace_eq_image_Ioo]
  apply Subset.antisymm
  · rintro _ ⟨t, rfl⟩
    have ht : t ∈ closure (Ioo (0 : I) 1) := by
      rw [closure_Ioo (show (0 : I) ≠ 1 from zero_ne_one)]
      exact ⟨unitInterval.nonneg t, unitInterval.le_one t⟩
    exact image_closure_subset_closure_image c.continuous_toFun ⟨t, ht, rfl⟩
  · exact closure_minimal (image_subset_range _ _) c.isClosed_image

theorem isIsometricLine_reparam {γ : ℝ → X} (hγ : Metric.IsIsometricLine γ) (a : ℝ)
    (ε : Bool) :
    Metric.IsIsometricLine (fun t ↦ γ (a + if ε then t else -t)) := by
  rw [Metric.isIsometricLine_iff] at hγ ⊢
  intro s t
  rw [hγ]
  cases ε <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [show a + -s - (a + -t) = -(s - t) by ring, abs_neg]
  · rw [show a + s - (a + t) = s - t by ring]

theorem isIsometricRay_extends_to_line [Metric.IsStraightSpace X] {r : ℝ → X}
    (hr : Metric.IsIsometricRay r) :
    ∃ γ : ℝ → X, Metric.IsIsometricLine γ ∧ ∀ t : ℝ, 0 ≤ t → γ t = r t := by
  have h01 : r 0 ≠ r 1 := by
    intro h
    have hd := Metric.isIsometricRay_iff.mp hr le_rfl zero_le_one
    rw [h, dist_self] at hd; norm_num at hd
  let γ := Metric.IsStraightSpace.geodesicLine (r 0) (r 1) h01
  have hγ_line : Metric.IsIsometricLine γ :=
    Metric.IsStraightSpace.isIsometricLine_geodesicLine (r 0) (r 1) h01
  have hγ0 : γ 0 = r 0 := Metric.IsStraightSpace.geodesicLine_zero (r 0) (r 1) h01
  have hd01 : dist (r 0) (r 1) = 1 := by
    simpa using Metric.isIsometricRay_iff.mp hr le_rfl zero_le_one
  have hγ1 : γ 1 = r 1 := by
    simpa [hd01] using Metric.IsStraightSpace.geodesicLine_dist (r 0) (r 1) h01
  refine ⟨γ, hγ_line, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact hγ0
  · set T : ℝ := max t 1
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right t 1)
    have h0T : r 0 ≠ r T := by
      intro h; have hd := Metric.isIsometricRay_iff.mp hr le_rfl hT_pos.le
      rw [h, dist_self, zero_sub, abs_neg, abs_of_pos hT_pos] at hd; linarith
    have hd0T : dist (r 0) (r T) = T := by
      simpa [abs_of_pos hT_pos] using Metric.isIsometricRay_iff.mp hr le_rfl hT_pos.le
    let γT := Metric.IsStraightSpace.geodesicLine (r 0) (r T) h0T
    have hγT_line : Metric.IsIsometricLine γT :=
      Metric.IsStraightSpace.isIsometricLine_geodesicLine (r 0) (r T) h0T
    have hseg1 : TauCeti.IsGeodesicSegment (fun u ↦ γT (u * T)) (r 0) (r T) := by
      refine ⟨by rw [zero_mul]; exact Metric.IsStraightSpace.geodesicLine_zero (r 0) (r T) h0T,
        by simpa [hd0T] using Metric.IsStraightSpace.geodesicLine_dist (r 0) (r T) h0T,
        fun u _ v _ ↦ ?_⟩
      rw [Metric.isIsometricLine_iff.mp hγT_line, hd0T, ← sub_mul, abs_mul, abs_of_pos hT_pos]
    have hseg2 : TauCeti.IsGeodesicSegment (fun u ↦ r (u * T)) (r 0) (r T) := by
      refine ⟨by simp, by simp, fun u hu v hv ↦ ?_⟩
      rw [Metric.isIsometricRay_iff.mp hr (mul_nonneg hu.1 hT_pos.le) (mul_nonneg hv.1 hT_pos.le),
        hd0T, ← sub_mul, abs_mul, abs_of_pos hT_pos]
    have hagree : ∀ u ∈ Icc (0 : ℝ) 1, γT (u * T) = r (u * T) :=
      Metric.IsUniquelyGeodesicSpace.unique_geodesic hseg1 hseg2
    have hγT1 : γT 1 = r 1 := by
      have h := hagree (1 / T) ⟨by positivity, (div_le_one hT_pos).mpr (le_max_right t 1)⟩
      rwa [div_mul_cancel₀ _ hT_pos.ne'] at h
    have hγT0 : γT 0 = r 0 := Metric.IsStraightSpace.geodesicLine_zero (r 0) (r T) h0T
    have hγeq : γ = γT :=
      Metric.IsStraightSpace.isIsometricLine_unique_of_eq_of_eq zero_ne_one hγ_line hγT_line
        (hγ0.trans hγT0.symm) (hγ1.trans hγT1.symm)
    rw [hγeq]
    have h := hagree (t / T) ⟨by positivity, (div_le_one hT_pos).mpr (le_max_left t 1)⟩
    rwa [div_mul_cancel₀ _ hT_pos.ne'] at h

/-- The curve system on `Disk2D` induced by the compactified geodesic lines of `G` (Section 4 of
`arXiv:2311.05968`). -/
noncomputable def toCurveSystem (G : GeodesicPlaneG123 X) : CurveSystem where
  curves := { c : ProperDiskCurve |
    ∃ γ : ℝ → X, Metric.IsIsometricLine γ ∧
      c.diskTrace = G.diskMap '' Set.range γ ∧
      Tendsto (fun t : ℝ ↦ G.diskMap (γ t)) atBot (𝓝 c.startPt.1) ∧
      Tendsto (fun t : ℝ ↦ G.diskMap (γ t)) atTop (𝓝 c.endPt.1) }
  exists_of_disk {x y} hx hy hxy := by
    have : Metric.IsStraightSpace X := G.isStraight
    obtain ⟨p, rfl⟩ : x ∈ Set.range G.diskMap := G.range_homeo_emb.symm ▸ hx
    obtain ⟨q, rfl⟩ : y ∈ Set.range G.diskMap := G.range_homeo_emb.symm ▸ hy
    have hpq : p ≠ q := fun h ↦ hxy (congrArg G.diskMap h)
    let γ := Metric.IsStraightSpace.geodesicLine p q hpq
    have hγ : Metric.IsIsometricLine γ :=
      Metric.IsStraightSpace.isIsometricLine_geodesicLine p q hpq
    obtain ⟨c, htr, hbot, htop⟩ := G.line_compactifies hγ
    refine ⟨c, ⟨γ, hγ, htr, hbot, htop⟩, ?_, ?_⟩
    · have hp_tr : G.diskMap p ∈ c.diskTrace := by
        rw [htr]
        exact ⟨p, ⟨0, Metric.IsStraightSpace.geodesicLine_zero p q hpq⟩, rfl⟩
      exact hp_tr.1
    · have hq_tr : G.diskMap q ∈ c.diskTrace := by
        rw [htr]
        exact ⟨q, ⟨dist p q, Metric.IsStraightSpace.geodesicLine_dist p q hpq⟩, rfl⟩
      exact hq_tr.1
  unique_of_disk {c₁ c₂} hc₁ hc₂ {x y} hx hy hxy hx₁ hy₁ hx₂ hy₂ := by
    have : Metric.IsStraightSpace X := G.isStraight
    obtain ⟨γ₁, hγ₁, htr₁, _, _⟩ := hc₁
    obtain ⟨γ₂, hγ₂, htr₂, _, _⟩ := hc₂
    have hx₁' : x ∈ G.diskMap '' Set.range γ₁ := htr₁ ▸ ⟨hx₁, hx⟩
    have hy₁' : y ∈ G.diskMap '' Set.range γ₁ := htr₁ ▸ ⟨hy₁, hy⟩
    have hx₂' : x ∈ G.diskMap '' Set.range γ₂ := htr₂ ▸ ⟨hx₂, hx⟩
    have hy₂' : y ∈ G.diskMap '' Set.range γ₂ := htr₂ ▸ ⟨hy₂, hy⟩
    obtain ⟨_, ⟨s₁, rfl⟩, hs₁⟩ := hx₁'
    obtain ⟨_, ⟨t₁, rfl⟩, ht₁⟩ := hy₁'
    obtain ⟨_, ⟨s₂, rfl⟩, hs₂⟩ := hx₂'
    obtain ⟨_, ⟨t₂, rfl⟩, ht₂⟩ := hy₂'
    have hxs : γ₁ s₁ = γ₂ s₂ := G.diskMap_injective (hs₁.trans hs₂.symm)
    have hyt : γ₁ t₁ = γ₂ t₂ := G.diskMap_injective (ht₁.trans ht₂.symm)
    have hst₁ : s₁ ≠ t₁ := fun h ↦ hxy (hs₁.symm.trans (by rw [h, ht₁]))
    have hdist : |s₁ - t₁| = |s₂ - t₂| := by
      rw [← Metric.isIsometricLine_iff.mp hγ₁ s₁ t₁, ← Metric.isIsometricLine_iff.mp hγ₂ s₂ t₂,
        hxs, hyt]
    have hrng : Set.range γ₁ = Set.range γ₂ := by
      rcases abs_eq_abs.mp hdist with heq | heq
      · let γ₂' : ℝ → X := fun u ↦ γ₂ ((s₂ - s₁) + u)
        have hγ₂' : Metric.IsIsometricLine γ₂' := isIsometricLine_reparam hγ₂ (s₂ - s₁) true
        have h1 : γ₁ s₁ = γ₂' s₁ := by simp [γ₂', hxs]
        have h2 : γ₁ t₁ = γ₂' t₁ := by
          have : s₂ - s₁ + t₁ = t₂ := by linarith
          simp [γ₂', this, hyt]
        have heq_fn : γ₁ = γ₂' :=
          Metric.IsStraightSpace.isIsometricLine_unique_of_eq_of_eq hst₁ hγ₁ hγ₂' h1 h2
        ext p; rw [heq_fn]; simp only [mem_range, γ₂']
        exact ⟨fun ⟨u, hu⟩ ↦ ⟨s₂ - s₁ + u, hu⟩, fun ⟨v, hv⟩ ↦ ⟨v - (s₂ - s₁), by simpa using hv⟩⟩
      · let γ₂' : ℝ → X := fun u ↦ γ₂ ((s₂ + s₁) + -u)
        have hγ₂' : Metric.IsIsometricLine γ₂' := isIsometricLine_reparam hγ₂ (s₂ + s₁) false
        have h1 : γ₁ s₁ = γ₂' s₁ := by simp [γ₂', hxs]
        have h2 : γ₁ t₁ = γ₂' t₁ := by
          have : s₂ + s₁ + -t₁ = t₂ := by linarith
          simp [γ₂', this, hyt]
        have heq_fn : γ₁ = γ₂' :=
          Metric.IsStraightSpace.isIsometricLine_unique_of_eq_of_eq hst₁ hγ₁ hγ₂' h1 h2
        ext p; rw [heq_fn]; simp only [mem_range, γ₂']
        exact ⟨fun ⟨u, hu⟩ ↦ ⟨s₂ + s₁ + -u, hu⟩,
          fun ⟨v, hv⟩ ↦ ⟨s₂ + s₁ - v, by convert hv using 2; ring⟩⟩
    rw [properDiskCurve_image_eq_closure_diskTrace c₁,
      properDiskCurve_image_eq_closure_diskTrace c₂, htr₁, htr₂, hrng]
  exists_of_circle {ξ η} hξη := by
    obtain ⟨γ, hγ, hbot, htop⟩ := G.exists_line_boundary hξη
    obtain ⟨c, htr, hcb, hct⟩ := G.line_compactifies hγ
    have hs : c.startPt = ξ := Subtype.ext (tendsto_nhds_unique hcb hbot)
    have he : c.endPt = η := Subtype.ext (tendsto_nhds_unique hct htop)
    exact ⟨c, ⟨γ, hγ, htr, hcb, hct⟩, by rw [ProperDiskCurve.endpoints_def, hs, he]⟩
  unique_of_circle {c₁ c₂} hc₁ hc₂ {ξ η} hξη he₁ he₂ := by
    obtain ⟨γ₁, hγ₁, htr₁, hb₁, ht₁⟩ := hc₁
    obtain ⟨γ₂, hγ₂, htr₂, hb₂, ht₂⟩ := hc₂
    have horient : ∀ {c : ProperDiskCurve} {γ : ℝ → X}, Metric.IsIsometricLine γ →
        c.endpoints = {ξ, η} →
        Tendsto (fun t ↦ G.diskMap (γ t)) atBot (𝓝 c.startPt.1) →
        Tendsto (fun t ↦ G.diskMap (γ t)) atTop (𝓝 c.endPt.1) →
        ∃ γ' : ℝ → X, Metric.IsIsometricLine γ' ∧ Set.range γ' = Set.range γ ∧
          Tendsto (fun t ↦ G.diskMap (γ' t)) atBot (𝓝 ξ.1) ∧
          Tendsto (fun t ↦ G.diskMap (γ' t)) atTop (𝓝 η.1) := by
      intro c γ hγ hend hb ht
      have hs : c.startPt ∈ ({ξ, η} : Set CirclePt) := hend ▸ c.startPt_mem_endpoints
      have he : c.endPt ∈ ({ξ, η} : Set CirclePt) := hend ▸ c.endPt_mem_endpoints
      rcases hs with hs | hs <;> rcases he with he | he
      · exact (c.startPt_ne_endPt (hs.trans he.symm)).elim
      · exact ⟨γ, hγ, rfl, hs ▸ hb, he ▸ ht⟩
      · refine ⟨fun t ↦ γ (-t), hγ.neg, ?_, ?_, ?_⟩
        · ext p; exact ⟨fun ⟨t, ht'⟩ ↦ ⟨-t, ht'⟩, fun ⟨t, ht'⟩ ↦ ⟨-t, by simpa using ht'⟩⟩
        · exact (he ▸ ht).comp tendsto_neg_atBot_atTop
        · exact (hs ▸ hb).comp tendsto_neg_atTop_atBot
      · exact (c.startPt_ne_endPt (hs.trans he.symm)).elim
    obtain ⟨γ₁', hγ₁', hr₁, hb₁', ht₁'⟩ := horient hγ₁ he₁ hb₁ ht₁
    obtain ⟨γ₂', hγ₂', hr₂, hb₂', ht₂'⟩ := horient hγ₂ he₂ hb₂ ht₂
    have hrng : Set.range γ₁' = Set.range γ₂' :=
      G.unique_line_boundary hξη hγ₁' hγ₂' hb₁' ht₁' hb₂' ht₂'
    rw [properDiskCurve_image_eq_closure_diskTrace c₁,
      properDiskCurve_image_eq_closure_diskTrace c₂, htr₁, htr₂, ← hr₁, ← hr₂, hrng]
  exists_of_disk_circle {x ξ} hx := by
    have : Metric.IsStraightSpace X := G.isStraight
    obtain ⟨p, rfl⟩ : x ∈ Set.range G.diskMap := G.range_homeo_emb.symm ▸ hx
    obtain ⟨r, hr, hr0, hrtop⟩ := G.exists_ray_boundary p ξ
    obtain ⟨γ, hγ, hγr⟩ := isIsometricRay_extends_to_line hr
    have hγtop : Tendsto (fun t ↦ G.diskMap (γ t)) atTop (𝓝 ξ.1) := by
      refine hrtop.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [hγr t ht, diskMap_apply]
    obtain ⟨c, htr, hcb, hct⟩ := G.line_compactifies hγ
    have he : c.endPt = ξ := Subtype.ext (tendsto_nhds_unique hct hγtop)
    refine ⟨c, ⟨γ, hγ, htr, hcb, hct⟩, ?_, he ▸ c.endPt_mem_endpoints⟩
    have hp_tr : G.diskMap p ∈ c.diskTrace := by
      rw [htr]
      exact ⟨p, ⟨0, (hγr 0 le_rfl).trans hr0⟩, rfl⟩
    exact hp_tr.1
  unique_of_disk_circle {c₁ c₂} hc₁ hc₂ {x ξ} hx hx₁ hξ₁ hx₂ hξ₂ := by
    have : Metric.IsStraightSpace X := G.isStraight
    obtain ⟨γ₁, hγ₁, htr₁, hb₁, ht₁⟩ := hc₁
    obtain ⟨γ₂, hγ₂, htr₂, hb₂, ht₂⟩ := hc₂
    obtain ⟨p, rfl⟩ : x ∈ Set.range G.diskMap := G.range_homeo_emb.symm ▸ hx
    have hshift : ∀ {c : ProperDiskCurve} {γ : ℝ → X}, Metric.IsIsometricLine γ →
        c.diskTrace = G.diskMap '' Set.range γ → G.diskMap p ∈ c.image → ξ ∈ c.endpoints →
        Tendsto (fun t ↦ G.diskMap (γ t)) atBot (𝓝 c.startPt.1) →
        Tendsto (fun t ↦ G.diskMap (γ t)) atTop (𝓝 c.endPt.1) →
        ∃ ρ : ℝ → X, Metric.IsIsometricLine ρ ∧ Set.range ρ = Set.range γ ∧ ρ 0 = p ∧
          Tendsto (fun t ↦ G.diskMap (ρ t)) atTop (𝓝 ξ.1) := by
      intro c γ hγ htr hp hξ hb ht
      have hp' : G.diskMap p ∈ G.diskMap '' Set.range γ := htr ▸ ⟨hp, G.diskMap_mem_disk p⟩
      obtain ⟨_, ⟨t₀, rfl⟩, ht₀⟩ := hp'
      have hγt₀ : γ t₀ = p := G.diskMap_injective ht₀
      rcases hξ with hξ | hξ
      · refine ⟨fun t ↦ γ (t₀ + -t), isIsometricLine_reparam hγ t₀ false, ?_, by simpa using hγt₀,
          ?_⟩
        · ext q; exact ⟨fun ⟨t, h⟩ ↦ ⟨t₀ + -t, h⟩, fun ⟨s, h⟩ ↦ ⟨t₀ - s, by simpa using h⟩⟩
        · have hlim : Tendsto (fun t : ℝ ↦ t₀ + -t) atTop atBot :=
            tendsto_atBot_add_const_left atTop t₀ tendsto_neg_atTop_atBot
          exact (hξ ▸ hb).comp hlim
      · refine ⟨fun t ↦ γ (t₀ + t), isIsometricLine_reparam hγ t₀ true, ?_, by simpa using hγt₀,
          ?_⟩
        · ext q; exact ⟨fun ⟨t, h⟩ ↦ ⟨t₀ + t, h⟩, fun ⟨s, h⟩ ↦ ⟨s - t₀, by simpa using h⟩⟩
        · exact (hξ ▸ ht).comp (tendsto_atTop_add_const_left atTop t₀ tendsto_id)
    obtain ⟨ρ₁, hρ₁, hr₁, hρ₁0, hρ₁top⟩ := hshift hγ₁ htr₁ hx₁ hξ₁ hb₁ ht₁
    obtain ⟨ρ₂, hρ₂, hr₂, hρ₂0, hρ₂top⟩ := hshift hγ₂ htr₂ hx₂ hξ₂ hb₂ ht₂
    have hagree := G.unique_ray_boundary hρ₁.isIsometricRay hρ₂.isIsometricRay
      hρ₁0 hρ₂0 hρ₁top hρ₂top
    have hρeq : ρ₁ = ρ₂ :=
      Metric.IsStraightSpace.isIsometricLine_unique_of_eq_of_eq zero_ne_one hρ₁ hρ₂
        (hagree 0 le_rfl) (hagree 1 zero_le_one)
    rw [properDiskCurve_image_eq_closure_diskTrace c₁,
      properDiskCurve_image_eq_closure_diskTrace c₂, htr₁, htr₂, ← hr₁, ← hr₂, hρeq]

theorem mem_toCurveSystem_curves_iff (G : GeodesicPlaneG123 X) (c : ProperDiskCurve) :
    c ∈ G.toCurveSystem.curves ↔
      ∃ γ : ℝ → X, Metric.IsIsometricLine γ ∧
        c.diskTrace = G.diskMap '' Set.range γ ∧
        Tendsto (fun t : ℝ ↦ G.diskMap (γ t)) atBot (𝓝 c.startPt.1) ∧
        Tendsto (fun t : ℝ ↦ G.diskMap (γ t)) atTop (𝓝 c.endPt.1) := by
  exact (Iff.rfl : c ∈ G.toCurveSystem.curves ↔ _)

/-- Every convex polygon in a `(G1)–(G3)` geodesic plane is strictly contained (with its boundary)
in a surrounding convex polygon (Lemma 10, `polygon_metic_charitos_etal_final.tex:829-831`). -/
theorem exists_surrounding_convexPolygon (G : GeodesicPlaneG123 X)
    (P : ConvexPolygonInDisk G.toCurveSystem) :
    ∃ K : ConvexPolygonInDisk G.toCurveSystem, closure P.carrier ⊆ K.carrier :=
  @Papers.arxiv_2311_05968.exists_surrounding_convexPolygon G.toCurveSystem P

/-- Strengthened Section 4.1 Lemma on `GeodesicPlaneG123` also providing pairwise disjoint
half-open boundary sides for the surrounding convex polygon. -/
theorem exists_surrounding_convexPolygon_disjoint_sides (G : GeodesicPlaneG123 X)
    (P : ConvexPolygonInDisk G.toCurveSystem) :
    ∃ K : ConvexPolygonInDisk G.toCurveSystem, closure P.carrier ⊆ K.carrier ∧
      Pairwise fun j k : Fin K.numSides ↦
        Disjoint (K.sideSeg j \ {(K.verts (K.nextIdx j)).1})
          (K.sideSeg k \ {(K.verts (K.nextIdx k)).1}) :=
  @Papers.arxiv_2311_05968.exists_surrounding_convexPolygon_disjoint_sides G.toCurveSystem P

end GeodesicPlaneG123

end GeodesicPlane


end Papers.arxiv_2311_05968
