module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornelius Brand, Robert Ganian, Sebastian
   Röder, Florian Schager, "Fixed-Parameter Algorithms for Computing RAC Drawings of Graphs",
   arXiv:2308.10600, https://arxiv.org/abs/2308.10600. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_2308_10600.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Elementary Barycentric Non-Planarity of Straight-Line `K_5` and `K_{3,3}`

Provides purely algebraic, zero-topology proofs that every straight-line drawing of `K_5` or
`K_{3,3}` contains at least one proper edge crossing. These drive the forbidden-subgraph
theorems for `K_6`, `K_{3,5}`, and `K_{4,4}` without pulling in topological Jordan-curve machinery.

## Main results

* `not_collinear_complete`: no three distinct vertices in a straight-line drawing of `completeGraph`
  are collinear.
* `barycentric_coords`: unique barycentric coordinate representation wrt a non-degenerate triangle.
* `exists_crossing_completeGraph_five`: every straight-line drawing of `completeGraph V` on five
  distinct vertices has a proper crossing.
* `exists_crossing_completeBipartite_three_three`: every straight-line drawing of
  `completeBipartiteGraph A B` on `3 + 3` distinct vertices has a proper crossing.
-/

public section

namespace Papers.arxiv_2308_10600

open SimpleGraph

/-- No three distinct vertices in a straight-line drawing of a complete graph are collinear. -/
theorem not_collinear_complete {V : Type*}
    (D : StraightLineDrawing (completeGraph V)) {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    cross2 (D.vertex b - D.vertex a) (D.vertex c - D.vertex a) ≠ 0 := by
  intro h0
  have hba : D.vertex b - D.vertex a ≠ 0 :=
    sub_ne_zero.mpr (fun h => hab (D.vertex_injective h).symm)
  obtain ⟨t, ht⟩ := exists_smul_eq_of_cross2_eq_zero hba h0
  rcases lt_trichotomy t 0 with htneg | rfl | htpos
  · apply D.vertex_notMem_openSeg hbc.symm a
    refine (onOpenSeg_iff _ _ _).mpr
      ⟨-t / (1 - t),
       ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
    rw [segPt_eq]
    have hc_eq : D.vertex c = D.vertex a + t • (D.vertex b - D.vertex a) := eq_add_of_sub_eq' ht
    rw [hc_eq]; simp only [Complex.real_smul]; push_cast
    have hne : (1 : ℂ) - (t : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.mpr (by linarith)
    field_simp [hne]; ring
  · rw [zero_smul] at ht
    exact hac (D.vertex_injective (sub_eq_zero.mp ht).symm)
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · apply D.vertex_notMem_openSeg hab c
      refine (onOpenSeg_iff _ _ _).mpr ⟨t, ⟨htpos, ht1⟩, ?_⟩
      rw [segPt_eq, ← ht]; ring
    · rw [one_smul] at ht
      exact hbc (D.vertex_injective (sub_left_inj.mp ht).symm)
    · apply D.vertex_notMem_openSeg hac b
      refine (onOpenSeg_iff _ _ _).mpr ⟨t⁻¹, ⟨inv_pos.mpr htpos, inv_lt_one_of_one_lt₀ ht1⟩, ?_⟩
      rw [segPt_eq, ht, smul_smul, inv_mul_cancel₀ htpos.ne', one_smul]; ring

/-- Barycentric decomposition of any point `x` with respect to a non-degenerate triangle
`(a, b, c)`. -/
theorem barycentric_coords {a b c x : ℂ} (hΔ : cross2 (b - a) (c - a) ≠ 0) :
    ∃ α β γ : ℝ, α + β + γ = 1 ∧ x = α • a + β • b + γ • c ∧
      α = cross2 (c - b) (x - b) / cross2 (b - a) (c - a) ∧
      β = cross2 (x - a) (c - a) / cross2 (b - a) (c - a) ∧
      γ = cross2 (b - a) (x - a) / cross2 (b - a) (c - a) := by
  set Δ := cross2 (b - a) (c - a)
  refine ⟨cross2 (c - b) (x - b) / Δ, cross2 (x - a) (c - a) / Δ,
    cross2 (b - a) (x - a) / Δ, ?_, ?_, rfl, rfl, rfl⟩
  · field_simp [hΔ]
    simp only [Δ, cross2_eq, Complex.sub_re, Complex.sub_im]; ring
  · apply Complex.ext
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      field_simp [hΔ]
      simp only [Δ, cross2_eq, Complex.sub_re, Complex.sub_im]; ring
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      field_simp [hΔ]
      simp only [Δ, cross2_eq, Complex.sub_re, Complex.sub_im]; ring

/-- Core algebraic crossing lemma: given `d = l' • a + m' • b + n' • c` and
`e = al' • a + be' • b + ga' • c` with `l' + m' + n' = 1`, `al' + be' + ga' = 1`,
`0 ≤ l', m', n', al', be', ga'`, `0 < m'`, `0 < be'`, `ga' * m' < be' * n'`, and
`be' * l' < al' * m'`, the open segments `(c, e)` and `(d, a)` properly cross. -/
private theorem segProperCrosses_of_bary_ratios {a b c d e : ℂ} {l' m' n' al' be' ga' : ℝ}
    (_hl' : 0 ≤ l') (hm' : 0 < m') (_hn' : 0 ≤ n') (hs1 : l' + m' + n' = 1)
    (_hal' : 0 ≤ al') (hbe' : 0 < be') (_hga' : 0 ≤ ga') (hs2 : al' + be' + ga' = 1)
    (hd' : d = l' • a + m' • b + n' • c) (he' : e = al' • a + be' • b + ga' • c)
    (hlt1 : ga' * m' < be' * n') (hlt2 : be' * l' < al' * m') :
    SegProperCrosses c e d a := by
  set den := al' * m' + be' * (1 - l')
  have hden_eq : den = m' + (be' * n' - ga' * m') := by dsimp [den]; nlinarith
  have hden_gt : m' < den := by linarith
  have hden_pos : 0 < den := by linarith
  set s := m' / den
  set t := (al' * m' - be' * l') / den
  have hs_oo : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos hm' hden_pos, (div_lt_one hden_pos).mpr hden_gt⟩
  have ht_oo : t ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos (by linarith) hden_pos, (div_lt_one hden_pos).mpr ?_⟩
    dsimp [den]; nlinarith
  refine (segProperCrosses_iff _ _ _ _).mpr ⟨s, hs_oo, t, ht_oo, ?_⟩
  rw [segPt_eq, segPt_eq, hd', he']
  simp only [Complex.real_smul, s, t]
  have hden_c : (den : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_pos.ne'
  have h1 : (l' : ℂ) + (m' : ℂ) + (n' : ℂ) = 1 := by exact_mod_cast hs1
  have h2 : (al' : ℂ) + (be' : ℂ) + (ga' : ℂ) = 1 := by exact_mod_cast hs2
  have hn_sub : (n' : ℂ) = 1 - (l' : ℂ) - (m' : ℂ) := by linear_combination h1
  have hg_sub : (ga' : ℂ) = 1 - (al' : ℂ) - (be' : ℂ) := by linear_combination h2
  have hden_c_eq : (den : ℂ) = (al' : ℂ) * (m' : ℂ) + (be' : ℂ) * (1 - (l' : ℂ)) := by
    dsimp [den]; push_cast; ring
  push_cast; field_simp [hden_c]
  rw [hden_c_eq, hn_sub, hg_sub]; ring

/-- Elementary crossing witness when two vertices `d, e` lie strictly inside `△ a b c`. -/
private theorem exists_crossing_of_two_inside_triangle {V : Type*}
    (D : StraightLineDrawing (completeGraph V)) {a b c d e : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hda : d ≠ a) (hdb : d ≠ b) (hdc : d ≠ c)
    (hea : e ≠ a) (heb : e ≠ b) (hec : e ≠ c) (hde : d ≠ e)
    {la mu nu al be ga : ℝ}
    (hla : 0 < la) (hmu : 0 < mu) (hnu : 0 < nu) (hsum1 : la + mu + nu = 1)
    (hal : 0 < al) (hbe : 0 < be) (hga : 0 < ga) (hsum2 : al + be + ga = 1)
    (hd : D.vertex d = la • D.vertex a + mu • D.vertex b + nu • D.vertex c)
    (he : D.vertex e = al • D.vertex a + be • D.vertex b + ga • D.vertex c) :
    ∃ (x y z w : V), x ≠ y ∧ z ≠ w ∧ s(x, y) ≠ s(z, w) ∧
      SegProperCrosses (D.vertex x) (D.vertex y) (D.vertex z) (D.vertex w) := by
  have hord : ∀ (a' b' c' : V) {l' m' n' al' be' ga' : ℝ},
      a' ≠ c' → d ≠ a' → d ≠ c' → e ≠ c' →
      0 < l' → 0 < m' → 0 < n' → l' + m' + n' = 1 →
      0 < al' → 0 < be' → 0 < ga' → al' + be' + ga' = 1 →
      D.vertex d = l' • D.vertex a' + m' • D.vertex b' + n' • D.vertex c' →
      D.vertex e = al' • D.vertex a' + be' • D.vertex b' + ga' • D.vertex c' →
      ga' * m' < be' * n' → be' * l' < al' * m' →
      ∃ (x y z w : V), x ≠ y ∧ z ≠ w ∧ s(x, y) ≠ s(z, w) ∧
        SegProperCrosses (D.vertex x) (D.vertex y) (D.vertex z) (D.vertex w) := by
    intro a' b' c' l' m' n' al' be' ga' hac' hda' hdc' hec'
      hl' hm' hn' hs1 hal' hbe' hga' hs2 hd' he' hlt1 hlt2
    refine ⟨c', e, d, a', hec'.symm, hda', ?_,
      segProperCrosses_of_bary_ratios hl'.le hm' hn'.le hs1 hal'.le hbe' hga'.le hs2 hd' he'
        hlt1 hlt2⟩
    intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hdc' h1.symm
    · exact hac' h1.symm
  have hne_ratio : ∀ (p q r : V) (lp mp np ap bp gp : ℝ),
      d ≠ r → e ≠ r → lp + mp + np = 1 → ap + bp + gp = 1 →
      D.vertex d = lp • D.vertex p + mp • D.vertex q + np • D.vertex r →
      D.vertex e = ap • D.vertex p + bp • D.vertex q + gp • D.vertex r →
      ap * mp ≠ bp * lp := by
    intro p q r lp mp np ap bp gp hdr her hs1 hs2 hd' he' hEq
    apply not_collinear_complete D hdr.symm her.symm hde
    rw [hd', he', cross2_eq]
    have hdiff1 : lp • D.vertex p + mp • D.vertex q + np • D.vertex r - D.vertex r =
        lp • (D.vertex p - D.vertex r) + mp • (D.vertex q - D.vertex r) := by
      have h1 : (lp : ℂ) + (mp : ℂ) + (np : ℂ) = 1 := by exact_mod_cast hs1
      have hn : (np : ℂ) = 1 - (lp : ℂ) - (mp : ℂ) := by linear_combination h1
      simp only [Complex.real_smul]; rw [hn]; ring
    have hdiff2 : ap • D.vertex p + bp • D.vertex q + gp • D.vertex r - D.vertex r =
        ap • (D.vertex p - D.vertex r) + bp • (D.vertex q - D.vertex r) := by
      have h2 : (ap : ℂ) + (bp : ℂ) + (gp : ℂ) = 1 := by exact_mod_cast hs2
      have hg : (gp : ℂ) = 1 - (ap : ℂ) - (bp : ℂ) := by linear_combination h2
      simp only [Complex.real_smul]; rw [hg]; ring
    rw [hdiff1, hdiff2]
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    linear_combination ((D.vertex q - D.vertex r).re * (D.vertex p - D.vertex r).im -
      (D.vertex p - D.vertex r).re * (D.vertex q - D.vertex r).im) * hEq
  have hne1 : al * mu ≠ be * la := hne_ratio a b c la mu nu al be ga hdc hec hsum1 hsum2 hd he
  have hne2 : be * nu ≠ ga * mu :=
    hne_ratio b c a mu nu la be ga al hda hea (by linarith) (by linarith)
      (by rw [hd]; abel) (by rw [he]; abel)
  have hne3 : ga * la ≠ al * nu :=
    hne_ratio c a b nu la mu ga al be hdb heb (by linarith) (by linarith)
      (by rw [hd]; abel) (by rw [he]; abel)
  rcases lt_or_gt_of_ne hne1 with h1 | h1 <;>
    rcases lt_or_gt_of_ne hne2 with h2 | h2 <;>
    rcases lt_or_gt_of_ne hne3 with h3 | h3
  · exfalso
    have p1 : (al * mu) * (be * nu) < (be * la) * (ga * mu) :=
      mul_lt_mul'' h1 h2 (mul_pos hal hmu).le (mul_pos hbe hnu).le
    have p2 : (be * mu) * (al * nu) < (be * mu) * (ga * la) := by linarith
    have hlt : al * nu < ga * la := lt_of_mul_lt_mul_left p2 (mul_pos hbe hmu).le
    linarith
  · exact hord c b a hac.symm hdc hda hea hnu hmu hla (by linarith) hga hbe hal (by linarith)
      (by rw [hd]; abel) (by rw [he]; abel) h1 h2
  · exact hord b a c hbc hdb hdc hec hmu hla hnu (by linarith) hbe hal hga (by linarith)
      (by rw [hd]; abel) (by rw [he]; abel) h3 h1
  · exact hord b c a hab.symm hdb hda hea hmu hnu hla (by linarith) hbe hga hal (by linarith)
      (by rw [hd]; abel) (by rw [he]; abel) h3 h2
  · exact hord a c b hab hda hdb heb hla hnu hmu (by linarith) hal hga hbe (by linarith)
      (by rw [hd]; abel) (by rw [he]; abel) h2 h3
  · exact hord c a b hbc.symm hdc hdb heb hnu hla hmu (by linarith) hga hal hbe (by linarith)
      (by rw [hd]; abel) (by rw [he]; abel) h1 h3
  · exact hord a b c hac hda hdc hec hla hmu hnu hsum1 hal hbe hga hsum2 hd he h2 h1
  · exfalso
    have p1 : (be * la) * (ga * mu) < (al * mu) * (be * nu) :=
      mul_lt_mul'' h1 h2 (mul_pos hbe hla).le (mul_pos hga hmu).le
    have p2 : (be * mu) * (ga * la) < (be * mu) * (al * nu) := by linarith
    have hlt : ga * la < al * nu := lt_of_mul_lt_mul_left p2 (mul_pos hbe hmu).le
    linarith

/-- Elementary Radon/barycentric proof that every straight-line drawing of `K_5` (or any complete
graph with five distinct vertices) contains at least one proper crossing. -/
theorem exists_crossing_completeGraph_five {V : Type*}
    (D : StraightLineDrawing (completeGraph V)) (v0 v1 v2 v3 v4 : V)
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4)
    (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h34 : v3 ≠ v4) :
    ∃ (a b c d : V), a ≠ b ∧ c ≠ d ∧ s(a, b) ≠ s(c, d) ∧
      SegProperCrosses (D.vertex a) (D.vertex b) (D.vertex c) (D.vertex d) := by
  have h21 : ∀ {u v w x : V} {p q r : ℝ}, u ≠ v → u ≠ w → v ≠ w → x ≠ w →
      0 < p → 0 < q → r < 0 → p + q + r = 1 →
      D.vertex x = p • D.vertex u + q • D.vertex v + r • D.vertex w →
      ∃ (a b c d : V), a ≠ b ∧ c ≠ d ∧ s(a, b) ≠ s(c, d) ∧
        SegProperCrosses (D.vertex a) (D.vertex b) (D.vertex c) (D.vertex d) := by
    intro u v w x p q r huv huw hvw hxw hp hq hr hsum hx
    refine ⟨w, x, u, v, hxw.symm, huv, ?_, (segProperCrosses_iff _ _ _ _).mpr
      ⟨1 / (1 - r), ⟨div_pos one_pos (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩,
       q / (1 - r), ⟨div_pos hq (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩⟩
    · intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact huw h1.symm
      · exact hvw h1.symm
    · rw [segPt_eq, segPt_eq, hx]
      simp only [Complex.real_smul]
      have hne : (1 : ℂ) - (r : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
        exact Complex.ofReal_ne_zero.mpr (by linarith)
      have hs : (p : ℂ) + (q : ℂ) + (r : ℂ) = 1 := by exact_mod_cast hsum
      have hp_sub : (p : ℂ) = 1 - (q : ℂ) - (r : ℂ) := by linear_combination hs
      push_cast; field_simp [hne]; rw [hp_sub]; ring
  have hfrom_inside : ∀ {a b c d e : V} {la mu nu : ℝ},
      a ≠ b → a ≠ c → b ≠ c → d ≠ a → d ≠ b → d ≠ c →
      e ≠ a → e ≠ b → e ≠ c → d ≠ e →
      0 < la → 0 < mu → 0 < nu → la + mu + nu = 1 →
      D.vertex d = la • D.vertex a + mu • D.vertex b + nu • D.vertex c →
      ∃ (x y z w : V), x ≠ y ∧ z ≠ w ∧ s(x, y) ≠ s(z, w) ∧
        SegProperCrosses (D.vertex x) (D.vertex y) (D.vertex z) (D.vertex w) := by
    intro a b c d e la mu nu hab hac hbc hda hdb hdc hea heb hec hde hla hmu hnu hs1 hd
    have hΔ := not_collinear_complete D hab hac hbc
    obtain ⟨al, be, ga, hs2, he, hal_eq, hbe_eq, hga_eq⟩ := barycentric_coords (x := D.vertex e) hΔ
    have hal0 : al ≠ 0 := by
      rw [hal_eq]; exact div_ne_zero (not_collinear_complete D hbc heb.symm hec.symm) hΔ
    have hbe0 : be ≠ 0 := by
      rw [hbe_eq]; exact div_ne_zero (not_collinear_complete D hea.symm hac hec) hΔ
    have hga0 : ga ≠ 0 := by
      rw [hga_eq]; exact div_ne_zero (not_collinear_complete D hab hea.symm heb.symm) hΔ
    have h12_case : ∀ {a' b' c' : V} {l' m' n' al' be' ga' : ℝ},
        a' ≠ b' → a' ≠ c' → b' ≠ c' → d ≠ a' → d ≠ b' → d ≠ c' →
        e ≠ a' → e ≠ b' → e ≠ c' →
        0 < l' → 0 < m' → 0 < n' → l' + m' + n' = 1 →
        0 < al' → be' < 0 → ga' < 0 → al' + be' + ga' = 1 →
        D.vertex d = l' • D.vertex a' + m' • D.vertex b' + n' • D.vertex c' →
        D.vertex e = al' • D.vertex a' + be' • D.vertex b' + ga' • D.vertex c' →
        ∃ (x y z w : V), x ≠ y ∧ z ≠ w ∧ s(x, y) ≠ s(z, w) ∧
          SegProperCrosses (D.vertex x) (D.vertex y) (D.vertex z) (D.vertex w) := by
      intro a' b' c' l' m' n' al' be' ga' hab' hac' hbc' hda' hdb' hdc' hea' heb' hec'
        hl' hm' hn' hsd hal' hbe' hga' hse hd' he'
      have ha'_eq : D.vertex a' =
          (1 / al') • D.vertex e + (-be' / al') • D.vertex b' + (-ga' / al') • D.vertex c' := by
        have hne : (al' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hal'.ne'
        rw [he']; simp only [Complex.real_smul]; push_cast; field_simp [hne]; ring
      have hd'_eq : D.vertex d =
          (l' / al') • D.vertex e + (m' - l' * be' / al') • D.vertex b' +
            (n' - l' * ga' / al') • D.vertex c' := by
        rw [hd', ha'_eq]; simp only [Complex.real_smul]; push_cast
        have hne : (al' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hal'.ne'
        field_simp [hne]; ring
      exact exists_crossing_of_two_inside_triangle D heb' hec' hbc' hde hdb' hdc'
        hea'.symm hab' hac' hda'
        (div_pos hl' hal')
        (by linarith [div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hl' hbe') hal'])
        (by linarith [div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hl' hga') hal'])
        (by field_simp [hal'.ne']; nlinarith)
        (div_pos one_pos hal') (div_pos (by linarith) hal') (div_pos (by linarith) hal')
        (by field_simp [hal'.ne']; linarith) hd'_eq ha'_eq
    rcases lt_or_gt_of_ne hal0 with hal_n | hal_p <;>
      rcases lt_or_gt_of_ne hbe0 with hbe_n | hbe_p <;>
      rcases lt_or_gt_of_ne hga0 with hga_n | hga_p
    · linarith
    · exact h12_case hac.symm hbc.symm hab hdc hda hdb hec hea heb hnu hla hmu (by linarith)
        hga_p hal_n hbe_n (by linarith) (by rw [hd]; abel) (by rw [he]; abel)
    · exact h12_case hab.symm hbc hac hdb hda hdc heb hea hec hmu hla hnu (by linarith)
        hbe_p hal_n hga_n (by linarith) (by rw [hd]; abel) (by rw [he]; abel)
    · exact h21 hbc hab.symm hac.symm hea hbe_p hga_p hal_n (by linarith) (by rw [he]; abel)
    · exact h12_case hab hac hbc hda hdb hdc hea heb hec hla hmu hnu hs1
        hal_p hbe_n hga_n hs2 hd he
    · exact h21 hac hab hbc.symm heb hal_p hga_p hbe_n (by linarith) (by rw [he]; abel)
    · exact h21 hab hac hbc hec hal_p hbe_p hga_n hs2 he
    · exact exists_crossing_of_two_inside_triangle D hab hac hbc hda hdb hdc hea heb hec hde
        hla hmu hnu hs1 hal_p hbe_p hga_p hs2 hd he
  have hΔ := not_collinear_complete D h01 h02 h12
  obtain ⟨la, mu, nu, hs, hv3, hla_eq, hmu_eq, hnu_eq⟩ := barycentric_coords (x := D.vertex v3) hΔ
  have hla0 : la ≠ 0 := by
    rw [hla_eq]; exact div_ne_zero (not_collinear_complete D h12 h13 h23) hΔ
  have hmu0 : mu ≠ 0 := by
    rw [hmu_eq]; exact div_ne_zero (not_collinear_complete D h03 h02 h23.symm) hΔ
  have hnu0 : nu ≠ 0 := by
    rw [hnu_eq]; exact div_ne_zero (not_collinear_complete D h01 h03 h13) hΔ
  rcases lt_or_gt_of_ne hla0 with hla_n | hla_p <;>
    rcases lt_or_gt_of_ne hmu0 with hmu_n | hmu_p <;>
    rcases lt_or_gt_of_ne hnu0 with hnu_n | hnu_p
  · linarith
  · have hv2 : D.vertex v2 =
        (1 / nu) • D.vertex v3 + (-la / nu) • D.vertex v0 + (-mu / nu) • D.vertex v1 := by
      rw [hv3]; simp only [Complex.real_smul]; push_cast
      have hne : (nu : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnu_p.ne'
      field_simp [hne]; ring
    exact hfrom_inside h03.symm h13.symm h01 h23 h02.symm h12.symm h34.symm h04.symm h14.symm h24
      (div_pos one_pos hnu_p) (div_pos (by linarith) hnu_p) (div_pos (by linarith) hnu_p)
      (by field_simp [hnu_p.ne']; linarith) hv2
  · have hv1 : D.vertex v1 =
        (1 / mu) • D.vertex v3 + (-la / mu) • D.vertex v0 + (-nu / mu) • D.vertex v2 := by
      rw [hv3]; simp only [Complex.real_smul]; push_cast
      have hne : (mu : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmu_p.ne'
      field_simp [hne]; ring
    exact hfrom_inside h03.symm h23.symm h02 h13 h01.symm h12 h34.symm h04.symm h24.symm h14
      (div_pos one_pos hmu_p) (div_pos (by linarith) hmu_p) (div_pos (by linarith) hmu_p)
      (by field_simp [hmu_p.ne']; linarith) hv1
  · exact h21 h12 h01.symm h02.symm h03.symm hmu_p hnu_p hla_n (by linarith) (by rw [hv3]; abel)
  · have hv0 : D.vertex v0 =
        (1 / la) • D.vertex v3 + (-mu / la) • D.vertex v1 + (-nu / la) • D.vertex v2 := by
      rw [hv3]; simp only [Complex.real_smul]; push_cast
      have hne : (la : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hla_p.ne'
      field_simp [hne]; ring
    exact hfrom_inside h13.symm h23.symm h12 h03 h01 h02 h34.symm h14.symm h24.symm h04
      (div_pos one_pos hla_p) (div_pos (by linarith) hla_p) (div_pos (by linarith) hla_p)
      (by field_simp [hla_p.ne']; linarith) hv0
  · exact h21 h02 h01 h12.symm h13.symm hla_p hnu_p hmu_n (by linarith) (by rw [hv3]; abel)
  · exact h21 h01 h02 h12 h23.symm hla_p hmu_p hnu_n hs hv3
  · exact hfrom_inside h01 h02 h12 h03.symm h13.symm h23.symm h04.symm h14.symm h24.symm h34
      hla_p hmu_p hnu_p hs hv3

/-! ### Elementary Barycentric Non-Planarity of Straight-Line `K_{3,3}` -/

/-- Helper for `K_{3,3}` when three `A`-vertices are collinear: two `B`-vertices on the same side
of the line containing `a₁, a₂, a₃` with `a₂` on `(a₁, a₃)` force a proper crossing. -/
private theorem k33_crossing_of_collinear_A {A B : Type*}
    (D : StraightLineDrawing (completeBipartiteGraph A B))
    {a₁ a₂ a₃ : A} {b₁ b₂ : B} (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃) (hb12 : b₁ ≠ b₂)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1)
    (ha₂ : D.vertex (Sum.inl a₂) = segPt (D.vertex (Sum.inl a₁)) (D.vertex (Sum.inl a₃)) t₀)
    (hpos1 : 0 < cross2 (D.vertex (Sum.inl a₃) - D.vertex (Sum.inl a₁))
        (D.vertex (Sum.inr b₁) - D.vertex (Sum.inl a₁)))
    (hpos2 : 0 < cross2 (D.vertex (Sum.inl a₃) - D.vertex (Sum.inl a₁))
        (D.vertex (Sum.inr b₂) - D.vertex (Sum.inl a₁))) :
    ∃ (u₁ u₂ : A) (v₁ v₂ : B), u₁ ≠ u₂ ∧ v₁ ≠ v₂ ∧
      SegProperCrosses (D.vertex (Sum.inl u₁)) (D.vertex (Sum.inr v₁))
        (D.vertex (Sum.inl u₂)) (D.vertex (Sum.inr v₂)) := by
  let φ := PlanarSim.normalizeZeroOne (fun h => h13 (Sum.inl.inj (D.vertex_injective h)))
  let D' := D.mapSim φ
  have ha1' : D'.vertex (Sum.inl a₁) = 0 := by
    rw [D.mapSim_vertex]; exact PlanarSim.normalizeZeroOne_left _
  have ha3' : D'.vertex (Sum.inl a₃) = 1 := by
    rw [D.mapSim_vertex]; exact PlanarSim.normalizeZeroOne_right _
  have ha2' : D'.vertex (Sum.inl a₂) = (t₀ : ℂ) := by
    rw [D.mapSim_vertex, ha₂, φ.apply_segPt, PlanarSim.normalizeZeroOne_left,
      PlanarSim.normalizeZeroOne_right, segPt_eq]; simp [Complex.real_smul]
  have hy_pos : ∀ {b : B},
      0 < cross2 (D.vertex (Sum.inl a₃) - D.vertex (Sum.inl a₁))
        (D.vertex (Sum.inr b) - D.vertex (Sum.inl a₁)) → 0 < (D'.vertex (Sum.inr b)).im := by
    intro b hb
    have hcr : 0 < cross2 (D'.vertex (Sum.inl a₃) - D'.vertex (Sum.inl a₁))
        (D'.vertex (Sum.inr b) - D'.vertex (Sum.inl a₁)) := by
      simp only [D', StraightLineDrawing.mapSim_vertex]
      rw [φ.apply_sub, φ.apply_sub, PlanarSim.cross2_mul]
      exact mul_pos (dot2_self_pos φ.scale_ne_zero) hb
    rw [ha1', ha3', sub_zero, sub_zero, cross2_eq] at hcr
    simpa using hcr
  have hy1 : 0 < (D'.vertex (Sum.inr b₁)).im := hy_pos hpos1
  have hy2 : 0 < (D'.vertex (Sum.inr b₂)).im := hy_pos hpos2
  have hlift : ∀ {u₁ u₂ : A} {v₁ v₂ : B}, u₁ ≠ u₂ → v₁ ≠ v₂ →
      SegProperCrosses (D'.vertex (Sum.inl u₁)) (D'.vertex (Sum.inr v₁))
        (D'.vertex (Sum.inl u₂)) (D'.vertex (Sum.inr v₂)) →
      ∃ (u₁ u₂ : A) (v₁ v₂ : B), u₁ ≠ u₂ ∧ v₁ ≠ v₂ ∧
        SegProperCrosses (D.vertex (Sum.inl u₁)) (D.vertex (Sum.inr v₁))
          (D.vertex (Sum.inl u₂)) (D.vertex (Sum.inr v₂)) := fun hu hv hc =>
    ⟨_, _, _, _, hu, hv,
      φ.segProperCrosses_iff.mp (by simpa only [D', StraightLineDrawing.mapSim_vertex] using hc)⟩
  have hnested : ∀ {b' b'' : B}, b' ≠ b'' →
      0 < (D'.vertex (Sum.inr b')).im → 0 < (D'.vertex (Sum.inr b'')).im →
      cross2 (D'.vertex (Sum.inr b'') - 0) (D'.vertex (Sum.inr b') - 0) < 0 →
      0 < cross2 (D'.vertex (Sum.inr b'') - 1) (D'.vertex (Sum.inr b') - 1) →
      ∃ (u₁ u₂ : A) (v₁ v₂ : B), u₁ ≠ u₂ ∧ v₁ ≠ v₂ ∧
        SegProperCrosses (D.vertex (Sum.inl u₁)) (D.vertex (Sum.inr v₁))
          (D.vertex (Sum.inl u₂)) (D.vertex (Sum.inr v₂)) := by
    intro b' b'' hne hy' hy'' hL hR
    rw [sub_zero, sub_zero, cross2_eq] at hL
    rw [cross2_eq] at hR
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero] at hR
    set x' := (D'.vertex (Sum.inr b')).re
    set y' := (D'.vertex (Sum.inr b')).im
    set x'' := (D'.vertex (Sum.inr b'')).re
    set y'' := (D'.vertex (Sum.inr b'')).im
    have hL' : x'' * y' - y'' * x' < 0 := hL
    have hR' : 0 < (x'' - 1) * y' - y'' * (x' - 1) := hR
    set cr := (x'' - t₀) * y' - y'' * (x' - t₀)
    rcases lt_trichotomy cr 0 with hneg | hzero | hpos
    · apply hlift h12 hne
      have hdet : cross2 (D'.vertex (Sum.inr b') - D'.vertex (Sum.inl a₁))
          (D'.vertex (Sum.inr b'') - D'.vertex (Sum.inl a₂)) ≠ 0 := by
        rw [ha1', ha2', sub_zero, cross2_eq]
        simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
        change x' * y'' - y' * (x'' - t₀) ≠ 0
        nlinarith [ht₀.1]
      rw [segProperCrosses_iff_sign_of_cross2_ne_zero hdet]
      constructor
      · rw [ha1', ha2', sub_zero, cross2_eq, cross2_eq]
        simp only [Complex.ofReal_re, Complex.ofReal_im, sub_zero]
        change (x' * 0 - y' * t₀) * (x' * y'' - y' * x'') < 0
        have hp1 : 0 < y' * t₀ := mul_pos hy' ht₀.1
        nlinarith
      · rw [ha1', ha2', cross2_eq, cross2_eq]
        simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.neg_re, Complex.neg_im, sub_zero, zero_sub, neg_zero]
        change ((x'' - t₀) * 0 - y'' * (-t₀)) * ((x'' - t₀) * y' - y'' * (x' - t₀)) < 0
        have hp1 : 0 < y'' * t₀ := mul_pos hy'' ht₀.1
        have hcrn : (x'' - t₀) * y' - y'' * (x' - t₀) < 0 := hneg
        nlinarith
    · exfalso
      have hy_lt : y' < y'' := by
        have hcr0 : (x'' - t₀) * y' - y'' * (x' - t₀) = 0 := hzero
        nlinarith [ht₀.1]
      apply D'.vertex_notMem_openSeg
        (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph A B).Adj (Sum.inl a₂) (Sum.inr b''))
        (Sum.inr b')
      refine (onOpenSeg_iff _ _ _).mpr
        ⟨y' / y'', ⟨div_pos hy' hy'', (div_lt_one hy'').mpr hy_lt⟩, ?_⟩
      rw [segPt_eq, ha2']; apply Complex.ext
      · simp only [Complex.add_re, Complex.ofReal_re, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_im, Complex.sub_re, zero_mul, sub_zero]
        change t₀ + y' / y'' * (x'' - t₀) = x'
        have hcr0 : (x'' - t₀) * y' - y'' * (x' - t₀) = 0 := hzero
        field_simp [hy''.ne']; linarith
      · simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.real_smul, Complex.mul_im,
          Complex.ofReal_re, Complex.sub_im, sub_zero, zero_mul, add_zero]
        change y' / y'' * y'' = y'
        field_simp [hy''.ne']
    · apply hlift h23.symm hne
      have hdet : cross2 (D'.vertex (Sum.inr b') - D'.vertex (Sum.inl a₃))
          (D'.vertex (Sum.inr b'') - D'.vertex (Sum.inl a₂)) ≠ 0 := by
        rw [ha3', ha2', cross2_eq]
        simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
          Complex.ofReal_re, Complex.ofReal_im, sub_zero]
        change (x' - 1) * y'' - y' * (x'' - t₀) ≠ 0
        have : (x' - 1) * y'' - y' * (x'' - t₀) =
            -((x'' - 1) * y' - y'' * (x' - 1)) - (1 - t₀) * y' := by ring
        nlinarith [ht₀.2]
      rw [segProperCrosses_iff_sign_of_cross2_ne_zero hdet]
      constructor
      · rw [ha3', ha2', cross2_eq, cross2_eq]
        simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
          Complex.ofReal_re, Complex.ofReal_im, sub_zero]
        change ((x' - 1) * 0 - y' * (t₀ - 1)) * ((x' - 1) * y'' - y' * (x'' - 1)) < 0
        have hp1 : 0 < y' * (1 - t₀) := mul_pos hy' (by linarith [ht₀.2])
        nlinarith
      · rw [ha3', ha2', cross2_eq, cross2_eq]
        simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
          Complex.ofReal_re, Complex.ofReal_im, sub_zero]
        change ((x'' - t₀) * 0 - y'' * (1 - t₀)) * ((x'' - t₀) * y' - y'' * (x' - t₀)) < 0
        have hp1 : 0 < y'' * (1 - t₀) := mul_pos hy'' (by linarith [ht₀.2])
        have hcrp : 0 < (x'' - t₀) * y' - y'' * (x' - t₀) := hpos
        nlinarith
  have hcol0 : cross2 (D'.vertex (Sum.inr b₁) - 0) (D'.vertex (Sum.inr b₂) - 0) ≠ 0 := by
    intro h0
    have hne0 : D'.vertex (Sum.inr b₁) - 0 ≠ 0 := by
      intro h; rw [sub_zero] at h; have := congrArg Complex.im h; simp at this; linarith
    obtain ⟨t, ht⟩ := exists_smul_eq_of_cross2_eq_zero hne0 h0
    have htpos : 0 < t := by
      have him := congrArg Complex.im ht
      simp only [sub_zero, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero] at him
      nlinarith
    rcases lt_trichotomy t 1 with hlt | rfl | hgt
    · apply D'.vertex_notMem_openSeg
        (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph A B).Adj (Sum.inl a₁) (Sum.inr b₁))
        (Sum.inr b₂)
      refine (onOpenSeg_iff _ _ _).mpr ⟨t, ⟨htpos, hlt⟩, ?_⟩
      rw [ha1', segPt_eq]; simpa [sub_zero] using ht.symm
    · exact hb12 (Sum.inr.inj (D'.vertex_injective (by simpa [sub_zero] using ht.symm)))
    · apply D'.vertex_notMem_openSeg
        (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph A B).Adj (Sum.inl a₁) (Sum.inr b₂))
        (Sum.inr b₁)
      refine (onOpenSeg_iff _ _ _).mpr ⟨t⁻¹, ⟨inv_pos.mpr htpos, inv_lt_one_of_one_lt₀ hgt⟩, ?_⟩
      rw [ha1', segPt_eq]; simp only [zero_add, sub_zero]
      rw [sub_zero, sub_zero] at ht; rw [ht, smul_smul, inv_mul_cancel₀ htpos.ne', one_smul]
  have hcol1 : cross2 (D'.vertex (Sum.inr b₁) - 1) (D'.vertex (Sum.inr b₂) - 1) ≠ 0 := by
    intro h0
    have hne1 : D'.vertex (Sum.inr b₁) - 1 ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this; linarith
    obtain ⟨t, ht⟩ := exists_smul_eq_of_cross2_eq_zero hne1 h0
    have htpos : 0 < t := by
      have him := congrArg Complex.im ht
      simp only [Complex.sub_im, Complex.one_im, sub_zero, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at him
      nlinarith
    rcases lt_trichotomy t 1 with hlt | rfl | hgt
    · apply D'.vertex_notMem_openSeg
        (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph A B).Adj (Sum.inl a₃) (Sum.inr b₁))
        (Sum.inr b₂)
      refine (onOpenSeg_iff _ _ _).mpr ⟨t, ⟨htpos, hlt⟩, ?_⟩
      rw [ha3', segPt_eq, ← ht]; ring
    · exact hb12 (Sum.inr.inj (D'.vertex_injective
        (by rw [one_smul] at ht; exact (sub_left_inj.mp ht).symm)))
    · apply D'.vertex_notMem_openSeg
        (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph A B).Adj (Sum.inl a₃) (Sum.inr b₂))
        (Sum.inr b₁)
      refine (onOpenSeg_iff _ _ _).mpr ⟨t⁻¹, ⟨inv_pos.mpr htpos, inv_lt_one_of_one_lt₀ hgt⟩, ?_⟩
      rw [ha3', segPt_eq, ht, smul_smul, inv_mul_cancel₀ htpos.ne', one_smul]; ring
  set x₁ := (D'.vertex (Sum.inr b₁)).re; set y₁ := (D'.vertex (Sum.inr b₁)).im
  set x₂ := (D'.vertex (Sum.inr b₂)).re; set y₂ := (D'.vertex (Sum.inr b₂)).im
  rcases lt_or_gt_of_ne hcol0 with h0n | h0p <;> rcases lt_or_gt_of_ne hcol1 with h1n | h1p
  · apply hlift h13 hb12.symm
    rw [sub_zero, sub_zero, cross2_eq] at h0n
    rw [cross2_eq] at h1n
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero] at h1n
    have h0n' : x₁ * y₂ - y₁ * x₂ < 0 := h0n
    have h1n' : (x₁ - 1) * y₂ - y₁ * (x₂ - 1) < 0 := h1n
    have hdet : cross2 (D'.vertex (Sum.inr b₂) - D'.vertex (Sum.inl a₁))
        (D'.vertex (Sum.inr b₁) - D'.vertex (Sum.inl a₃)) ≠ 0 := by
      rw [ha1', ha3', sub_zero, cross2_eq]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
      change x₂ * y₁ - y₂ * (x₁ - 1) ≠ 0
      nlinarith
    rw [segProperCrosses_iff_sign_of_cross2_ne_zero hdet]
    constructor
    · rw [ha1', ha3', sub_zero, cross2_eq, cross2_eq]
      simp only [sub_zero, Complex.one_re, Complex.one_im]
      change (x₂ * 0 - y₂ * 1) * (x₂ * y₁ - y₂ * x₁) < 0
      nlinarith
    · rw [ha1', ha3', cross2_eq, cross2_eq]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        Complex.neg_re, Complex.neg_im, sub_zero, zero_sub, neg_zero]
      change ((x₁ - 1) * 0 - y₁ * (-1)) * ((x₁ - 1) * y₂ - y₁ * (x₂ - 1)) < 0
      nlinarith
  · exact hnested hb12.symm hy2 hy1 h0n h1p
  · exact hnested hb12 hy1 hy2 (by rw [cross2_antisymm]; linarith)
      (by rw [cross2_antisymm]; linarith)
  · apply hlift h13 hb12
    rw [sub_zero, sub_zero, cross2_eq] at h0p
    rw [cross2_eq] at h1p
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero] at h1p
    have h0p' : 0 < x₁ * y₂ - y₁ * x₂ := h0p
    have h1p' : 0 < (x₁ - 1) * y₂ - y₁ * (x₂ - 1) := h1p
    have hdet : cross2 (D'.vertex (Sum.inr b₁) - D'.vertex (Sum.inl a₁))
        (D'.vertex (Sum.inr b₂) - D'.vertex (Sum.inl a₃)) ≠ 0 := by
      rw [ha1', ha3', sub_zero, cross2_eq]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
      change x₁ * y₂ - y₁ * (x₂ - 1) ≠ 0
      nlinarith
    rw [segProperCrosses_iff_sign_of_cross2_ne_zero hdet]
    constructor
    · rw [ha1', ha3', sub_zero, cross2_eq, cross2_eq]
      simp only [sub_zero, Complex.one_re, Complex.one_im]
      change (x₁ * 0 - y₁ * 1) * (x₁ * y₂ - y₁ * x₂) < 0
      nlinarith
    · rw [ha1', ha3', cross2_eq, cross2_eq]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        Complex.neg_re, Complex.neg_im, sub_zero, zero_sub, neg_zero]
      change ((x₂ - 1) * 0 - y₂ * (-1)) * ((x₂ - 1) * y₁ - y₂ * (x₁ - 1)) < 0
      nlinarith

/-- Helper 1 for `K_{3,3}`: two `B`-vertices in the closed triangle `△ a₁ a₂ a₃` force a crossing.
-/
private theorem k33_tri_tri {A B : Type*}
    (D : StraightLineDrawing (completeBipartiteGraph A B))
    {a₁ a₂ a₃ : A} {x y : B} {α₁ β₁ γ₁ α₂ β₂ γ₂ : ℝ}
    (ha12 : a₁ ≠ a₂) (ha13 : a₁ ≠ a₃) (ha23 : a₂ ≠ a₃) (hxy : x ≠ y)
    (ha1 : 0 ≤ α₁) (hb1 : 0 ≤ β₁) (hg1 : 0 ≤ γ₁) (hs1 : α₁ + β₁ + γ₁ = 1)
    (ha2 : 0 ≤ α₂) (hb2 : 0 ≤ β₂) (hg2 : 0 ≤ γ₂) (hs2 : α₂ + β₂ + γ₂ = 1)
    (hx : D.vertex (Sum.inr x) =
      α₁ • D.vertex (Sum.inl a₁) + β₁ • D.vertex (Sum.inl a₂) + γ₁ • D.vertex (Sum.inl a₃))
    (hy : D.vertex (Sum.inr y) =
      α₂ • D.vertex (Sum.inl a₁) + β₂ • D.vertex (Sum.inl a₂) + γ₂ • D.vertex (Sum.inl a₃)) :
    ∃ (u₁ u₂ : A) (v₁ v₂ : B), u₁ ≠ u₂ ∧ v₁ ≠ v₂ ∧
      SegProperCrosses (D.vertex (Sum.inl u₁)) (D.vertex (Sum.inr v₁))
        (D.vertex (Sum.inl u₂)) (D.vertex (Sum.inr v₂)) := by
  have hno_eq : ∀ (p q r : A) (l₁ m₁ n₁ l₂ m₂ n₂ : ℝ),
      0 ≤ l₁ → 0 ≤ m₁ → 0 ≤ n₁ → l₁ + m₁ + n₁ = 1 →
      0 ≤ l₂ → 0 ≤ m₂ → 0 ≤ n₂ → l₂ + m₂ + n₂ = 1 →
      D.vertex (Sum.inr x) =
        l₁ • D.vertex (Sum.inl p) + m₁ • D.vertex (Sum.inl q) + n₁ • D.vertex (Sum.inl r) →
      D.vertex (Sum.inr y) =
        l₂ • D.vertex (Sum.inl p) + m₂ • D.vertex (Sum.inl q) + n₂ • D.vertex (Sum.inl r) →
      l₁ * m₂ = m₁ * l₂ → False := by
    intro p q r l₁ m₁ n₁ l₂ m₂ n₂ hl1 hm1 hn1 h1 hl2 hm2 hn2 h2 hx' hy' heq
    have hpos1 : 0 < l₁ + m₁ := by
      by_contra hle; push Not at hle
      have h0l : l₁ = 0 := by linarith
      have h0m : m₁ = 0 := by linarith
      have hn1' : n₁ = 1 := by linarith
      rw [h0l, h0m, hn1', zero_smul, zero_smul, one_smul, zero_add, zero_add] at hx'
      cases D.vertex_injective hx'
    have hpos2 : 0 < l₂ + m₂ := by
      by_contra hle; push Not at hle
      have h0l : l₂ = 0 := by linarith
      have h0m : m₂ = 0 := by linarith
      have hn2' : n₂ = 1 := by linarith
      rw [h0l, h0m, hn2', zero_smul, zero_smul, one_smul, zero_add, zero_add] at hy'
      cases D.vertex_injective hy'
    rcases lt_trichotomy (l₁ + m₁) (l₂ + m₂) with hlt | heqs | hgt
    · apply D.vertex_notMem_openSeg
        (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph A B).Adj (Sum.inl r) (Sum.inr y)) (Sum.inr x)
      refine (onOpenSeg_iff _ _ _).mpr ⟨(l₁ + m₁) / (l₂ + m₂),
        ⟨div_pos hpos1 hpos2, (div_lt_one hpos2).mpr hlt⟩, ?_⟩
      rw [segPt_eq, hx', hy']; simp only [Complex.real_smul]; push_cast
      have hne : (l₂ : ℂ) + (m₂ : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_add]; exact Complex.ofReal_ne_zero.mpr hpos2.ne'
      have hc1 : (l₁ : ℂ) + (m₁ : ℂ) + (n₁ : ℂ) = 1 := by exact_mod_cast h1
      have hc2 : (l₂ : ℂ) + (m₂ : ℂ) + (n₂ : ℂ) = 1 := by exact_mod_cast h2
      have hn1s : (n₁ : ℂ) = 1 - (l₁ : ℂ) - (m₁ : ℂ) := by linear_combination hc1
      have hn2s : (n₂ : ℂ) = 1 - (l₂ : ℂ) - (m₂ : ℂ) := by linear_combination hc2
      have hce : (l₁ : ℂ) * (m₂ : ℂ) = (m₁ : ℂ) * (l₂ : ℂ) := by exact_mod_cast heq
      field_simp [hne]; rw [hn1s, hn2s]
      linear_combination (D.vertex (Sum.inl q) - D.vertex (Sum.inl p)) * hce
    · have hl_eq : l₁ = l₂ := by nlinarith
      have hm_eq : m₁ = m₂ := by linarith
      have hn_eq : n₁ = n₂ := by linarith
      exact hxy (Sum.inr.inj (D.vertex_injective (by rw [hx', hy', hl_eq, hm_eq, hn_eq])))
    · apply D.vertex_notMem_openSeg
        (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph A B).Adj (Sum.inl r) (Sum.inr x)) (Sum.inr y)
      refine (onOpenSeg_iff _ _ _).mpr ⟨(l₂ + m₂) / (l₁ + m₁),
        ⟨div_pos hpos2 hpos1, (div_lt_one hpos1).mpr hgt⟩, ?_⟩
      rw [segPt_eq, hx', hy']; simp only [Complex.real_smul]; push_cast
      have hne : (l₁ : ℂ) + (m₁ : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_add]; exact Complex.ofReal_ne_zero.mpr hpos1.ne'
      have hc1 : (l₁ : ℂ) + (m₁ : ℂ) + (n₁ : ℂ) = 1 := by exact_mod_cast h1
      have hc2 : (l₂ : ℂ) + (m₂ : ℂ) + (n₂ : ℂ) = 1 := by exact_mod_cast h2
      have hn1s : (n₁ : ℂ) = 1 - (l₁ : ℂ) - (m₁ : ℂ) := by linear_combination hc1
      have hn2s : (n₂ : ℂ) = 1 - (l₂ : ℂ) - (m₂ : ℂ) := by linear_combination hc2
      have hce : (l₁ : ℂ) * (m₂ : ℂ) = (m₁ : ℂ) * (l₂ : ℂ) := by exact_mod_cast heq
      field_simp [hne]; rw [hn1s, hn2s]
      linear_combination (D.vertex (Sum.inl p) - D.vertex (Sum.inl q)) * hce
  have hne1 : α₂ * β₁ ≠ β₂ * α₁ :=
    fun h => hno_eq a₁ a₂ a₃ α₁ β₁ γ₁ α₂ β₂ γ₂ ha1 hb1 hg1 hs1 ha2 hb2 hg2 hs2 hx hy (by linarith)
  have hne2 : β₂ * γ₁ ≠ γ₂ * β₁ := fun h =>
    hno_eq a₂ a₃ a₁ β₁ γ₁ α₁ β₂ γ₂ α₂ hb1 hg1 ha1 (by linarith) hb2 hg2 ha2 (by linarith)
      (by rw [hx]; abel) (by rw [hy]; abel) (by linarith)
  have hne3 : γ₂ * α₁ ≠ α₂ * γ₁ := fun h =>
    hno_eq a₃ a₁ a₂ γ₁ α₁ β₁ γ₂ α₂ β₂ hg1 ha1 hb1 (by linarith) hg2 ha2 hb2 (by linarith)
      (by rw [hx]; abel) (by rw [hy]; abel) (by linarith)
  have hstep : ∀ (p q r : A) {l₁ m₁ n₁ l₂ m₂ n₂ : ℝ}, p ≠ r →
      0 ≤ l₁ → 0 ≤ m₁ → 0 ≤ n₁ → l₁ + m₁ + n₁ = 1 →
      0 ≤ l₂ → 0 ≤ m₂ → 0 ≤ n₂ → l₂ + m₂ + n₂ = 1 →
      D.vertex (Sum.inr x) =
        l₁ • D.vertex (Sum.inl p) + m₁ • D.vertex (Sum.inl q) + n₁ • D.vertex (Sum.inl r) →
      D.vertex (Sum.inr y) =
        l₂ • D.vertex (Sum.inl p) + m₂ • D.vertex (Sum.inl q) + n₂ • D.vertex (Sum.inl r) →
      n₂ * m₁ < m₂ * n₁ → m₂ * l₁ < l₂ * m₁ →
      ∃ (u₁ u₂ : A) (v₁ v₂ : B), u₁ ≠ u₂ ∧ v₁ ≠ v₂ ∧
        SegProperCrosses (D.vertex (Sum.inl u₁)) (D.vertex (Sum.inr v₁))
          (D.vertex (Sum.inl u₂)) (D.vertex (Sum.inr v₂)) := by
    intro p q r l₁ m₁ n₁ l₂ m₂ n₂ hpr hl1 hm1 hn1 h1 hl2 hm2 hn2 h2 hx' hy' hlt1 hlt2
    have hm1p : 0 < m₁ := by nlinarith
    have hm2p : 0 < m₂ := by nlinarith
    have hc :=
      segProperCrosses_of_bary_ratios hl1 hm1p hn1 h1 hl2 hm2p hn2 h2 hx' hy' hlt1 hlt2
    refine ⟨r, p, y, x, hpr.symm, hxy.symm, ?_⟩
    obtain ⟨s, hs, t, ht, heq⟩ := (segProperCrosses_iff _ _ _ _).mp hc
    exact (segProperCrosses_iff _ _ _ _).mpr
      ⟨s, hs, 1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩,
       by rw [segPt_one_sub]; exact heq⟩
  rcases lt_or_gt_of_ne hne1 with h1 | h1 <;>
    rcases lt_or_gt_of_ne hne2 with h2 | h2 <;>
    rcases lt_or_gt_of_ne hne3 with h3 | h3
  · exfalso
    have hβ1 : 0 < β₁ := pos_of_mul_pos_right (lt_of_le_of_lt (mul_nonneg hb2 hg1) h2) hg2
    have hβ2 : 0 < β₂ := pos_of_mul_pos_left (lt_of_le_of_lt (mul_nonneg ha2 hb1) h1) ha1
    have hmul : (α₂ * β₁) * (β₂ * γ₁) < (β₂ * α₁) * (γ₂ * β₁) :=
      mul_lt_mul'' h1 h2 (mul_nonneg ha2 hb1) (mul_nonneg hb2 hg1)
    nlinarith [mul_pos hβ1 hβ2]
  · exact hstep a₃ a₂ a₁ ha13.symm hg1 hb1 ha1 (by linarith) hg2 hb2 ha2 (by linarith)
      (by rw [hx]; abel) (by rw [hy]; abel) h1 h2
  · exact hstep a₂ a₁ a₃ ha23 hb1 ha1 hg1 (by linarith) hb2 ha2 hg2 (by linarith)
      (by rw [hx]; abel) (by rw [hy]; abel) h3 h1
  · exact hstep a₂ a₃ a₁ ha12.symm hb1 hg1 ha1 (by linarith) hb2 hg2 ha2 (by linarith)
      (by rw [hx]; abel) (by rw [hy]; abel) h3 h2
  · exact hstep a₁ a₃ a₂ ha12 ha1 hg1 hb1 (by linarith) ha2 hg2 hb2 (by linarith)
      (by rw [hx]; abel) (by rw [hy]; abel) h2 h3
  · exact hstep a₃ a₁ a₂ ha23.symm hg1 ha1 hb1 (by linarith) hg2 ha2 hb2 (by linarith)
      (by rw [hx]; abel) (by rw [hy]; abel) h1 h3
  · exact hstep a₁ a₂ a₃ ha13 ha1 hb1 hg1 hs1 ha2 hb2 hg2 hs2 hx hy h2 h1
  · exfalso
    have hβ1 : 0 < β₁ := pos_of_mul_pos_right (lt_of_le_of_lt (mul_nonneg hb2 ha1) h1) ha2
    have hβ2 : 0 < β₂ := pos_of_mul_pos_left (lt_of_le_of_lt (mul_nonneg hg2 hb1) h2) hg1
    have hmul : (β₂ * α₁) * (γ₂ * β₁) < (α₂ * β₁) * (β₂ * γ₁) :=
      mul_lt_mul'' h1 h2 (mul_nonneg hb2 ha1) (mul_nonneg hg2 hb1)
    nlinarith [mul_pos hβ1 hβ2]

/-- Helper 2 for `K_{3,3}`: `x ∈ △` (`0 ≤ l₁, m₁, n₁`) and `y ∈ A_p` (`l₂ < 0, 0 < m₂, n₂`)
always force a crossing. -/
private theorem k33_tri_A {A B : Type*}
    (D : StraightLineDrawing (completeBipartiteGraph A B))
    {p q r : A} {x y : B} {l₁ m₁ n₁ l₂ m₂ n₂ : ℝ}
    (hpq : p ≠ q) (hpr : p ≠ r) (hxy : x ≠ y)
    (hl1 : 0 ≤ l₁) (hm1 : 0 ≤ m₁) (hn1 : 0 ≤ n₁) (hs1 : l₁ + m₁ + n₁ = 1)
    (hl2 : l₂ < 0) (hm2 : 0 < m₂) (hn2 : 0 < n₂) (hs2 : l₂ + m₂ + n₂ = 1)
    (hx : D.vertex (Sum.inr x) =
      l₁ • D.vertex (Sum.inl p) + m₁ • D.vertex (Sum.inl q) + n₁ • D.vertex (Sum.inl r))
    (hy : D.vertex (Sum.inr y) =
      l₂ • D.vertex (Sum.inl p) + m₂ • D.vertex (Sum.inl q) + n₂ • D.vertex (Sum.inl r)) :
    ∃ (u₁ u₂ : A) (v₁ v₂ : B), u₁ ≠ u₂ ∧ v₁ ≠ v₂ ∧
      SegProperCrosses (D.vertex (Sum.inl u₁)) (D.vertex (Sum.inr v₁))
        (D.vertex (Sum.inl u₂)) (D.vertex (Sum.inr v₂)) := by
  have hside : ∀ {q' r' : A} {m₁' n₁' m₂' n₂' : ℝ}, p ≠ r' →
      0 ≤ m₁' → 0 ≤ n₁' → l₁ + m₁' + n₁' = 1 → 0 < m₂' → 0 < n₂' → l₂ + m₂' + n₂' = 1 →
      D.vertex (Sum.inr x) =
        l₁ • D.vertex (Sum.inl p) + m₁' • D.vertex (Sum.inl q') + n₁' • D.vertex (Sum.inl r') →
      D.vertex (Sum.inr y) =
        l₂ • D.vertex (Sum.inl p) + m₂' • D.vertex (Sum.inl q') + n₂' • D.vertex (Sum.inl r') →
      n₁' * m₂' < m₁' * n₂' →
      ∃ (u₁ u₂ : A) (v₁ v₂ : B), u₁ ≠ u₂ ∧ v₁ ≠ v₂ ∧
        SegProperCrosses (D.vertex (Sum.inl u₁)) (D.vertex (Sum.inr v₁))
          (D.vertex (Sum.inl u₂)) (D.vertex (Sum.inr v₂)) := by
    intro q' r' m₁' n₁' m₂' n₂' hpr' hm1' hn1' hs1' hm2' hn2' hs2' hx' hy' hgt
    have hm1p : 0 < m₁' := by nlinarith
    set den := m₂' * l₁ + m₁' * (1 - l₂)
    have hden_pos : 0 < den := by dsimp [den]; nlinarith
    have hden_gt_m1 : m₁' < den := by dsimp [den]; nlinarith
    have hden_gt_m2 : m₂' < den := by
      have : den - m₂' = m₁' * n₂' - n₁' * m₂' := by dsimp [den]; nlinarith
      linarith
    refine ⟨r', p, x, y, hpr'.symm, hxy, (segProperCrosses_iff _ _ _ _).mpr
      ⟨m₂' / den, ⟨div_pos hm2' hden_pos, (div_lt_one hden_pos).mpr hden_gt_m2⟩,
       m₁' / den, ⟨div_pos hm1p hden_pos, (div_lt_one hden_pos).mpr hden_gt_m1⟩, ?_⟩⟩
    rw [segPt_eq, segPt_eq, hx', hy']; simp only [Complex.real_smul]; push_cast
    have hdc : (den : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_pos.ne'
    have hdeq : (den : ℂ) = (m₂' : ℂ) * (l₁ : ℂ) + (m₁' : ℂ) * (1 - (l₂ : ℂ)) := by
      dsimp [den]; push_cast; ring
    have hc1 : (l₁ : ℂ) + (m₁' : ℂ) + (n₁' : ℂ) = 1 := by exact_mod_cast hs1'
    have hc2 : (l₂ : ℂ) + (m₂' : ℂ) + (n₂' : ℂ) = 1 := by exact_mod_cast hs2'
    have hn1s : (n₁' : ℂ) = 1 - (l₁ : ℂ) - (m₁' : ℂ) := by linear_combination hc1
    have hn2s : (n₂' : ℂ) = 1 - (l₂ : ℂ) - (m₂' : ℂ) := by linear_combination hc2
    field_simp [hdc]; rw [hdeq, hn1s, hn2s]; ring
  rcases lt_trichotomy (n₁ * m₂) (m₁ * n₂) with hlt | heq | hgt
  · exact hside hpr hm1 hn1 hs1 hm2 hn2 hs2 hx hy hlt
  · exfalso
    have hpos : 0 < m₁ + n₁ := by
      by_contra hle; push Not at hle
      have hm0 : m₁ = 0 := by linarith
      have hn0 : n₁ = 0 := by linarith
      have hl0 : l₁ = 1 := by linarith
      rw [hm0, hn0, hl0, zero_smul, zero_smul, one_smul, add_zero, add_zero] at hx
      cases D.vertex_injective hx
    have hm1p : 0 < m₁ := by nlinarith
    apply D.vertex_notMem_openSeg
      (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph A B).Adj (Sum.inl p) (Sum.inr y)) (Sum.inr x)
    refine (onOpenSeg_iff _ _ _).mpr
      ⟨m₁ / m₂, ⟨div_pos hm1p hm2, (div_lt_one hm2).mpr (by nlinarith)⟩, ?_⟩
    rw [segPt_eq, hx, hy]; simp only [Complex.real_smul]; push_cast
    have hne : (m₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm2.ne'
    have hc1 : (l₁ : ℂ) + (m₁ : ℂ) + (n₁ : ℂ) = 1 := by exact_mod_cast hs1
    have hc2 : (l₂ : ℂ) + (m₂ : ℂ) + (n₂ : ℂ) = 1 := by exact_mod_cast hs2
    have hl1s : (l₁ : ℂ) = 1 - (m₁ : ℂ) - (n₁ : ℂ) := by linear_combination hc1
    have hl2s : (l₂ : ℂ) = 1 - (m₂ : ℂ) - (n₂ : ℂ) := by linear_combination hc2
    have hce : (n₁ : ℂ) * (m₂ : ℂ) = (m₁ : ℂ) * (n₂ : ℂ) := by exact_mod_cast heq
    field_simp [hne]; rw [hl1s, hl2s]
    linear_combination (D.vertex (Sum.inl r) - D.vertex (Sum.inl p)) * hce.symm
  · exact hside hpq hn1 hm1 (by linarith) hn2 hm2 (by linarith)
      (by rw [hx]; abel) (by rw [hy]; abel) hgt

/-- Helper 3 for `K_{3,3}`: `x ∈ A_p` and `y ∈ A_q` (distinct 1-negative regions) always cross. -/
private theorem k33_A_diff {A B : Type*}
    (D : StraightLineDrawing (completeBipartiteGraph A B))
    {p q r : A} {x y : B} {l₁ m₁ n₁ l₂ m₂ n₂ : ℝ}
    (hpq : p ≠ q) (hxy : x ≠ y)
    (hl1 : l₁ < 0) (hm1 : 0 < m₁) (hn1 : 0 < n₁) (hs1 : l₁ + m₁ + n₁ = 1)
    (hl2 : 0 < l₂) (hm2 : m₂ < 0) (hn2 : 0 < n₂) (hs2 : l₂ + m₂ + n₂ = 1)
    (hx : D.vertex (Sum.inr x) =
      l₁ • D.vertex (Sum.inl p) + m₁ • D.vertex (Sum.inl q) + n₁ • D.vertex (Sum.inl r))
    (hy : D.vertex (Sum.inr y) =
      l₂ • D.vertex (Sum.inl p) + m₂ • D.vertex (Sum.inl q) + n₂ • D.vertex (Sum.inl r)) :
    ∃ (u₁ u₂ : A) (v₁ v₂ : B), u₁ ≠ u₂ ∧ v₁ ≠ v₂ ∧
      SegProperCrosses (D.vertex (Sum.inl u₁)) (D.vertex (Sum.inr v₁))
        (D.vertex (Sum.inl u₂)) (D.vertex (Sum.inr v₂)) := by
  set den := n₂ * (1 - l₁) + n₁ * l₂
  have hden_pos : 0 < den := by dsimp [den]; nlinarith
  have hden_gt2 : n₂ < den := by dsimp [den]; nlinarith
  have hden_gt1 : n₁ < den := by dsimp [den]; nlinarith
  refine ⟨p, q, x, y, hpq, hxy, (segProperCrosses_iff _ _ _ _).mpr
    ⟨n₂ / den, ⟨div_pos hn2 hden_pos, (div_lt_one hden_pos).mpr hden_gt2⟩,
     n₁ / den, ⟨div_pos hn1 hden_pos, (div_lt_one hden_pos).mpr hden_gt1⟩, ?_⟩⟩
  rw [segPt_eq, segPt_eq, hx, hy]; simp only [Complex.real_smul]; push_cast
  have hdc : (den : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_pos.ne'
  have hdeq : (den : ℂ) = (n₂ : ℂ) * (1 - (l₁ : ℂ)) + (n₁ : ℂ) * (l₂ : ℂ) := by
    dsimp [den]; push_cast; ring
  have hc1 : (l₁ : ℂ) + (m₁ : ℂ) + (n₁ : ℂ) = 1 := by exact_mod_cast hs1
  have hc2 : (l₂ : ℂ) + (m₂ : ℂ) + (n₂ : ℂ) = 1 := by exact_mod_cast hs2
  have hm1s : (m₁ : ℂ) = 1 - (l₁ : ℂ) - (n₁ : ℂ) := by linear_combination hc1
  have hm2s : (m₂ : ℂ) = 1 - (l₂ : ℂ) - (n₂ : ℂ) := by linear_combination hc2
  field_simp [hdc]; rw [hdeq, hm1s, hm2s]; ring

/-- Helper 4 for `K_{3,3}`: two `B`-vertices in the same 1-negative region `A_p` force a crossing.
-/
private theorem k33_A_same {A B : Type*}
    (D : StraightLineDrawing (completeBipartiteGraph A B))
    {p q r : A} {x y : B} {l₁ m₁ n₁ l₂ m₂ n₂ : ℝ}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hxy : x ≠ y)
    (hl1 : l₁ < 0) (hm1 : 0 < m₁) (hn1 : 0 < n₁) (hs1 : l₁ + m₁ + n₁ = 1)
    (hl2 : l₂ < 0) (hm2 : 0 < m₂) (hn2 : 0 < n₂) (hs2 : l₂ + m₂ + n₂ = 1)
    (hx : D.vertex (Sum.inr x) =
      l₁ • D.vertex (Sum.inl p) + m₁ • D.vertex (Sum.inl q) + n₁ • D.vertex (Sum.inl r))
    (hy : D.vertex (Sum.inr y) =
      l₂ • D.vertex (Sum.inl p) + m₂ • D.vertex (Sum.inl q) + n₂ • D.vertex (Sum.inl r)) :
    ∃ (u₁ u₂ : A) (v₁ v₂ : B), u₁ ≠ u₂ ∧ v₁ ≠ v₂ ∧
      SegProperCrosses (D.vertex (Sum.inl u₁)) (D.vertex (Sum.inr v₁))
        (D.vertex (Sum.inl u₂)) (D.vertex (Sum.inr v₂)) := by
  have hsub_cross : ∀ {u v : B} {a₁' b₁' c₁' a₂' b₂' c₂' : ℝ}, u ≠ v →
      a₁' < 0 → 0 < b₁' → 0 < c₁' → a₁' + b₁' + c₁' = 1 →
      a₂' < 0 → 0 < b₂' → 0 < c₂' → a₂' + b₂' + c₂' = 1 →
      D.vertex (Sum.inr u) =
        a₁' • D.vertex (Sum.inl p) + b₁' • D.vertex (Sum.inl q) + c₁' • D.vertex (Sum.inl r) →
      D.vertex (Sum.inr v) =
        a₂' • D.vertex (Sum.inl p) + b₂' • D.vertex (Sum.inl q) + c₂' • D.vertex (Sum.inl r) →
      b₁' * (-a₂') < b₂' * (-a₁') → c₁' * (-a₂') < c₂' * (-a₁') →
      ∃ (u₁ u₂ : A) (v₁ v₂ : B), u₁ ≠ u₂ ∧ v₁ ≠ v₂ ∧
        SegProperCrosses (D.vertex (Sum.inl u₁)) (D.vertex (Sum.inr v₁))
          (D.vertex (Sum.inl u₂)) (D.vertex (Sum.inr v₂)) := by
    -- Here `v` lies inside `△ q r u`, so `(r', v)` crosses `(p, u)`.
    intro u v a₁' b₁' c₁' a₂' b₂' c₂' huv ha1' hb1' hc1' hs1' ha2' hb2' hc2' hs2' hu hv hltb hltc
    have hcut : ∀ {q' r' : A} {b₁'' c₁'' b₂'' c₂'' : ℝ}, p ≠ r' →
        0 < b₁'' → 0 < c₁'' → a₁' + b₁'' + c₁'' = 1 →
        0 < b₂'' → 0 < c₂'' → a₂' + b₂'' + c₂'' = 1 →
        D.vertex (Sum.inr u) =
          a₁' • D.vertex (Sum.inl p) + b₁'' • D.vertex (Sum.inl q') + c₁'' • D.vertex (Sum.inl r') →
        D.vertex (Sum.inr v) =
          a₂' • D.vertex (Sum.inl p) + b₂'' • D.vertex (Sum.inl q') + c₂'' • D.vertex (Sum.inl r') →
        b₁'' * (-a₂') < b₂'' * (-a₁') → b₁'' * c₂'' < c₁'' * b₂'' →
        ∃ (u₁ u₂ : A) (v₁ v₂ : B), u₁ ≠ u₂ ∧ v₁ ≠ v₂ ∧
          SegProperCrosses (D.vertex (Sum.inl u₁)) (D.vertex (Sum.inr v₁))
            (D.vertex (Sum.inl u₂)) (D.vertex (Sum.inr v₂)) := by
      intro q' r' b₁'' c₁'' b₂'' c₂'' hpr' hb1'' hc1'' hs1'' hb2'' hc2'' hs2'' hu' hv' hlb hgt
      set den := b₂'' * (1 - a₁') + b₁'' * a₂'
      have hden_gt_b2 : b₂'' < den := by dsimp [den]; nlinarith
      have hden_gt_b1 : b₁'' < den := by
        have : den - b₁'' = c₁'' * b₂'' - b₁'' * c₂'' := by dsimp [den]; nlinarith
        linarith
      have hden_pos : 0 < den := by linarith
      refine ⟨r', p, v, u, hpr'.symm, huv.symm, (segProperCrosses_iff _ _ _ _).mpr
        ⟨b₁'' / den, ⟨div_pos hb1'' hden_pos, (div_lt_one hden_pos).mpr hden_gt_b1⟩,
         b₂'' / den, ⟨div_pos hb2'' hden_pos, (div_lt_one hden_pos).mpr hden_gt_b2⟩, ?_⟩⟩
      rw [segPt_eq, segPt_eq, hu', hv']; simp only [Complex.real_smul]; push_cast
      have hdc : (den : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_pos.ne'
      have hdeq : (den : ℂ) = (b₂'' : ℂ) * (1 - (a₁' : ℂ)) + (b₁'' : ℂ) * (a₂' : ℂ) := by
        dsimp [den]; push_cast; ring
      have hc1 : (a₁' : ℂ) + (b₁'' : ℂ) + (c₁'' : ℂ) = 1 := by exact_mod_cast hs1''
      have hc2 : (a₂' : ℂ) + (b₂'' : ℂ) + (c₂'' : ℂ) = 1 := by exact_mod_cast hs2''
      have hc1s : (c₁'' : ℂ) = 1 - (a₁' : ℂ) - (b₁'' : ℂ) := by linear_combination hc1
      have hc2s : (c₂'' : ℂ) = 1 - (a₂' : ℂ) - (b₂'' : ℂ) := by linear_combination hc2
      field_simp [hdc]; rw [hdeq, hc1s, hc2s]; ring
    rcases lt_trichotomy (b₁' * c₂') (c₁' * b₂') with hlt | heq | hgt
    · exact hcut hpr hb1' hc1' hs1' hb2' hc2' hs2' hu hv hltb hlt
    · exfalso
      -- `v ∈ (p, u)` with ratio `b₂' / b₁' ∈ (0, 1)`!
      have ha_lt : -a₂' < -a₁' := by nlinarith
      have hb_lt : b₂' < b₁' := by
        have hsum_lt : b₂' + c₂' < b₁' + c₁' := by linarith
        nlinarith
      apply D.vertex_notMem_openSeg
        (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph A B).Adj (Sum.inl p) (Sum.inr u)) (Sum.inr v)
      refine (onOpenSeg_iff _ _ _).mpr
        ⟨b₂' / b₁', ⟨div_pos hb2' hb1', (div_lt_one hb1').mpr hb_lt⟩, ?_⟩
      rw [segPt_eq, hu, hv]; simp only [Complex.real_smul]; push_cast
      have hne : (b₁' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb1'.ne'
      have hc1 : (a₁' : ℂ) + (b₁' : ℂ) + (c₁' : ℂ) = 1 := by exact_mod_cast hs1'
      have hc2 : (a₂' : ℂ) + (b₂' : ℂ) + (c₂' : ℂ) = 1 := by exact_mod_cast hs2'
      have ha1s : (a₁' : ℂ) = 1 - (b₁' : ℂ) - (c₁' : ℂ) := by linear_combination hc1
      have ha2s : (a₂' : ℂ) = 1 - (b₂' : ℂ) - (c₂' : ℂ) := by linear_combination hc2
      have hce : (b₁' : ℂ) * (c₂' : ℂ) = (c₁' : ℂ) * (b₂' : ℂ) := by exact_mod_cast heq
      field_simp [hne]; rw [ha1s, ha2s]
      linear_combination (D.vertex (Sum.inl p) - D.vertex (Sum.inl r)) * hce
    · exact hcut hpq hc1' hb1' (by linarith) hc2' hb2' (by linarith)
        (by rw [hu]; abel) (by rw [hv]; abel) hltc hgt
  have hdiag : ∀ {u v : B} {a₁' b₁' c₁' a₂' b₂' c₂' : ℝ}, u ≠ v →
      a₁' < 0 → 0 < b₁' → 0 < c₁' → a₁' + b₁' + c₁' = 1 →
      a₂' < 0 → 0 < b₂' → 0 < c₂' → a₂' + b₂' + c₂' = 1 →
      D.vertex (Sum.inr u) =
        a₁' • D.vertex (Sum.inl p) + b₁' • D.vertex (Sum.inl q) + c₁' • D.vertex (Sum.inl r) →
      D.vertex (Sum.inr v) =
        a₂' • D.vertex (Sum.inl p) + b₂' • D.vertex (Sum.inl q) + c₂' • D.vertex (Sum.inl r) →
      b₂' * (-a₁') < b₁' * (-a₂') → c₁' * (-a₂') < c₂' * (-a₁') →
      ∃ (u₁ u₂ : A) (v₁ v₂ : B), u₁ ≠ u₂ ∧ v₁ ≠ v₂ ∧
        SegProperCrosses (D.vertex (Sum.inl u₁)) (D.vertex (Sum.inr v₁))
          (D.vertex (Sum.inl u₂)) (D.vertex (Sum.inr v₂)) := by
    intro u v a₁' b₁' c₁' a₂' b₂' c₂' huv ha1' hb1' hc1' hs1' ha2' hb2' hc2' hs2' hu hv h1 h2
    set den := (-a₂') * b₁' - (-a₁') * b₂' + (-a₁')
    have hden_gt1 : -a₁' < den := by dsimp [den]; linarith
    have hden_gt2 : -a₂' < den := by
      have : den - (-a₂') = c₂' * (-a₁') - c₁' * (-a₂') := by dsimp [den]; nlinarith
      linarith
    have hden_pos : 0 < den := by linarith
    refine ⟨r, q, u, v, hqr.symm, huv, (segProperCrosses_iff _ _ _ _).mpr
      ⟨(-a₂') / den, ⟨div_pos (by linarith) hden_pos, (div_lt_one hden_pos).mpr hden_gt2⟩,
       (-a₁') / den, ⟨div_pos (by linarith) hden_pos, (div_lt_one hden_pos).mpr hden_gt1⟩, ?_⟩⟩
    rw [segPt_eq, segPt_eq, hu, hv]; simp only [Complex.real_smul]; push_cast
    have hdc : (den : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_pos.ne'
    have hdeq : (den : ℂ) = -(a₂' : ℂ) * (b₁' : ℂ) + (a₁' : ℂ) * (b₂' : ℂ) - (a₁' : ℂ) := by
      dsimp [den]; push_cast; ring
    have hc1 : (a₁' : ℂ) + (b₁' : ℂ) + (c₁' : ℂ) = 1 := by exact_mod_cast hs1'
    have hc2 : (a₂' : ℂ) + (b₂' : ℂ) + (c₂' : ℂ) = 1 := by exact_mod_cast hs2'
    have hc1s : (c₁' : ℂ) = 1 - (a₁' : ℂ) - (b₁' : ℂ) := by linear_combination hc1
    have hc2s : (c₂' : ℂ) = 1 - (a₂' : ℂ) - (b₂' : ℂ) := by linear_combination hc2
    field_simp [hdc]; rw [hdeq, hc1s, hc2s]; ring
  have hno_eq_b : m₁ * (-l₂) ≠ m₂ * (-l₁) := by
    intro heq
    rcases lt_trichotomy (-l₁) (-l₂) with hlt | heql | hgt
    · apply D.vertex_notMem_openSeg
        (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph A B).Adj (Sum.inl r) (Sum.inr y)) (Sum.inr x)
      refine (onOpenSeg_iff _ _ _).mpr ⟨(-l₁) / (-l₂),
        ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr hlt⟩, ?_⟩
      rw [segPt_eq, hx, hy]; simp only [Complex.real_smul]; push_cast
      have hne : (l₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl2.ne
      have hc1 : (l₁ : ℂ) + (m₁ : ℂ) + (n₁ : ℂ) = 1 := by exact_mod_cast hs1
      have hc2 : (l₂ : ℂ) + (m₂ : ℂ) + (n₂ : ℂ) = 1 := by exact_mod_cast hs2
      have hn1s : (n₁ : ℂ) = 1 - (l₁ : ℂ) - (m₁ : ℂ) := by linear_combination hc1
      have hn2s : (n₂ : ℂ) = 1 - (l₂ : ℂ) - (m₂ : ℂ) := by linear_combination hc2
      have hce : (m₁ : ℂ) * (l₂ : ℂ) = (m₂ : ℂ) * (l₁ : ℂ) := by
        exact_mod_cast (by linarith : m₁ * l₂ = m₂ * l₁)
      field_simp [hne]; rw [hn1s, hn2s]
      linear_combination (D.vertex (Sum.inl r) - D.vertex (Sum.inl q)) * hce
    · exact hxy (Sum.inr.inj (D.vertex_injective
        (by rw [hx, hy, show l₁ = l₂ by linarith, show m₁ = m₂ by nlinarith,
          show n₁ = n₂ by nlinarith])))
    · apply D.vertex_notMem_openSeg
        (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph A B).Adj (Sum.inl r) (Sum.inr x)) (Sum.inr y)
      refine (onOpenSeg_iff _ _ _).mpr ⟨(-l₂) / (-l₁),
        ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr hgt⟩, ?_⟩
      rw [segPt_eq, hx, hy]; simp only [Complex.real_smul]; push_cast
      have hne : (l₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl1.ne
      have hn1s : (n₁ : ℂ) = 1 - (l₁ : ℂ) - (m₁ : ℂ) := by
        have hc1 : (l₁ : ℂ) + (m₁ : ℂ) + (n₁ : ℂ) = 1 := by exact_mod_cast hs1
        linear_combination hc1
      have hn2s : (n₂ : ℂ) = 1 - (l₂ : ℂ) - (m₂ : ℂ) := by
        have hc2 : (l₂ : ℂ) + (m₂ : ℂ) + (n₂ : ℂ) = 1 := by exact_mod_cast hs2
        linear_combination hc2
      have hce : (m₁ : ℂ) * (l₂ : ℂ) = (m₂ : ℂ) * (l₁ : ℂ) := by
        exact_mod_cast (by linarith : m₁ * l₂ = m₂ * l₁)
      field_simp [hne]; rw [hn1s, hn2s]
      linear_combination (D.vertex (Sum.inl q) - D.vertex (Sum.inl r)) * hce
  have hno_eq_c : n₁ * (-l₂) ≠ n₂ * (-l₁) := by
    intro heq
    rcases lt_trichotomy (-l₁) (-l₂) with hlt | heql | hgt
    · apply D.vertex_notMem_openSeg
        (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph A B).Adj (Sum.inl q) (Sum.inr y)) (Sum.inr x)
      refine (onOpenSeg_iff _ _ _).mpr ⟨(-l₁) / (-l₂),
        ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr hlt⟩, ?_⟩
      rw [segPt_eq, hx, hy]; simp only [Complex.real_smul]; push_cast
      have hne : (l₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl2.ne
      have hm1s : (m₁ : ℂ) = 1 - (l₁ : ℂ) - (n₁ : ℂ) := by
        have hc1 : (l₁ : ℂ) + (m₁ : ℂ) + (n₁ : ℂ) = 1 := by exact_mod_cast hs1
        linear_combination hc1
      have hm2s : (m₂ : ℂ) = 1 - (l₂ : ℂ) - (n₂ : ℂ) := by
        have hc2 : (l₂ : ℂ) + (m₂ : ℂ) + (n₂ : ℂ) = 1 := by exact_mod_cast hs2
        linear_combination hc2
      have hce : (n₁ : ℂ) * (l₂ : ℂ) = (n₂ : ℂ) * (l₁ : ℂ) := by
        exact_mod_cast (by linarith : n₁ * l₂ = n₂ * l₁)
      field_simp [hne]; rw [hm1s, hm2s]
      linear_combination (D.vertex (Sum.inl q) - D.vertex (Sum.inl r)) * hce
    · exact hxy (Sum.inr.inj (D.vertex_injective
        (by rw [hx, hy, show l₁ = l₂ by linarith, show m₁ = m₂ by nlinarith,
          show n₁ = n₂ by nlinarith])))
    · apply D.vertex_notMem_openSeg
        (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph A B).Adj (Sum.inl q) (Sum.inr x)) (Sum.inr y)
      refine (onOpenSeg_iff _ _ _).mpr ⟨(-l₂) / (-l₁),
        ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr hgt⟩, ?_⟩
      rw [segPt_eq, hx, hy]; simp only [Complex.real_smul]; push_cast
      have hne : (l₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl1.ne
      have hm1s : (m₁ : ℂ) = 1 - (l₁ : ℂ) - (n₁ : ℂ) := by
        have hc1 : (l₁ : ℂ) + (m₁ : ℂ) + (n₁ : ℂ) = 1 := by exact_mod_cast hs1
        linear_combination hc1
      have hm2s : (m₂ : ℂ) = 1 - (l₂ : ℂ) - (n₂ : ℂ) := by
        have hc2 : (l₂ : ℂ) + (m₂ : ℂ) + (n₂ : ℂ) = 1 := by exact_mod_cast hs2
        linear_combination hc2
      have hce : (n₁ : ℂ) * (l₂ : ℂ) = (n₂ : ℂ) * (l₁ : ℂ) := by
        exact_mod_cast (by linarith : n₁ * l₂ = n₂ * l₁)
      field_simp [hne]; rw [hm1s, hm2s]
      linear_combination (D.vertex (Sum.inl r) - D.vertex (Sum.inl q)) * hce
  rcases lt_or_gt_of_ne hno_eq_b with hb | hb <;> rcases lt_or_gt_of_ne hno_eq_c with hc | hc
  · exact hsub_cross hxy hl1 hm1 hn1 hs1 hl2 hm2 hn2 hs2 hx hy hb hc
  · exact hdiag hxy.symm hl2 hm2 hn2 hs2 hl1 hm1 hn1 hs1 hy hx hb hc
  · exact hdiag hxy hl1 hm1 hn1 hs1 hl2 hm2 hn2 hs2 hx hy hb hc
  · exact hsub_cross hxy.symm hl2 hm2 hn2 hs2 hl1 hm1 hn1 hs1 hy hx hb hc

/-- Helper 5 for `K_{3,3}`: `x ∈ B_p` and `y ∈ B_q` (distinct 2-negative regions) always cross. -/
private theorem k33_B_diff {A B : Type*}
    (D : StraightLineDrawing (completeBipartiteGraph A B))
    {p q r : A} {x y : B} {l₁ m₁ n₁ l₂ m₂ n₂ : ℝ}
    (hpq : p ≠ q) (hxy : x ≠ y)
    (hl1 : 0 < l₁) (hm1 : m₁ < 0) (hn1 : n₁ < 0) (hs1 : l₁ + m₁ + n₁ = 1)
    (hl2 : l₂ < 0) (hm2 : 0 < m₂) (hn2 : n₂ < 0) (hs2 : l₂ + m₂ + n₂ = 1)
    (hx : D.vertex (Sum.inr x) =
      l₁ • D.vertex (Sum.inl p) + m₁ • D.vertex (Sum.inl q) + n₁ • D.vertex (Sum.inl r))
    (hy : D.vertex (Sum.inr y) =
      l₂ • D.vertex (Sum.inl p) + m₂ • D.vertex (Sum.inl q) + n₂ • D.vertex (Sum.inl r)) :
    ∃ (u₁ u₂ : A) (v₁ v₂ : B), u₁ ≠ u₂ ∧ v₁ ≠ v₂ ∧
      SegProperCrosses (D.vertex (Sum.inl u₁)) (D.vertex (Sum.inr v₁))
        (D.vertex (Sum.inl u₂)) (D.vertex (Sum.inr v₂)) := by
  set den := (-n₂) * l₁ + (-n₁) * (1 - l₂)
  have hden_pos : 0 < den := by dsimp [den]; nlinarith
  have hden_gt2 : -n₂ < den := by dsimp [den]; nlinarith
  have hden_gt1 : -n₁ < den := by dsimp [den]; nlinarith
  refine ⟨q, p, x, y, hpq.symm, hxy, (segProperCrosses_iff _ _ _ _).mpr
    ⟨(-n₂) / den, ⟨div_pos (by linarith) hden_pos, (div_lt_one hden_pos).mpr hden_gt2⟩,
     (-n₁) / den, ⟨div_pos (by linarith) hden_pos, (div_lt_one hden_pos).mpr hden_gt1⟩, ?_⟩⟩
  rw [segPt_eq, segPt_eq, hx, hy]; simp only [Complex.real_smul]; push_cast
  have hdc : (den : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_pos.ne'
  have hdeq : (den : ℂ) = -(n₂ : ℂ) * (l₁ : ℂ) - (n₁ : ℂ) * (1 - (l₂ : ℂ)) := by
    dsimp [den]; push_cast; ring
  have hc1 : (l₁ : ℂ) + (m₁ : ℂ) + (n₁ : ℂ) = 1 := by exact_mod_cast hs1
  have hc2 : (l₂ : ℂ) + (m₂ : ℂ) + (n₂ : ℂ) = 1 := by exact_mod_cast hs2
  have hm1s : (m₁ : ℂ) = 1 - (l₁ : ℂ) - (n₁ : ℂ) := by linear_combination hc1
  have hm2s : (m₂ : ℂ) = 1 - (l₂ : ℂ) - (n₂ : ℂ) := by linear_combination hc2
  field_simp [hdc]; rw [hdeq, hm1s, hm2s]; ring

/-- Helper 6 for `K_{3,3}`: two `B`-vertices in the same 2-negative region `B_p` force a crossing.
-/
private theorem k33_B_same {A B : Type*}
    (D : StraightLineDrawing (completeBipartiteGraph A B))
    {p q r : A} {x y : B} {l₁ m₁ n₁ l₂ m₂ n₂ : ℝ}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hxy : x ≠ y)
    (hl1 : 0 < l₁) (hm1 : m₁ < 0) (hn1 : n₁ < 0) (hs1 : l₁ + m₁ + n₁ = 1)
    (hl2 : 0 < l₂) (hm2 : m₂ < 0) (hn2 : n₂ < 0) (hs2 : l₂ + m₂ + n₂ = 1)
    (hx : D.vertex (Sum.inr x) =
      l₁ • D.vertex (Sum.inl p) + m₁ • D.vertex (Sum.inl q) + n₁ • D.vertex (Sum.inl r))
    (hy : D.vertex (Sum.inr y) =
      l₂ • D.vertex (Sum.inl p) + m₂ • D.vertex (Sum.inl q) + n₂ • D.vertex (Sum.inl r)) :
    ∃ (u₁ u₂ : A) (v₁ v₂ : B), u₁ ≠ u₂ ∧ v₁ ≠ v₂ ∧
      SegProperCrosses (D.vertex (Sum.inl u₁)) (D.vertex (Sum.inr v₁))
        (D.vertex (Sum.inl u₂)) (D.vertex (Sum.inr v₂)) := by
  have hsub_B : ∀ {u v : B} {a₁' b₁' c₁' a₂' b₂' c₂' : ℝ}, u ≠ v →
      0 < a₁' → b₁' < 0 → c₁' < 0 → a₁' + b₁' + c₁' = 1 →
      0 < a₂' → b₂' < 0 → c₂' < 0 → a₂' + b₂' + c₂' = 1 →
      D.vertex (Sum.inr u) =
        a₁' • D.vertex (Sum.inl p) + b₁' • D.vertex (Sum.inl q) + c₁' • D.vertex (Sum.inl r) →
      D.vertex (Sum.inr v) =
        a₂' • D.vertex (Sum.inl p) + b₂' • D.vertex (Sum.inl q) + c₂' • D.vertex (Sum.inl r) →
      (-b₁') * a₂' < (-b₂') * a₁' → (-c₁') * a₂' < (-c₂') * a₁' →
      ∃ (u₁ u₂ : A) (v₁ v₂ : B), u₁ ≠ u₂ ∧ v₁ ≠ v₂ ∧
        SegProperCrosses (D.vertex (Sum.inl u₁)) (D.vertex (Sum.inr v₁))
          (D.vertex (Sum.inl u₂)) (D.vertex (Sum.inr v₂)) := by
    intro u v a₁' b₁' c₁' a₂' b₂' c₂' huv ha1' hb1' hc1' hs1' ha2' hb2' hc2' hs2' hu hv hltb hltc
    have hcut : ∀ {q' r' : A} {b₁'' c₁'' b₂'' c₂'' : ℝ}, p ≠ r' →
        b₁'' < 0 → c₁'' < 0 → a₁' + b₁'' + c₁'' = 1 →
        b₂'' < 0 → c₂'' < 0 → a₂' + b₂'' + c₂'' = 1 →
        D.vertex (Sum.inr u) =
          a₁' • D.vertex (Sum.inl p) + b₁'' • D.vertex (Sum.inl q') + c₁'' • D.vertex (Sum.inl r') →
        D.vertex (Sum.inr v) =
          a₂' • D.vertex (Sum.inl p) + b₂'' • D.vertex (Sum.inl q') + c₂'' • D.vertex (Sum.inl r') →
        (-b₁'') * a₂' < (-b₂'') * a₁' → (-b₁'') * (-c₂'') < (-c₁'') * (-b₂'') →
        ∃ (u₁ u₂ : A) (v₁ v₂ : B), u₁ ≠ u₂ ∧ v₁ ≠ v₂ ∧
          SegProperCrosses (D.vertex (Sum.inl u₁)) (D.vertex (Sum.inr v₁))
            (D.vertex (Sum.inl u₂)) (D.vertex (Sum.inr v₂)) := by
      intro q' r' b₁'' c₁'' b₂'' c₂'' hpr' hb1'' hc1'' hs1'' hb2'' hc2'' hs2'' hu' hv' hlb hgt
      set den := (-b₂'') * a₁' - (-b₁'') * (a₂' - 1)
      have hden_gt_b2 : -b₂'' < den := by
        have : den - (-b₂'') = (-c₁'') * (-b₂'') - (-b₁'') * (-c₂'') := by
          dsimp [den]; linear_combination (-b₂'') * hs1'' - (-b₁'') * hs2''
        linarith
      have hden_gt_b1 : -b₁'' < den := by dsimp [den]; nlinarith
      have hden_pos : 0 < den := by linarith
      refine ⟨r', p, u, v, hpr'.symm, huv, (segProperCrosses_iff _ _ _ _).mpr
        ⟨(-b₂'') / den, ⟨div_pos (by linarith) hden_pos, (div_lt_one hden_pos).mpr hden_gt_b2⟩,
         (-b₁'') / den, ⟨div_pos (by linarith) hden_pos, (div_lt_one hden_pos).mpr hden_gt_b1⟩, ?_⟩⟩
      rw [segPt_eq, segPt_eq, hu', hv']; simp only [Complex.real_smul]; push_cast
      have hdc : (den : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_pos.ne'
      have hdeq : (den : ℂ) = -(b₂'' : ℂ) * (a₁' : ℂ) + (b₁'' : ℂ) * ((a₂' : ℂ) - 1) := by
        dsimp [den]; push_cast; ring
      have hc1 : (a₁' : ℂ) + (b₁'' : ℂ) + (c₁'' : ℂ) = 1 := by exact_mod_cast hs1''
      have hc2 : (a₂' : ℂ) + (b₂'' : ℂ) + (c₂'' : ℂ) = 1 := by exact_mod_cast hs2''
      have hc1s : (c₁'' : ℂ) = 1 - (a₁' : ℂ) - (b₁'' : ℂ) := by linear_combination hc1
      have hc2s : (c₂'' : ℂ) = 1 - (a₂' : ℂ) - (b₂'' : ℂ) := by linear_combination hc2
      field_simp [hdc]; rw [hdeq, hc1s, hc2s]; ring
    rcases lt_trichotomy ((-c₁') * (-b₂')) ((-b₁') * (-c₂')) with hlt | heq | hgt
    · exact hcut hpq hc1' hb1' (by linarith) hc2' hb2' (by linarith)
        (by rw [hu]; abel) (by rw [hv]; abel) hltc hlt
    · exfalso
      have ha_lt : a₁' < a₂' := by nlinarith
      have hb_lt : -b₁' < -b₂' := by
        have hsum_lt : -b₁' + (-c₁') < -b₂' + (-c₂') := by linarith
        nlinarith
      apply D.vertex_notMem_openSeg
        (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph A B).Adj (Sum.inl p) (Sum.inr v)) (Sum.inr u)
      refine (onOpenSeg_iff _ _ _).mpr ⟨(-b₁') / (-b₂'),
        ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr hb_lt⟩, ?_⟩
      rw [segPt_eq, hu, hv]; simp only [Complex.real_smul]; push_cast
      have hne : (b₂' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb2'.ne
      have hc1 : (a₁' : ℂ) + (b₁' : ℂ) + (c₁' : ℂ) = 1 := by exact_mod_cast hs1'
      have hc2 : (a₂' : ℂ) + (b₂' : ℂ) + (c₂' : ℂ) = 1 := by exact_mod_cast hs2'
      have ha1s : (a₁' : ℂ) = 1 - (b₁' : ℂ) - (c₁' : ℂ) := by linear_combination hc1
      have ha2s : (a₂' : ℂ) = 1 - (b₂' : ℂ) - (c₂' : ℂ) := by linear_combination hc2
      have hce : (c₁' : ℂ) * (b₂' : ℂ) = (b₁' : ℂ) * (c₂' : ℂ) := by
        have : c₁' * b₂' = b₁' * c₂' := by linarith
        exact_mod_cast this
      field_simp [hne]; rw [ha1s, ha2s]
      linear_combination (D.vertex (Sum.inl p) - D.vertex (Sum.inl r)) * hce
    · exact hcut hpr hb1' hc1' hs1' hb2' hc2' hs2' hu hv hltb hgt
  have hdiag_B : ∀ {u v : B} {a₁' b₁' c₁' a₂' b₂' c₂' : ℝ}, u ≠ v →
      0 < a₁' → b₁' < 0 → c₁' < 0 → a₁' + b₁' + c₁' = 1 →
      0 < a₂' → b₂' < 0 → c₂' < 0 → a₂' + b₂' + c₂' = 1 →
      D.vertex (Sum.inr u) =
        a₁' • D.vertex (Sum.inl p) + b₁' • D.vertex (Sum.inl q) + c₁' • D.vertex (Sum.inl r) →
      D.vertex (Sum.inr v) =
        a₂' • D.vertex (Sum.inl p) + b₂' • D.vertex (Sum.inl q) + c₂' • D.vertex (Sum.inl r) →
      (-b₂') * a₁' < (-b₁') * a₂' → (-c₁') * a₂' < (-c₂') * a₁' →
      ∃ (u₁ u₂ : A) (v₁ v₂ : B), u₁ ≠ u₂ ∧ v₁ ≠ v₂ ∧
        SegProperCrosses (D.vertex (Sum.inl u₁)) (D.vertex (Sum.inr v₁))
          (D.vertex (Sum.inl u₂)) (D.vertex (Sum.inr v₂)) := by
    intro u v a₁' b₁' c₁' a₂' b₂' c₂' huv ha1' hb1' hc1' hs1' ha2' hb2' hc2' hs2' hu hv h1 h2
    set den := a₂' * (1 - b₁') + a₁' * b₂'
    have hden_gt2 : a₂' < den := by dsimp [den]; nlinarith
    have hden_gt1 : a₁' < den := by
      have : den - a₁' = (-c₂') * a₁' - (-c₁') * a₂' := by dsimp [den]; nlinarith
      linarith
    have hden_pos : 0 < den := by linarith
    refine ⟨q, r, u, v, hqr, huv, (segProperCrosses_iff _ _ _ _).mpr
      ⟨a₂' / den, ⟨div_pos ha2' hden_pos, (div_lt_one hden_pos).mpr hden_gt2⟩,
       a₁' / den, ⟨div_pos ha1' hden_pos, (div_lt_one hden_pos).mpr hden_gt1⟩, ?_⟩⟩
    rw [segPt_eq, segPt_eq, hu, hv]; simp only [Complex.real_smul]; push_cast
    have hdc : (den : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_pos.ne'
    have hdeq : (den : ℂ) = (a₂' : ℂ) * (1 - (b₁' : ℂ)) + (a₁' : ℂ) * (b₂' : ℂ) := by
      dsimp [den]; push_cast; ring
    have hc1 : (a₁' : ℂ) + (b₁' : ℂ) + (c₁' : ℂ) = 1 := by exact_mod_cast hs1'
    have hc2 : (a₂' : ℂ) + (b₂' : ℂ) + (c₂' : ℂ) = 1 := by exact_mod_cast hs2'
    have hc1s : (c₁' : ℂ) = 1 - (a₁' : ℂ) - (b₁' : ℂ) := by linear_combination hc1
    have hc2s : (c₂' : ℂ) = 1 - (a₂' : ℂ) - (b₂' : ℂ) := by linear_combination hc2
    field_simp [hdc]; rw [hdeq, hc1s, hc2s]; ring
  have hno_eq_gen : ∀ (q' r' : A) (m₁' n₁' m₂' n₂' : ℝ),
      l₁ + m₁' + n₁' = 1 → l₂ + m₂' + n₂' = 1 →
      D.vertex (Sum.inr x) =
        l₁ • D.vertex (Sum.inl p) + m₁' • D.vertex (Sum.inl q') + n₁' • D.vertex (Sum.inl r') →
      D.vertex (Sum.inr y) =
        l₂ • D.vertex (Sum.inl p) + m₂' • D.vertex (Sum.inl q') + n₂' • D.vertex (Sum.inl r') →
      (-m₁') * l₂ ≠ (-m₂') * l₁ := by
    intro q' r' m₁' n₁' m₂' n₂' hs1' hs2' hx' hy' heq
    have hce : (m₁' : ℂ) * (l₂ : ℂ) = (m₂' : ℂ) * (l₁ : ℂ) := by
      exact_mod_cast (by linarith : m₁' * l₂ = m₂' * l₁)
    have hn1s : (n₁' : ℂ) = 1 - (l₁ : ℂ) - (m₁' : ℂ) := by
      have : (l₁ : ℂ) + (m₁' : ℂ) + (n₁' : ℂ) = 1 := by exact_mod_cast hs1'
      linear_combination this
    have hn2s : (n₂' : ℂ) = 1 - (l₂ : ℂ) - (m₂' : ℂ) := by
      have : (l₂ : ℂ) + (m₂' : ℂ) + (n₂' : ℂ) = 1 := by exact_mod_cast hs2'
      linear_combination this
    rcases lt_trichotomy l₁ l₂ with hlt | heql | hgt
    · apply D.vertex_notMem_openSeg
        (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph A B).Adj (Sum.inl r') (Sum.inr y)) (Sum.inr x)
      refine (onOpenSeg_iff _ _ _).mpr ⟨l₁ / l₂, ⟨div_pos hl1 hl2, (div_lt_one hl2).mpr hlt⟩, ?_⟩
      rw [segPt_eq, hx', hy']; simp only [Complex.real_smul]; push_cast
      have hne : (l₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl2.ne'
      field_simp [hne]; rw [hn1s, hn2s]
      linear_combination (D.vertex (Sum.inl r') - D.vertex (Sum.inl q')) * hce
    · subst heql
      have hm_eq : m₁' = m₂' := by nlinarith
      have hn_eq : n₁' = n₂' := by linarith
      exact hxy (Sum.inr.inj (D.vertex_injective (by rw [hx', hy', hm_eq, hn_eq])))
    · apply D.vertex_notMem_openSeg
        (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph A B).Adj (Sum.inl r') (Sum.inr x)) (Sum.inr y)
      refine (onOpenSeg_iff _ _ _).mpr ⟨l₂ / l₁, ⟨div_pos hl2 hl1, (div_lt_one hl1).mpr hgt⟩, ?_⟩
      rw [segPt_eq, hx', hy']; simp only [Complex.real_smul]; push_cast
      have hne : (l₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl1.ne'
      field_simp [hne]; rw [hn1s, hn2s]
      linear_combination (D.vertex (Sum.inl q') - D.vertex (Sum.inl r')) * hce
  have hno_eq_b : (-m₁) * l₂ ≠ (-m₂) * l₁ := hno_eq_gen q r m₁ n₁ m₂ n₂ hs1 hs2 hx hy
  have hno_eq_c : (-n₁) * l₂ ≠ (-n₂) * l₁ :=
    hno_eq_gen r q n₁ m₁ n₂ m₂ (by linarith) (by linarith) (by rw [hx]; abel) (by rw [hy]; abel)
  rcases lt_or_gt_of_ne hno_eq_b with hb | hb <;> rcases lt_or_gt_of_ne hno_eq_c with hc | hc
  · exact hsub_B hxy hl1 hm1 hn1 hs1 hl2 hm2 hn2 hs2 hx hy hb hc
  · exact hdiag_B hxy.symm hl2 hm2 hn2 hs2 hl1 hm1 hn1 hs1 hy hx hb hc
  · exact hdiag_B hxy hl1 hm1 hn1 hs1 hl2 hm2 hn2 hs2 hx hy hb hc
  · exact hsub_B hxy.symm hl2 hm2 hn2 hs2 hl1 hm1 hn1 hs1 hy hx hb hc

/-- Pure barycentric proof that every straight-line drawing of `K_{3,3}` contains a proper
crossing. -/
theorem exists_crossing_completeBipartite_three_three {A B : Type*}
    (D : StraightLineDrawing (completeBipartiteGraph A B))
    (a₁ a₂ a₃ : A) (b₁ b₂ b₃ : B)
    (ha12 : a₁ ≠ a₂) (ha13 : a₁ ≠ a₃) (ha23 : a₂ ≠ a₃)
    (hb12 : b₁ ≠ b₂) (hb13 : b₁ ≠ b₃) (hb23 : b₂ ≠ b₃) :
    ∃ (u₁ u₂ : A) (v₁ v₂ : B), u₁ ≠ u₂ ∧ v₁ ≠ v₂ ∧
      SegProperCrosses (D.vertex (Sum.inl u₁)) (D.vertex (Sum.inr v₁))
        (D.vertex (Sum.inl u₂)) (D.vertex (Sum.inr v₂)) := by
  -- First handle collinear `{a₁, a₂, a₃}`
  by_cases hcolA : cross2 (D.vertex (Sum.inl a₂) - D.vertex (Sum.inl a₁))
      (D.vertex (Sum.inl a₃) - D.vertex (Sum.inl a₁)) = 0
  · have hcol_ordered : ∀ {p q r : A}, p ≠ q → p ≠ r → q ≠ r →
        ∀ {t₀ : ℝ}, t₀ ∈ Set.Ioo (0 : ℝ) 1 →
        D.vertex (Sum.inl q) = segPt (D.vertex (Sum.inl p)) (D.vertex (Sum.inl r)) t₀ →
        ∃ (u₁ u₂ : A) (v₁ v₂ : B), u₁ ≠ u₂ ∧ v₁ ≠ v₂ ∧
          SegProperCrosses (D.vertex (Sum.inl u₁)) (D.vertex (Sum.inr v₁))
            (D.vertex (Sum.inl u₂)) (D.vertex (Sum.inr v₂)) := by
      intro p q r hpq hpr hqr t₀ ht₀ hq
      have hne_line : ∀ b : B, cross2 (D.vertex (Sum.inl r) - D.vertex (Sum.inl p))
          (D.vertex (Sum.inr b) - D.vertex (Sum.inl p)) ≠ 0 := by
        intro b h0
        have hrp : D.vertex (Sum.inl r) - D.vertex (Sum.inl p) ≠ 0 :=
          sub_ne_zero.mpr (fun h => hpr (Sum.inl.inj (D.vertex_injective h)).symm)
        obtain ⟨s, hs⟩ := exists_smul_eq_of_cross2_eq_zero hrp h0
        have hb_eq : D.vertex (Sum.inr b) =
            segPt (D.vertex (Sum.inl p)) (D.vertex (Sum.inl r)) s := by
          rw [segPt_eq, ← hs]; ring
        have hsp : s ≠ 0 := fun h => by
          subst h; rw [segPt_zero] at hb_eq; cases D.vertex_injective hb_eq
        have hsr : s ≠ 1 := fun h => by
          subst h; rw [segPt_one] at hb_eq; cases D.vertex_injective hb_eq
        have hsq : s ≠ t₀ := fun h => by
          subst h; rw [← hq] at hb_eq; cases D.vertex_injective hb_eq
        rcases lt_or_gt_of_ne hsp with hsn | hsp'
        · apply D.vertex_notMem_openSeg
            (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph A B).Adj (Sum.inl q) (Sum.inr b))
            (Sum.inl p)
          refine (onOpenSeg_iff _ _ _).mpr ⟨t₀ / (t₀ - s),
            ⟨div_pos ht₀.1 (by linarith [ht₀.1, hsn]),
             (div_lt_one (by linarith [ht₀.1, hsn])).mpr (by linarith [hsn])⟩, ?_⟩
          rw [segPt_eq, hq, hb_eq, segPt_eq, segPt_eq]
          simp only [Complex.real_smul]; push_cast
          have hne : (t₀ : ℂ) - (s : ℂ) ≠ 0 := by
            rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr (by linarith [ht₀.1, hsn])
          field_simp [hne]; ring
        · rcases lt_or_gt_of_ne hsq with hlt | hgt
          · apply D.vertex_notMem_openSeg
              (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph A B).Adj (Sum.inl r) (Sum.inr b))
              (Sum.inl q)
            refine (onOpenSeg_iff _ _ _).mpr ⟨(1 - t₀) / (1 - s),
              ⟨div_pos (by linarith [ht₀.2]) (by linarith [ht₀.2, hlt]),
               (div_lt_one (by linarith [ht₀.2, hlt])).mpr (by linarith)⟩, ?_⟩
            rw [segPt_eq, hq, hb_eq, segPt_eq, segPt_eq]
            simp only [Complex.real_smul]; push_cast
            have hne : (1 : ℂ) - (s : ℂ) ≠ 0 := by
              rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
              exact Complex.ofReal_ne_zero.mpr (by linarith [ht₀.2, hlt])
            field_simp [hne]; ring
          · rcases lt_or_gt_of_ne hsr with hlt1 | hgt1
            · apply D.vertex_notMem_openSeg
                (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph A B).Adj (Sum.inl p) (Sum.inr b))
                (Sum.inl q)
              refine (onOpenSeg_iff _ _ _).mpr
                ⟨t₀ / s, ⟨div_pos ht₀.1 hsp', (div_lt_one hsp').mpr hgt⟩, ?_⟩
              rw [segPt_eq, hq, hb_eq, segPt_eq, segPt_eq]
              simp only [Complex.real_smul]; push_cast
              have hne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsp'.ne'
              field_simp [hne]; ring
            · apply D.vertex_notMem_openSeg
                (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph A B).Adj (Sum.inl q) (Sum.inr b))
                (Sum.inl r)
              refine (onOpenSeg_iff _ _ _).mpr ⟨(1 - t₀) / (s - t₀),
                ⟨div_pos (by linarith [ht₀.2]) (by linarith [ht₀.2, hgt1]),
                 (div_lt_one (by linarith [ht₀.2, hgt1])).mpr (by linarith)⟩, ?_⟩
              rw [segPt_eq, hq, hb_eq, segPt_eq, segPt_eq]
              simp only [Complex.real_smul]; push_cast
              have hne : (s : ℂ) - (t₀ : ℂ) ≠ 0 := by
                rw [← Complex.ofReal_sub]
                exact Complex.ofReal_ne_zero.mpr (by linarith [ht₀.2, hgt1])
              field_simp [hne]; ring
      have hpair : ∀ {x y : B}, x ≠ y →
          (0 < cross2 (D.vertex (Sum.inl r) - D.vertex (Sum.inl p))
              (D.vertex (Sum.inr x) - D.vertex (Sum.inl p)) ∧
           0 < cross2 (D.vertex (Sum.inl r) - D.vertex (Sum.inl p))
              (D.vertex (Sum.inr y) - D.vertex (Sum.inl p))) ∨
          (cross2 (D.vertex (Sum.inl r) - D.vertex (Sum.inl p))
              (D.vertex (Sum.inr x) - D.vertex (Sum.inl p)) < 0 ∧
           cross2 (D.vertex (Sum.inl r) - D.vertex (Sum.inl p))
              (D.vertex (Sum.inr y) - D.vertex (Sum.inl p)) < 0) →
          ∃ (u₁ u₂ : A) (v₁ v₂ : B), u₁ ≠ u₂ ∧ v₁ ≠ v₂ ∧
            SegProperCrosses (D.vertex (Sum.inl u₁)) (D.vertex (Sum.inr v₁))
              (D.vertex (Sum.inl u₂)) (D.vertex (Sum.inr v₂)) := by
        intro x y hxy hside
        rcases hside with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact k33_crossing_of_collinear_A D hpq hpr hqr hxy ht₀ hq hx hy
        · have hq' : D.vertex (Sum.inl q) =
              segPt (D.vertex (Sum.inl r)) (D.vertex (Sum.inl p)) (1 - t₀) := by
            rw [segPt_one_sub]; exact hq
          have hx' : 0 < cross2 (D.vertex (Sum.inl p) - D.vertex (Sum.inl r))
              (D.vertex (Sum.inr x) - D.vertex (Sum.inl r)) := by
            have : cross2 (D.vertex (Sum.inl p) - D.vertex (Sum.inl r))
                (D.vertex (Sum.inr x) - D.vertex (Sum.inl r)) =
                -cross2 (D.vertex (Sum.inl r) - D.vertex (Sum.inl p))
                  (D.vertex (Sum.inr x) - D.vertex (Sum.inl p)) := by
              rw [cross2_eq, cross2_eq]; simp; ring
            linarith
          have hy' : 0 < cross2 (D.vertex (Sum.inl p) - D.vertex (Sum.inl r))
              (D.vertex (Sum.inr y) - D.vertex (Sum.inl r)) := by
            have : cross2 (D.vertex (Sum.inl p) - D.vertex (Sum.inl r))
                (D.vertex (Sum.inr y) - D.vertex (Sum.inl r)) =
                -cross2 (D.vertex (Sum.inl r) - D.vertex (Sum.inl p))
                  (D.vertex (Sum.inr y) - D.vertex (Sum.inl p)) := by
              rw [cross2_eq, cross2_eq]; simp; ring
            linarith
          exact k33_crossing_of_collinear_A D hqr.symm hpr.symm hpq.symm hxy
            ⟨by linarith [ht₀.2], by linarith [ht₀.1]⟩ hq' hx' hy'
      rcases lt_or_gt_of_ne (hne_line b₁) with h1 | h1 <;>
        rcases lt_or_gt_of_ne (hne_line b₂) with h2 | h2 <;>
        rcases lt_or_gt_of_ne (hne_line b₃) with h3 | h3
      · exact hpair hb12 (Or.inr ⟨h1, h2⟩)
      · exact hpair hb12 (Or.inr ⟨h1, h2⟩)
      · exact hpair hb13 (Or.inr ⟨h1, h3⟩)
      · exact hpair hb23 (Or.inl ⟨h2, h3⟩)
      · exact hpair hb23 (Or.inr ⟨h2, h3⟩)
      · exact hpair hb13 (Or.inl ⟨h1, h3⟩)
      · exact hpair hb12 (Or.inl ⟨h1, h2⟩)
      · exact hpair hb12 (Or.inl ⟨h1, h2⟩)
    have h21_ne : D.vertex (Sum.inl a₂) - D.vertex (Sum.inl a₁) ≠ 0 :=
      sub_ne_zero.mpr (fun h => ha12 (Sum.inl.inj (D.vertex_injective h)).symm)
    obtain ⟨t, ht⟩ := exists_smul_eq_of_cross2_eq_zero h21_ne hcolA
    rcases lt_trichotomy t 0 with htn | rfl | htp
    · exact hcol_ordered ha12.symm ha23 ha13 (t₀ := 1 / (1 - t))
        ⟨div_pos one_pos (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
        (by
          rw [segPt_eq]
          have h3 : D.vertex (Sum.inl a₃) = D.vertex (Sum.inl a₁) +
              t • (D.vertex (Sum.inl a₂) - D.vertex (Sum.inl a₁)) := eq_add_of_sub_eq' ht
          rw [h3]; simp only [Complex.real_smul]; push_cast
          have hne : (1 : ℂ) - (t : ℂ) ≠ 0 := by
            rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
            exact Complex.ofReal_ne_zero.mpr (by linarith)
          field_simp [hne]; ring)
    · rw [zero_smul] at ht
      exact absurd (Sum.inl.inj (D.vertex_injective (sub_eq_zero.mp ht))) ha13.symm
    · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
      · exact hcol_ordered ha13 ha12 ha23.symm (t₀ := t) ⟨htp, ht1⟩ (by rw [segPt_eq, ← ht]; ring)
      · rw [one_smul] at ht
        exact absurd (Sum.inl.inj (D.vertex_injective (sub_left_inj.mp ht))) ha23.symm
      · exact hcol_ordered ha12 ha13 ha23 (t₀ := t⁻¹)
          ⟨inv_pos.mpr htp, inv_lt_one_of_one_lt₀ ht1⟩
          (by rw [segPt_eq, ht, smul_smul, inv_mul_cancel₀ htp.ne', one_smul]; ring)
  -- Non-collinear `{a₁, a₂, a₃}`: barycentric classification into 2 buckets
  have hb_coords : ∀ b : B, ∃ α β γ : ℝ, α + β + γ = 1 ∧
      D.vertex (Sum.inr b) =
        α • D.vertex (Sum.inl a₁) + β • D.vertex (Sum.inl a₂) + γ • D.vertex (Sum.inl a₃) ∧
      (((0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ) ∨ (α < 0 ∧ 0 < β ∧ 0 < γ) ∨
        (β < 0 ∧ 0 < α ∧ 0 < γ) ∨ (γ < 0 ∧ 0 < α ∧ 0 < β)) ∨
       ((0 < α ∧ β < 0 ∧ γ < 0) ∨ (0 < β ∧ α < 0 ∧ γ < 0) ∨ (0 < γ ∧ α < 0 ∧ β < 0))) := by
    intro b
    obtain ⟨α, β, γ, hs, hpt, _, _, _⟩ := barycentric_coords (x := D.vertex (Sum.inr b)) hcolA
    have hno_zneg : ∀ (p q r : A) (x y z : ℝ), x + y + z = 1 →
        D.vertex (Sum.inr b) = x • D.vertex (Sum.inl p) + y • D.vertex (Sum.inl q) +
          z • D.vertex (Sum.inl r) → z = 0 → 0 < x ∧ 0 < y := by
      intro p q r x y z hsum hb hz
      subst hz; rw [zero_smul, add_zero] at hb
      have hxy : x + y = 1 := by linarith
      have hx0 : x ≠ 0 := by
        intro h; subst h; have hy1 : y = 1 := by linarith
        rw [zero_smul, zero_add, hy1, one_smul] at hb; cases D.vertex_injective hb
      have hy0 : y ≠ 0 := by
        intro h; subst h; have hx1 : x = 1 := by linarith
        rw [zero_smul, add_zero, hx1, one_smul] at hb; cases D.vertex_injective hb
      rcases lt_or_gt_of_ne hx0 with hxn | hxp
      · exfalso
        apply D.vertex_notMem_openSeg
          (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph A B).Adj (Sum.inl p) (Sum.inr b)) (Sum.inl q)
        refine (onOpenSeg_iff _ _ _).mpr
          ⟨1 / y, ⟨div_pos one_pos (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
        rw [segPt_eq, hb]; simp only [Complex.real_smul]; push_cast
        have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
        have hxyc : (x : ℂ) + (y : ℂ) = 1 := by exact_mod_cast hxy
        have hxs : (x : ℂ) = 1 - (y : ℂ) := by linear_combination hxyc
        field_simp [hyc]; rw [hxs]; ring
      · rcases lt_or_gt_of_ne hy0 with hyn | hyp
        · exfalso
          apply D.vertex_notMem_openSeg
            (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph A B).Adj (Sum.inl q) (Sum.inr b))
            (Sum.inl p)
          refine (onOpenSeg_iff _ _ _).mpr ⟨1 / x,
            ⟨div_pos one_pos (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
          rw [segPt_eq, hb]; simp only [Complex.real_smul]; push_cast
          have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
          have hxyc : (x : ℂ) + (y : ℂ) = 1 := by exact_mod_cast hxy
          have hys : (y : ℂ) = 1 - (x : ℂ) := by linear_combination hxyc
          field_simp [hxc]; rw [hys]; ring
        · exact ⟨hxp, hyp⟩
    refine ⟨α, β, γ, hs, hpt, ?_⟩
    by_cases hα0 : α = 0
    · have ⟨hb', hg'⟩ := hno_zneg a₂ a₃ a₁ β γ α (by linarith) (by rw [hpt]; abel) hα0
      exact Or.inl (Or.inl ⟨by linarith, hb'.le, hg'.le⟩)
    · by_cases hβ0 : β = 0
      · have ⟨ha', hg'⟩ := hno_zneg a₁ a₃ a₂ α γ β (by linarith) (by rw [hpt]; abel) hβ0
        exact Or.inl (Or.inl ⟨ha'.le, by linarith, hg'.le⟩)
      · by_cases hγ0 : γ = 0
        · have ⟨ha', hb'⟩ := hno_zneg a₁ a₂ a₃ α β γ hs hpt hγ0
          exact Or.inl (Or.inl ⟨ha'.le, hb'.le, by linarith⟩)
        · rcases lt_or_gt_of_ne hα0 with ha_n | ha_p <;>
            rcases lt_or_gt_of_ne hβ0 with hb_n | hb_p <;>
            rcases lt_or_gt_of_ne hγ0 with hg_n | hg_p
          · linarith
          · exact Or.inr (Or.inr (Or.inr ⟨hg_p, ha_n, hb_n⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨hb_p, ha_n, hg_n⟩))
          · exact Or.inl (Or.inr (Or.inl ⟨ha_n, hb_p, hg_p⟩))
          · exact Or.inr (Or.inl ⟨ha_p, hb_n, hg_n⟩)
          · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨hb_n, ha_p, hg_p⟩)))
          · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨hg_n, ha_p, hb_p⟩)))
          · exact Or.inl (Or.inl ⟨ha_p.le, hb_p.le, hg_p.le⟩)
  let inB1 : B → Prop := fun b =>
    ∃ α β γ : ℝ, α + β + γ = 1 ∧
      D.vertex (Sum.inr b) =
        α • D.vertex (Sum.inl a₁) + β • D.vertex (Sum.inl a₂) + γ • D.vertex (Sum.inl a₃) ∧
      ((0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ) ∨ (α < 0 ∧ 0 < β ∧ 0 < γ) ∨
       (β < 0 ∧ 0 < α ∧ 0 < γ) ∨ (γ < 0 ∧ 0 < α ∧ 0 < β))
  let inB2 : B → Prop := fun b =>
    ∃ α β γ : ℝ, α + β + γ = 1 ∧
      D.vertex (Sum.inr b) =
        α • D.vertex (Sum.inl a₁) + β • D.vertex (Sum.inl a₂) + γ • D.vertex (Sum.inl a₃) ∧
      ((0 < α ∧ β < 0 ∧ γ < 0) ∨ (0 < β ∧ α < 0 ∧ γ < 0) ∨ (0 < γ ∧ α < 0 ∧ β < 0))
  have hcover : ∀ b : B, inB1 b ∨ inB2 b := fun b => by
    obtain ⟨α, β, γ, hs, hpt, hcl | hcl⟩ := hb_coords b
    · exact Or.inl ⟨α, β, γ, hs, hpt, hcl⟩
    · exact Or.inr ⟨α, β, γ, hs, hpt, hcl⟩
  have hpair1 : ∀ {x y : B}, x ≠ y → inB1 x → inB1 y →
      ∃ (u₁ u₂ : A) (v₁ v₂ : B), u₁ ≠ u₂ ∧ v₁ ≠ v₂ ∧
        SegProperCrosses (D.vertex (Sum.inl u₁)) (D.vertex (Sum.inr v₁))
          (D.vertex (Sum.inl u₂)) (D.vertex (Sum.inr v₂)) := by
    rintro x y hxy ⟨α₁, β₁, γ₁, hs1, hx, h1⟩ ⟨α₂, β₂, γ₂, hs2, hy, h2⟩
    rcases h1 with ⟨ha1, hb1, hg1⟩ | ⟨ha1, hb1, hg1⟩ | ⟨hb1, ha1, hg1⟩ | ⟨hg1, ha1, hb1⟩ <;>
      rcases h2 with ⟨ha2, hb2, hg2⟩ | ⟨ha2, hb2, hg2⟩ | ⟨hb2, ha2, hg2⟩ | ⟨hg2, ha2, hb2⟩
    · exact k33_tri_tri D ha12 ha13 ha23 hxy ha1 hb1 hg1 hs1 ha2 hb2 hg2 hs2 hx hy
    · exact k33_tri_A D ha12 ha13 hxy ha1 hb1 hg1 hs1 ha2 hb2 hg2 hs2 hx hy
    · exact k33_tri_A D ha12.symm ha23 hxy hb1 ha1 hg1 (by linarith) hb2 ha2 hg2 (by linarith)
        (by rw [hx]; abel) (by rw [hy]; abel)
    · exact k33_tri_A D ha13.symm ha23.symm hxy hg1 ha1 hb1 (by linarith) hg2 ha2 hb2 (by linarith)
        (by rw [hx]; abel) (by rw [hy]; abel)
    · exact k33_tri_A D ha12 ha13 hxy.symm ha2 hb2 hg2 hs2 ha1 hb1 hg1 hs1 hy hx
    · exact k33_A_same D ha12 ha13 ha23 hxy ha1 hb1 hg1 hs1 ha2 hb2 hg2 hs2 hx hy
    · exact k33_A_diff D ha12 hxy ha1 hb1 hg1 hs1 ha2 hb2 hg2 hs2 hx hy
    · exact k33_A_diff D ha13 hxy ha1 hg1 hb1 (by linarith) ha2 hg2 hb2 (by linarith)
        (by rw [hx]; abel) (by rw [hy]; abel)
    · exact k33_tri_A D ha12.symm ha23 hxy.symm hb2 ha2 hg2 (by linarith) hb1 ha1 hg1 (by linarith)
        (by rw [hy]; abel) (by rw [hx]; abel)
    · exact k33_A_diff D ha12 hxy.symm ha2 hb2 hg2 hs2 ha1 hb1 hg1 hs1 hy hx
    · exact k33_A_same D ha12.symm ha23 ha13 hxy hb1 ha1 hg1 (by linarith) hb2 ha2 hg2 (by linarith)
        (by rw [hx]; abel) (by rw [hy]; abel)
    · exact k33_A_diff D ha23 hxy hb1 hg1 ha1 (by linarith) hb2 hg2 ha2 (by linarith)
        (by rw [hx]; abel) (by rw [hy]; abel)
    · exact k33_tri_A D ha13.symm ha23.symm hxy.symm hg2 ha2 hb2 (by linarith) hg1 ha1 hb1
        (by linarith) (by rw [hy]; abel) (by rw [hx]; abel)
    · exact k33_A_diff D ha13 hxy.symm ha2 hg2 hb2 (by linarith) ha1 hg1 hb1 (by linarith)
        (by rw [hy]; abel) (by rw [hx]; abel)
    · exact k33_A_diff D ha23 hxy.symm hb2 hg2 ha2 (by linarith) hb1 hg1 ha1 (by linarith)
        (by rw [hy]; abel) (by rw [hx]; abel)
    · exact k33_A_same D ha13.symm ha23.symm ha12 hxy hg1 ha1 hb1 (by linarith) hg2 ha2 hb2
        (by linarith) (by rw [hx]; abel) (by rw [hy]; abel)
  have hpair2 : ∀ {x y : B}, x ≠ y → inB2 x → inB2 y →
      ∃ (u₁ u₂ : A) (v₁ v₂ : B), u₁ ≠ u₂ ∧ v₁ ≠ v₂ ∧
        SegProperCrosses (D.vertex (Sum.inl u₁)) (D.vertex (Sum.inr v₁))
          (D.vertex (Sum.inl u₂)) (D.vertex (Sum.inr v₂)) := by
    rintro x y hxy ⟨α₁, β₁, γ₁, hs1, hx, h1⟩ ⟨α₂, β₂, γ₂, hs2, hy, h2⟩
    rcases h1 with ⟨ha1, hb1, hg1⟩ | ⟨hb1, ha1, hg1⟩ | ⟨hg1, ha1, hb1⟩ <;>
      rcases h2 with ⟨ha2, hb2, hg2⟩ | ⟨hb2, ha2, hg2⟩ | ⟨hg2, ha2, hb2⟩
    · exact k33_B_same D ha12 ha13 ha23 hxy ha1 hb1 hg1 hs1 ha2 hb2 hg2 hs2 hx hy
    · exact k33_B_diff D ha12 hxy ha1 hb1 hg1 hs1 ha2 hb2 hg2 hs2 hx hy
    · exact k33_B_diff D ha13 hxy ha1 hg1 hb1 (by linarith) ha2 hg2 hb2 (by linarith)
        (by rw [hx]; abel) (by rw [hy]; abel)
    · exact k33_B_diff D ha12 hxy.symm ha2 hb2 hg2 hs2 ha1 hb1 hg1 hs1 hy hx
    · exact k33_B_same D ha12.symm ha23 ha13 hxy hb1 ha1 hg1 (by linarith) hb2 ha2 hg2 (by linarith)
        (by rw [hx]; abel) (by rw [hy]; abel)
    · exact k33_B_diff D ha23 hxy hb1 hg1 ha1 (by linarith) hb2 hg2 ha2 (by linarith)
        (by rw [hx]; abel) (by rw [hy]; abel)
    · exact k33_B_diff D ha13 hxy.symm ha2 hg2 hb2 (by linarith) ha1 hg1 hb1 (by linarith)
        (by rw [hy]; abel) (by rw [hx]; abel)
    · exact k33_B_diff D ha23 hxy.symm hb2 hg2 ha2 (by linarith) hb1 hg1 ha1 (by linarith)
        (by rw [hy]; abel) (by rw [hx]; abel)
    · exact k33_B_same D ha13.symm ha23.symm ha12 hxy hg1 ha1 hb1 (by linarith) hg2 ha2 hb2
        (by linarith) (by rw [hx]; abel) (by rw [hy]; abel)
  rcases hcover b₁ with h1 | h1 <;> rcases hcover b₂ with h2 | h2 <;> rcases hcover b₃ with h3 | h3
  · exact hpair1 hb12 h1 h2
  · exact hpair1 hb12 h1 h2
  · exact hpair1 hb13 h1 h3
  · exact hpair2 hb23 h2 h3
  · exact hpair1 hb23 h2 h3
  · exact hpair2 hb13 h1 h3
  · exact hpair2 hb12 h1 h2
  · exact hpair2 hb12 h1 h2

end Papers.arxiv_2308_10600
