module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Talat Nazir, Sergei Silvestrov, "Unique
   common fixed points of four generalized contractive mappings in ordered partial metric
   spaces", arXiv:2308.02523 (v1), https://arxiv.org/abs/2308.02523. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_02523.FractalIFS

import Mathlib.Tactic

/-!
# Counterexample to Unbounded Partial Hutchinson Contractions (`NaSeTheorem4.7`)

This module proves `Papers.arxiv_2308_02523.theorem4_7_unbounded_counterexample` under standard
Lean axioms, demonstrating that `NaSeTheorem4.7` (`main.tex` L1125–1155) fails without a
bounded-orbit hypothesis even when $(X, p)$ is a complete partial metric space, every constituent
map $f_i$ is $p^S$-continuous and satisfies Definition 4.5 (`IsGenPsiPhiContraction`), and the
Hutchinson operator $T = \mathcal{H}_f$ (`Dynamics.hutchinsonOp`) satisfies contraction (1.17) on
all nonempty $p^S$-compact subsets of $X$.
-/

public section

open Filter Set Metric PaperLib PaperLib.Metric TopologicalSpace
open scoped Topology

namespace Papers.arxiv_2308_02523

section Theorem47Counterexample

private structure CexPt where
  i : ℤ
  b : Bool

private lemma CexPt.ext' {x y : CexPt} (hi : x.i = y.i) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp only at hi hb; subst hi hb; rfl

private noncomputable def cexK : Bool → Bool → ℝ
  | false, false => 4
  | true, true => 6
  | false, true => 13 / 2
  | true, false => 13 / 2

private noncomputable def cexG : ℕ → ℝ
  | 0 => 0
  | h + 1 => 3 * ((h : ℝ) + 1) + 1 / (2 * ((h : ℝ) + 2))

private lemma cexG_eq {h : ℕ} (hh : 1 ≤ h) :
    cexG h = 3 * (h : ℝ) + 1 / (2 * ((h : ℝ) + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  dsimp [cexG]; push_cast; ring_nf

private lemma cexG_nonneg (h : ℕ) : 0 ≤ cexG h := by
  cases h with
  | zero => simp [cexG]
  | succ m => dsimp [cexG]; positivity

private lemma cexG_mono : Monotone cexG := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  cases n with
  | zero => simp [cexG]; norm_num
  | succ m =>
    dsimp [cexG]; push_cast
    have h1 : (0 : ℝ) < 2 * ((m : ℝ) + 2) := by positivity
    have h3 : 1 / (2 * ((m : ℝ) + 2)) ≤ 1 / 4 := by
      rw [one_div_le_one_div h1 (by norm_num : (0 : ℝ) < 4)]; linarith
    have h4 : (0 : ℝ) < 1 / (2 * ((m : ℝ) + 1 + 2)) := by positivity
    linarith

private lemma cexG_subadd (a b : ℕ) : cexG (a + b) ≤ cexG a + cexG b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [cexG]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [cexG]
  rw [cexG_eq (by omega), cexG_eq ha, cexG_eq hb]
  have h1 : (0 : ℝ) < 2 * ((a : ℝ) + 1) := by positivity
  have hle : 1 / (2 * (((a + b : ℕ) : ℝ) + 1)) ≤ 1 / (2 * ((a : ℝ) + 1)) :=
    one_div_le_one_div_of_le h1 (by push_cast; linarith)
  have hpos : (0 : ℝ) < 1 / (2 * ((b : ℝ) + 1)) := by positivity
  push_cast at hle ⊢; linarith

private lemma cexG_strict_convex {h r : ℕ} (hr : 1 ≤ r) (hrh : r < h) :
    cexG h + 1 / (2 * ((h : ℝ) + 1) ^ 3) ≤ (cexG (h - r) + cexG (h + r)) / 2 := by
  rw [cexG_eq (by omega : 1 ≤ h), cexG_eq (by omega : 1 ≤ h - r), cexG_eq (by omega : 1 ≤ h + r)]
  have hsub : ((h - r : ℕ) : ℝ) = (h : ℝ) - (r : ℝ) := Nat.cast_sub hrh.le
  rw [hsub]; push_cast
  set H : ℝ := (h : ℝ) + 1
  set R : ℝ := (r : ℝ)
  have hR1 : (1 : ℝ) ≤ R := Nat.one_le_cast.mpr hr
  have hrh_r : R < (h : ℝ) := Nat.cast_lt.mpr hrh
  have hHmR : 0 < H - R := by dsimp [H]; linarith
  have hHpR : 0 < H + R := by dsimp [H]; linarith
  have hH : 0 < H := by dsimp [H]; linarith
  have hH2R2 : 0 < H ^ 2 - R ^ 2 := by nlinarith [mul_pos hHmR hHpR]
  have hdiff :
      (3 * ((h : ℝ) - R) + 1 / (2 * ((h : ℝ) - R + 1)) +
        (3 * ((h : ℝ) + R) + 1 / (2 * ((h : ℝ) + R + 1)))) / 2 -
        (3 * (h : ℝ) + 1 / (2 * H)) =
      R ^ 2 / (2 * H * (H ^ 2 - R ^ 2)) := by
    have he1 : (h : ℝ) - R + 1 = H - R := by dsimp [H]; ring
    have he2 : (h : ℝ) + R + 1 = H + R := by dsimp [H]; ring
    rw [he1, he2]
    have hH2ne : H ^ 2 - R ^ 2 ≠ 0 := hH2R2.ne'
    field_simp; ring
  have hbound : 1 / (2 * H ^ 3) ≤ R ^ 2 / (2 * H * (H ^ 2 - R ^ 2)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 1 ≤ R ^ 2 := by nlinarith
    have h2 : H ^ 2 - R ^ 2 ≤ H ^ 2 := by nlinarith
    have h3 : H ^ 2 ≤ R ^ 2 * H ^ 2 := by nlinarith [sq_nonneg H]
    nlinarith [mul_pos (by norm_num : (0 : ℝ) < 2) hH]
  linarith

private noncomputable def cexP (x y : CexPt) : ℝ :=
  if x.i = y.i ∧ x.b = false ∧ y.b = false then 0
  else cexK x.b y.b + cexG (x.i - y.i).natAbs

private lemma cexP_self (x : CexPt) : cexP x x = if x.b then 6 else 0 := by
  cases hb : x.b <;> simp [cexP, cexK, cexG, hb]

private lemma cexP_eq_add {x y : CexPt} (h : ¬ (x.i = y.i ∧ x.b = false ∧ y.b = false)) :
    cexP x y = cexK x.b y.b + cexG (x.i - y.i).natAbs := by
  dsimp [cexP]; exact ite_eq_right_iff.mpr fun hc ↦ (h hc).elim

private lemma cexP_ge_of_ne_fst {x y : CexPt} (h : x.i ≠ y.i) :
    4 + cexG (x.i - y.i).natAbs ≤ cexP x y := by
  rw [cexP_eq_add (fun hc ↦ h hc.1)]
  cases x.b <;> cases y.b <;> simp [cexK] <;> norm_num

private lemma cexP_ge_six_of_true {x y : CexPt} (hx : x.b = true) : 6 ≤ cexP x y := by
  rw [cexP_eq_add (by simp [hx])]
  have hg := cexG_nonneg (x.i - y.i).natAbs
  cases y.b <;> simp [hx, cexK] <;> linarith

private lemma cexP_nonneg (x y : CexPt) : 0 ≤ cexP x y := by
  dsimp [cexP]; split_ifs
  · exact le_rfl
  · have := cexG_nonneg (x.i - y.i).natAbs
    cases x.b <;> cases y.b <;> simp [cexK] <;> linarith

private lemma cexP_self_le (x y : CexPt) : cexP x x ≤ cexP x y := by
  rw [cexP_self]
  by_cases h0 : x.i = y.i ∧ x.b = false ∧ y.b = false
  · rw [cexP, ite_eq_left_iff.mpr fun hc ↦ (hc h0).elim, h0.2.1]; simp
  · rw [cexP_eq_add h0]
    have := cexG_nonneg (x.i - y.i).natAbs
    cases hx : x.b <;> cases hy : y.b <;> simp [cexK] <;> linarith

private lemma isPartialMetric_cexP : IsPartialMetric cexP := by
  refine ⟨cexP_nonneg, fun x y ↦ ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ ↦ ?_⟩,
    cexP_self_le, fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · by_contra hne
    have hxy : x.i ≠ y.i ∨ x.b ≠ y.b := by
      by_contra h; push Not at h; exact hne (CexPt.ext' h.1 h.2)
    rw [cexP_self x] at h1
    rw [cexP_self y] at h1 h2
    rcases hxy with h1ne | h2ne
    · have hge := cexP_ge_of_ne_fst h1ne
      have hg1 : cexG 1 ≤ cexG (x.i - y.i).natAbs := cexG_mono (by omega)
      have hg1v : cexG 1 = 3 + 1 / 4 := by norm_num [cexG]
      cases hx : x.b <;> cases hy : y.b <;> simp [hx, hy] at h1 h2 <;> linarith
    · rw [cexP_eq_add (by intro hc; exact h2ne (hc.2.1.trans hc.2.2.symm))] at h2
      cases hx : x.b <;> cases hy : y.b <;> simp [hx, hy, cexK] at h1 h2 h2ne
  · dsimp [cexP]
    have h1 : (x.i = y.i ∧ x.b = false ∧ y.b = false) ↔
        (y.i = x.i ∧ y.b = false ∧ x.b = false) := by tauto
    rw [if_congr h1 rfl rfl]; split_ifs
    · rfl
    · have hk : cexK x.b y.b = cexK y.b x.b := by cases x.b <;> cases y.b <;> rfl
      have ha : (x.i - y.i).natAbs = (y.i - x.i).natAbs := by
        rw [← Int.natAbs_neg, neg_sub]
      rw [hk, ha]
  · by_cases hxz : x.i = z.i ∧ x.b = false ∧ z.b = false
    · rw [cexP, ite_eq_left_iff.mpr fun hc ↦ (hc hxz).elim]
      linarith [cexP_self_le y z, cexP_nonneg x y]
    · by_cases hxy : x.i = y.i ∧ x.b = false ∧ y.b = false
      · have hxeq : x = y := CexPt.ext' hxy.1 (hxy.2.1.trans hxy.2.2.symm)
        subst hxeq; rw [cexP_self]; simp [hxy.2.1]
      · by_cases hyz : y.i = z.i ∧ y.b = false ∧ z.b = false
        · have hyeq : y = z := CexPt.ext' hyz.1 (hyz.2.1.trans hyz.2.2.symm)
          subst hyeq; rw [cexP_self]; simp [hyz.2.1]
        · rw [cexP_eq_add hxz, cexP_eq_add hxy, cexP_eq_add hyz, cexP_self]
          have htri : (x.i - z.i).natAbs ≤ (x.i - y.i).natAbs + (y.i - z.i).natAbs := by omega
          have hg := (cexG_mono htri).trans (cexG_subadd _ _)
          cases x.b <;> cases y.b <;> cases z.b <;> simp [cexK] <;> linarith

private lemma partialSymmDist_cexP_ge_one {x y : CexPt} (h : x ≠ y) :
    1 ≤ partialSymmDist cexP x y := by
  rw [partialSymmDist_apply, cexP_self x, cexP_self y]
  have hnot0 : ¬ (x.i = y.i ∧ x.b = false ∧ y.b = false) := fun hc ↦
    h (CexPt.ext' hc.1 (hc.2.1.trans hc.2.2.symm))
  rw [cexP_eq_add hnot0]
  by_cases h1 : x.i = y.i
  · have h2 : x.b ≠ y.b := fun hb ↦ h (CexPt.ext' h1 hb)
    have hg := cexG_nonneg (x.i - y.i).natAbs
    cases hx : x.b <;> cases hy : y.b <;> simp [hx, hy, cexK] at h2 ⊢ <;> linarith
  · have hg1 : cexG 1 ≤ cexG (x.i - y.i).natAbs := cexG_mono (by omega)
    have hg1v : cexG 1 = 3 + 1 / 4 := by norm_num [cexG]
    cases x.b <;> cases y.b <;> simp [cexK] <;> linarith

private lemma discreteTopology_cexP :
    @DiscreteTopology CexPt
      isPartialMetric_cexP.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace := by
  let _ : MetricSpace CexPt := isPartialMetric_cexP.partialSymmMetricSpace
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  have hball : Metric.ball x 1 = {x} := by
    ext y; simp only [Metric.mem_ball, mem_singleton_iff]
    refine ⟨fun hy ↦ ?_, fun hy ↦ by subst hy; simp⟩
    by_contra hne
    rw [isPartialMetric_cexP.partialSymmMetricSpace_dist] at hy
    linarith [partialSymmDist_cexP_ge_one hne]
  exact hball ▸ Metric.isOpen_ball

private lemma isMetricLikeComplete_cexP : IsMetricLikeComplete cexP := by
  rw [isPartialMetric_cexP.isMetricLikeComplete_iff_completeSpace_partialSymm]
  let _ : MetricSpace CexPt := isPartialMetric_cexP.partialSymmMetricSpace
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu 1 zero_lt_one
  refine ⟨u N, tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_⟩
  by_contra hne
  have hlt := hN n hn N le_rfl
  rw [isPartialMetric_cexP.partialSymmMetricSpace_dist] at hlt
  linarith [partialSymmDist_cexP_ge_one hne]

private noncomputable def cexPhi (t : ℝ) : ℝ := t / (1000 * (1 + t ^ 4))

private lemma isDoricPhi_cexPhi : IsDoricPhi cexPhi := by
  rw [isDoricPhi_iff]
  refine ⟨fun t ht ↦ div_nonneg ht (by positivity), ?_, fun t _ ↦ ?_⟩
  · refine (ContinuousOn.div continuousOn_id
      (continuous_const.mul (continuous_const.add (continuous_pow 4))).continuousOn
      fun t _ ↦ by
        have hpos : (0 : ℝ) < 1000 * (1 + t ^ 4) := by positivity
        exact hpos.ne').lowerSemicontinuousOn
  · dsimp [cexPhi]
    rw [div_eq_zero_iff]
    have hpos : (0 : ℝ) < 1000 * (1 + t ^ 4) := by positivity
    exact ⟨fun h ↦ h.elim id (fun h0 ↦ (hpos.ne' h0).elim), fun h ↦ Or.inl h⟩

private lemma cexPhi_le_const {t : ℝ} (_ht : 0 ≤ t) : cexPhi t ≤ 1 / 1000 := by
  dsimp [cexPhi]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [sq_nonneg (t - 1), sq_nonneg (t ^ 2 - 1)]

private lemma cexPhi_le_inv_cube {t : ℝ} (ht : 0 < t) : cexPhi t ≤ 1 / (1000 * t ^ 3) := by
  dsimp [cexPhi]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_pos ht 4]

private def cexF : Fin 6 → CexPt → CexPt
  | 0, x => ⟨x.i - 2, false⟩
  | 1, x => ⟨x.i + 2, false⟩
  | 2, x => ⟨x.i - 1, false⟩
  | 3, x => ⟨x.i + 1, false⟩
  | 4, x => ⟨x.i - 1, true⟩
  | 5, x => ⟨x.i + 1, true⟩

private lemma shift_isGenPsiPhiContraction (s : ℤ) (hs1 : 1 ≤ s.natAbs) (hs2 : s.natAbs ≤ 2)
    (b : Bool) : IsGenPsiPhiContraction cexP id cexPhi (fun x : CexPt ↦ ⟨x.i + s, b⟩) := by
  intro x y
  set f : CexPt → CexPt := fun z ↦ ⟨z.i + s, b⟩
  set M := genPsiPhiContractionMax cexP f x y
  have hM_nn : 0 ≤ M := le_max_of_le_left (isPartialMetric_cexP.nonneg x y)
  have hphi_le : cexPhi M ≤ 1 / 1000 := cexPhi_le_const hM_nn
  simp only [id_eq]
  set h := (x.i - y.i).natAbs
  set r := s.natAbs
  by_cases hh0 : h = 0
  · have hxy : x.i = y.i := by omega
    have hlhs : cexP (f x) (f y) ≤ 6 := by
      have : f x = f y := CexPt.ext' (by dsimp [f]; omega) rfl
      rw [this, cexP_self]; dsimp [f]; cases b <;> norm_num
    have hfx_x : 7 + 1 / 4 ≤ cexP (f x) x := by
      have hne : (f x).i ≠ x.i := by dsimp [f]; omega
      have hge := cexP_ge_of_ne_fst hne
      have habs : 1 ≤ ((f x).i - x.i).natAbs := by dsimp [f]; omega
      have hg1 : cexG 1 ≤ cexG ((f x).i - x.i).natAbs := cexG_mono habs
      have hg1v : cexG 1 = 3 + 1 / 4 := by norm_num [cexG]
      linarith
    have hM_ge : cexP (f x) x ≤ M := le_max_of_le_right (le_max_left _ _)
    linarith
  · have hh1 : 1 ≤ h := by omega
    have hne_f : (f x).i ≠ (f y).i := by dsimp [f]; omega
    have habs_f : ((f x).i - (f y).i).natAbs = h := by dsimp [f, h]; congr 1; ring
    have hlhs : cexP (f x) (f y) = cexK b b + cexG h := by
      rw [cexP_eq_add (fun hc ↦ hne_f hc.1), habs_f]
    by_cases hhr : h ≤ r
    · have hf2_eq : f^[2] y = ⟨y.i + s + s, b⟩ := rfl
      have hne2 : (f^[2] y).i ≠ y.i := by rw [hf2_eq]; dsimp; omega
      have habs2 : ((f^[2] y).i - y.i).natAbs = 2 * r := by rw [hf2_eq]; dsimp [r]; omega
      have hf2y : 4 + cexG (2 * r) ≤ cexP (f^[2] y) y := by
        have h := cexP_ge_of_ne_fst hne2; rwa [habs2] at h
      have hM_ge : cexP (f^[2] y) y ≤ M :=
        le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
          (le_max_left _ _))))
      have hkb : cexK b b ≤ 6 := by cases b <;> norm_num [cexK]
      have hgap : cexK b b + cexG h + 1 / 2 ≤ 4 + cexG (2 * r) := by
        have hg_le : cexG h ≤ cexG r := cexG_mono hhr
        have hr_cases : r = 1 ∨ r = 2 := by omega
        rcases hr_cases with hr1 | hr2
        · rw [hr1] at hg_le ⊢
          have hg1v : cexG 1 = 3 + 1 / 4 := by norm_num [cexG]
          have hg2v : cexG 2 = 6 + 1 / 6 := by norm_num [cexG]
          linarith
        · rw [hr2] at hg_le ⊢
          have hg2v : cexG 2 = 6 + 1 / 6 := by norm_num [cexG]
          have hg4v : cexG 4 = 12 + 1 / 10 := by norm_num [cexG]
          linarith
      linarith
    · have hrh : r < h := by omega
      have hne_xy : (f x).i ≠ y.i := by dsimp [f]; omega
      have hne_yx : (f y).i ≠ x.i := by dsimp [f]; omega
      have hk1 : cexK b b ≤ cexK b y.b := by cases b <;> cases y.b <;> norm_num [cexK]
      have hk2 : cexK b b ≤ cexK b x.b := by cases b <;> cases x.b <;> norm_num [cexK]
      have hpxy : cexK b b + cexG ((x.i - y.i + s).natAbs) ≤ cexP (f x) y := by
        rw [cexP_eq_add (fun hc ↦ hne_xy hc.1)]; dsimp [f]
        have : x.i + s - y.i = x.i - y.i + s := by ring
        rw [this]; linarith
      have hpyx : cexK b b + cexG ((x.i - y.i - s).natAbs) ≤ cexP (f y) x := by
        rw [cexP_eq_add (fun hc ↦ hne_yx hc.1)]; dsimp [f]
        have : (y.i + s - x.i).natAbs = (x.i - y.i - s).natAbs := by
          rw [← Int.natAbs_neg]; congr 1; ring
        rw [this]; linarith
      have hpair :
          cexG (h - r) + cexG (h + r) =
            cexG (x.i - y.i + s).natAbs + cexG (x.i - y.i - s).natAbs := by
        have hcases :
            ((x.i - y.i + s).natAbs = h - r ∧ (x.i - y.i - s).natAbs = h + r) ∨
            ((x.i - y.i + s).natAbs = h + r ∧ (x.i - y.i - s).natAbs = h - r) := by
          dsimp [h, r]; omega
        rcases hcases with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rw [e1, e2]
        · rw [e1, e2]; ring
      have hconv := cexG_strict_convex (h := h) (r := r) hs1 hrh
      have havg_le : (cexP (f x) y + cexP (f y) x) / 2 ≤ M :=
        le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
          (le_max_of_le_right (le_max_right _ _)))))
      have hM_ge_conv : cexP (f x) (f y) + 1 / (2 * ((h : ℝ) + 1) ^ 3) ≤ M := by
        rw [hlhs]; linarith
      have hkb4 : 4 ≤ cexK b b := by cases b <;> norm_num [cexK]
      have hM_ge_3 : 3 * ((h : ℝ) + 1) ≤ M := by
        have hgh := cexG_eq hh1
        have hpos : (0 : ℝ) < 1 / (2 * ((h : ℝ) + 1)) := by positivity
        have hpos3 : (0 : ℝ) < 1 / (2 * ((h : ℝ) + 1) ^ 3) := by positivity
        linarith
      have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM_ge_3
      have hphi_small : cexPhi M ≤ 1 / (2 * ((h : ℝ) + 1) ^ 3) := by
        refine (cexPhi_le_inv_cube hM_pos).trans ?_
        rw [one_div_le_one_div (by positivity) (by positivity)]
        have hcube : (3 * ((h : ℝ) + 1)) ^ 3 ≤ M ^ 3 :=
          pow_le_pow_left₀ (by positivity) hM_ge_3 3
        nlinarith [pow_pos (by positivity : (0 : ℝ) < (h : ℝ) + 1) 3]
      linarith

private lemma cexF_isGenPsiPhiContraction (i : Fin 6) :
    IsGenPsiPhiContraction cexP id cexPhi (cexF i) := by
  match i with
  | 0 =>
    have h : cexF 0 = fun x : CexPt ↦ ⟨x.i + (-2), false⟩ := by
      funext x; exact CexPt.ext' (by simp [cexF]; omega) rfl
    rw [h]; exact shift_isGenPsiPhiContraction (-2) (by decide) (by decide) false
  | 1 => exact shift_isGenPsiPhiContraction 2 (by decide) (by decide) false
  | 2 =>
    have h : cexF 2 = fun x : CexPt ↦ ⟨x.i + (-1), false⟩ := by
      funext x; exact CexPt.ext' (by simp [cexF]; omega) rfl
    rw [h]; exact shift_isGenPsiPhiContraction (-1) (by decide) (by decide) false
  | 3 => exact shift_isGenPsiPhiContraction 1 (by decide) (by decide) false
  | 4 =>
    have h : cexF 4 = fun x : CexPt ↦ ⟨x.i + (-1), true⟩ := by
      funext x; exact CexPt.ext' (by simp [cexF]; omega) rfl
    rw [h]; exact shift_isGenPsiPhiContraction (-1) (by decide) (by decide) true
  | 5 => exact shift_isGenPsiPhiContraction 1 (by decide) (by decide) true

private lemma cex_mem_T_iff
    (hf_cont : ∀ i, @Continuous CexPt CexPt
      isPartialMetric_cexP.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
      isPartialMetric_cexP.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace (cexF i))
    (A : @NonemptyCompacts CexPt
      isPartialMetric_cexP.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace)
    (z : CexPt) :
    let τ := isPartialMetric_cexP.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
    z ∈ (@Dynamics.hutchinsonOp (Fin 6) CexPt τ _ _ cexF hf_cont A : Set CexPt) ↔
      ∃ a ∈ (A : Set CexPt),
        (z.b = false ∧ (z.i = a.i - 2 ∨ z.i = a.i + 2 ∨ z.i = a.i - 1 ∨ z.i = a.i + 1)) ∨
        (z.b = true ∧ (z.i = a.i - 1 ∨ z.i = a.i + 1)) := by
  let _ : MetricSpace CexPt := isPartialMetric_cexP.partialSymmMetricSpace
  dsimp only
  rw [Dynamics.coe_hutchinsonOp, mem_iUnion]
  constructor
  · rintro ⟨i, a, ha, rfl⟩
    refine ⟨a, ha, ?_⟩
    fin_cases i <;> simp [cexF]
  · rintro ⟨a, ha, ⟨hz2, h1 | h1 | h1 | h1⟩ | ⟨hz2, h1 | h1⟩⟩
    · exact ⟨0, a, ha, CexPt.ext' h1.symm hz2.symm⟩
    · exact ⟨1, a, ha, CexPt.ext' h1.symm hz2.symm⟩
    · exact ⟨2, a, ha, CexPt.ext' h1.symm hz2.symm⟩
    · exact ⟨3, a, ha, CexPt.ext' h1.symm hz2.symm⟩
    · exact ⟨4, a, ha, CexPt.ext' h1.symm hz2.symm⟩
    · exact ⟨5, a, ha, CexPt.ext' h1.symm hz2.symm⟩

private lemma cex_hausdorff_ge_of_pt {A B : Set CexPt} (hBne : B.Nonempty)
    (hAfin : A.Finite) {a : CexPt} (ha : a ∈ A) {c : ℝ}
    (hc : ∀ b ∈ B, c ≤ cexP a b) : c ≤ partialHausdorffDist cexP A B := by
  have hp := isPartialMetric_cexP
  have hpt : c ≤ partialPtSetDist cexP a B := (hp.le_partialPtSetDist_iff hBne).mpr hc
  rw [partialHausdorffDist_apply]
  refine le_max_of_le_left ?_
  rw [partialExcess_apply]
  exact hpt.trans (le_csSup (hAfin.image _).bddAbove ⟨a, ha, rfl⟩)

private lemma cex_exists_max_fst
    (A : @NonemptyCompacts CexPt
      isPartialMetric_cexP.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace) :
    ∃ a ∈ (A : Set CexPt), ∀ x ∈ (A : Set CexPt), x.i ≤ a.i := by
  let _ : MetricSpace CexPt := isPartialMetric_cexP.partialSymmMetricSpace
  let _ : DiscreteTopology CexPt := discreteTopology_cexP
  have hfin : (A : Set CexPt).Finite := A.isCompact.finite_of_discrete
  obtain ⟨a, ha, hmax⟩ := hfin.toFinset.exists_max_image CexPt.i (by
    obtain ⟨x, hx⟩ := A.nonempty; exact ⟨x, hfin.mem_toFinset.mpr hx⟩)
  exact ⟨a, hfin.mem_toFinset.mp ha, fun x hx ↦ hmax x (hfin.mem_toFinset.mpr hx)⟩

private lemma cex_exists_min_natAbs
    (B : @NonemptyCompacts CexPt
      isPartialMetric_cexP.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace)
    (x : ℤ) :
    ∃ b ∈ (B : Set CexPt), ∀ y ∈ (B : Set CexPt), (x - b.i).natAbs ≤ (x - y.i).natAbs := by
  let _ : MetricSpace CexPt := isPartialMetric_cexP.partialSymmMetricSpace
  let _ : DiscreteTopology CexPt := discreteTopology_cexP
  have hfin : (B : Set CexPt).Finite := B.isCompact.finite_of_discrete
  obtain ⟨b, hb, hmin⟩ := hfin.toFinset.exists_min_image (fun y : CexPt ↦ (x - y.i).natAbs) (by
    obtain ⟨y, hy⟩ := B.nonempty; exact ⟨y, hfin.mem_toFinset.mpr hy⟩)
  exact ⟨b, hfin.mem_toFinset.mp hb, fun y hy ↦ hmin y (hfin.mem_toFinset.mpr hy)⟩

private lemma cex_hutchinsonMax_ge
    (hf_cont : ∀ i, @Continuous CexPt CexPt
      isPartialMetric_cexP.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
      isPartialMetric_cexP.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace (cexF i))
    (A B : @NonemptyCompacts CexPt
      isPartialMetric_cexP.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace) :
    let τ := isPartialMetric_cexP.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
    let T := @Dynamics.hutchinsonOp (Fin 6) CexPt τ _ _ cexF hf_cont
    11 + 1 / 20 ≤ @hutchinsonMax CexPt τ cexP T A B := by
  let _ : MetricSpace CexPt := isPartialMetric_cexP.partialSymmMetricSpace
  let _ : DiscreteTopology CexPt := discreteTopology_cexP
  intro τ T
  obtain ⟨aM, haM, haM_max⟩ := cex_exists_max_fst A
  obtain ⟨bM, hbM, hbM_max⟩ := cex_exists_max_fst B
  have hfin : ∀ U : NonemptyCompacts CexPt, (U : Set CexPt).Finite :=
    fun U ↦ U.isCompact.finite_of_discrete
  by_cases hcmp : bM.i ≤ aM.i + 1
  · have hmem1 : (⟨aM.i + 2, false⟩ : CexPt) ∈ (T A : Set CexPt) :=
      (cex_mem_T_iff hf_cont A _).mpr ⟨aM, haM, Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩⟩
    have hmem2 : (⟨aM.i + 4, false⟩ : CexPt) ∈ (T^[2] A : Set CexPt) := by
      change (⟨aM.i + 4, false⟩ : CexPt) ∈ (T (T A) : Set CexPt)
      exact (cex_mem_T_iff hf_cont (T A) _).mpr
        ⟨⟨aM.i + 2, false⟩, hmem1, Or.inl ⟨rfl, Or.inr (Or.inl (by ring))⟩⟩
    have hge : 13 ≤ partialHausdorffDist cexP (T^[2] A : Set CexPt) (B : Set CexPt) := by
      refine cex_hausdorff_ge_of_pt B.nonempty (hfin _) hmem2 fun y hy ↦ ?_
      have hy_le : y.i ≤ bM.i := hbM_max y hy
      have hne : aM.i + 4 ≠ y.i := by omega
      have hg3 : cexG 3 ≤ cexG (aM.i + 4 - y.i).natAbs := cexG_mono (by omega)
      have hg3v : cexG 3 = 9 + 1 / 8 := by norm_num [cexG]
      linarith [cexP_ge_of_ne_fst (x := ⟨aM.i + 4, false⟩) (y := y) hne]
    have hleM : partialHausdorffDist cexP (T^[2] A : Set CexPt) (B : Set CexPt) ≤
        hutchinsonMax cexP T A B :=
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_left _ _))))
    linarith
  · have hmemB : (⟨bM.i + 2, false⟩ : CexPt) ∈ (T B : Set CexPt) :=
      (cex_mem_T_iff hf_cont B _).mpr ⟨bM, hbM, Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩⟩
    have hATB : 16 + 1 / 10 ≤ partialHausdorffDist cexP (A : Set CexPt) (T B : Set CexPt) := by
      rw [isPartialMetric_cexP.partialHausdorffDist_symm]
      refine cex_hausdorff_ge_of_pt A.nonempty (hfin _) hmemB fun y hy ↦ ?_
      have hy_le : y.i ≤ aM.i := haM_max y hy
      have hne : bM.i + 2 ≠ y.i := by omega
      have hg4 : cexG 4 ≤ cexG (bM.i + 2 - y.i).natAbs := cexG_mono (by omega)
      have hg4v : cexG 4 = 12 + 1 / 10 := by norm_num [cexG]
      linarith [cexP_ge_of_ne_fst (x := ⟨bM.i + 2, false⟩) (y := y) hne]
    have hmemv : (⟨aM.i + 1, true⟩ : CexPt) ∈ (T A : Set CexPt) :=
      (cex_mem_T_iff hf_cont A _).mpr ⟨aM, haM, Or.inr ⟨rfl, Or.inr rfl⟩⟩
    have hBTA : 6 ≤ partialHausdorffDist cexP (B : Set CexPt) (T A : Set CexPt) := by
      rw [isPartialMetric_cexP.partialHausdorffDist_symm]
      exact cex_hausdorff_ge_of_pt B.nonempty (hfin _) hmemv fun _ _ ↦ cexP_ge_six_of_true rfl
    have hleM :
        (partialHausdorffDist cexP (A : Set CexPt) (T B : Set CexPt) +
          partialHausdorffDist cexP (B : Set CexPt) (T A : Set CexPt)) / 2 ≤
        hutchinsonMax cexP T A B :=
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_of_le_right (le_max_right _ _)))))
    linarith

private lemma cex_pt_dist_le
    (hf_cont : ∀ i, @Continuous CexPt CexPt
      isPartialMetric_cexP.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
      isPartialMetric_cexP.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace (cexF i))
    {A B : @NonemptyCompacts CexPt
      isPartialMetric_cexP.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace}
    {M : ℝ} (hM11 : 11 + 1 / 20 ≤ M)
    (hM_AB : partialHausdorffDist cexP (A : Set CexPt) (B : Set CexPt) ≤ M)
    (hM_avg : let τ := isPartialMetric_cexP.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
      let T := @Dynamics.hutchinsonOp (Fin 6) CexPt τ _ _ cexF hf_cont
      (partialHausdorffDist cexP (A : Set CexPt) (T B : Set CexPt) +
        partialHausdorffDist cexP (B : Set CexPt) (T A : Set CexPt)) / 2 ≤ M)
    {z : CexPt}
    (hz : let τ := isPartialMetric_cexP.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
      z ∈ (@Dynamics.hutchinsonOp (Fin 6) CexPt τ _ _ cexF hf_cont A : Set CexPt)) :
    let τ := isPartialMetric_cexP.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
    partialPtSetDist cexP z
      (@Dynamics.hutchinsonOp (Fin 6) CexPt τ _ _ cexF hf_cont B : Set CexPt) ≤
      M - cexPhi M := by
  let _ : MetricSpace CexPt := isPartialMetric_cexP.partialSymmMetricSpace
  let _ : DiscreteTopology CexPt := discreteTopology_cexP
  let T := Dynamics.hutchinsonOp cexF hf_cont
  have hfin : ∀ U : NonemptyCompacts CexPt, (U : Set CexPt).Finite :=
    fun U ↦ U.isCompact.finite_of_discrete
  have hphi_le : cexPhi M ≤ 1 / 1000 := cexPhi_le_const (by linarith)
  obtain ⟨a, haA, hza⟩ := (cex_mem_T_iff hf_cont A z).mp hz
  rcases hza with ⟨hz2, hza_u⟩ | ⟨hz2, hza_v⟩
  · -- Case 1: z = ⟨z.i, false⟩ is a u-point in T(A)
    obtain ⟨w, hwTB, hw_min⟩ := cex_exists_min_natAbs (T B) z.i
    set h := (z.i - w.i).natAbs
    have hw_u : (⟨w.i, false⟩ : CexPt) ∈ (T B : Set CexPt) := by
      obtain ⟨b, hbB, hwb⟩ := (cex_mem_T_iff hf_cont B w).mp hwTB
      exact (cex_mem_T_iff hf_cont B _).mpr
        ⟨b, hbB, Or.inl ⟨rfl, by rcases hwb with ⟨_, h⟩ | ⟨_, h⟩ <;> tauto⟩⟩
    have hpt_le : partialPtSetDist cexP z (T B : Set CexPt) ≤
        if h = 0 then 0 else 4 + cexG h := by
      refine (isPartialMetric_cexP.partialPtSetDist_le_of_mem z hw_u).trans ?_
      by_cases hh0 : h = 0
      · have heq : z.i = w.i := by dsimp [h] at hh0; omega
        rw [ite_eq_left_iff.mpr fun hc ↦ (hc hh0).elim, cexP,
          ite_eq_left_iff.mpr fun hc ↦ (hc ⟨heq, hz2, rfl⟩).elim]
      · rw [ite_eq_right_iff.mpr fun hc ↦ (hh0 hc).elim,
          cexP_eq_add (fun hc ↦ hh0 (by dsimp only at hc; dsimp [h]; omega)), hz2]; simp [cexK, h]
    by_cases hh2 : h ≤ 2
    · have hg2 : cexG 2 = 6 + 1 / 6 := by norm_num [cexG]
      have hbound : (if h = 0 then (0 : ℝ) else 4 + cexG h) ≤ 10 + 1 / 6 := by
        split_ifs
        · norm_num
        · linarith [cexG_mono hh2]
      linarith
    · have hh3 : 3 ≤ h := by omega
      have hpt_le' : partialPtSetDist cexP z (T B : Set CexPt) ≤ 4 + cexG h := by
        simpa [show h ≠ 0 by omega] using hpt_le
      have hBTA : 4 + cexG (h + 2) ≤
          partialHausdorffDist cexP (B : Set CexPt) (T A : Set CexPt) := by
        rw [isPartialMetric_cexP.partialHausdorffDist_symm]
        refine cex_hausdorff_ge_of_pt B.nonempty (hfin _) hz fun b hb ↦ ?_
        have hb_p2 : (⟨b.i + 2, false⟩ : CexPt) ∈ (T B : Set CexPt) :=
          (cex_mem_T_iff hf_cont B _).mpr ⟨b, hb, Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩⟩
        have hb_m2 : (⟨b.i - 2, false⟩ : CexPt) ∈ (T B : Set CexPt) :=
          (cex_mem_T_iff hf_cont B _).mpr ⟨b, hb, Or.inl ⟨rfl, Or.inl rfl⟩⟩
        have h1 : h ≤ (z.i - (b.i + 2)).natAbs := hw_min _ hb_p2
        have h2 : h ≤ (z.i - (b.i - 2)).natAbs := hw_min _ hb_m2
        have hdist : h + 2 ≤ (z.i - b.i).natAbs := by omega
        have hne : z.i ≠ b.i := by omega
        linarith [cexG_mono hdist, cexP_ge_of_ne_fst hne]
      have hATB : 4 + cexG (h - 2) ≤
          partialHausdorffDist cexP (A : Set CexPt) (T B : Set CexPt) := by
        refine cex_hausdorff_ge_of_pt (T B).nonempty (hfin _) haA fun y hy ↦ ?_
        have h1 : h ≤ (z.i - y.i).natAbs := hw_min y hy
        have hdist : h - 2 ≤ (a.i - y.i).natAbs := by
          rcases hza_u with e | e | e | e <;> omega
        have hne : a.i ≠ y.i := by omega
        linarith [cexG_mono hdist, cexP_ge_of_ne_fst hne]
      have hconv := cexG_strict_convex (h := h) (r := 2) (by omega) (by omega)
      have hM_ge : 4 + cexG h + 1 / (2 * ((h : ℝ) + 1) ^ 3) ≤ M := by linarith
      have hM_ge3 : 3 * ((h : ℝ) + 1) ≤ M := by
        have hgh := cexG_eq (by omega : 1 ≤ h)
        have hpos1 : (0 : ℝ) < 1 / (2 * ((h : ℝ) + 1)) := by positivity
        have hpos3 : (0 : ℝ) < 1 / (2 * ((h : ℝ) + 1) ^ 3) := by positivity
        linarith
      have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM_ge3
      have hphi_small : cexPhi M ≤ 1 / (2 * ((h : ℝ) + 1) ^ 3) := by
        refine (cexPhi_le_inv_cube hM_pos).trans ?_
        rw [one_div_le_one_div (by positivity) (by positivity)]
        have hcube : (3 * ((h : ℝ) + 1)) ^ 3 ≤ M ^ 3 :=
          pow_le_pow_left₀ (by positivity) hM_ge3 3
        nlinarith [pow_pos (by positivity : (0 : ℝ) < (h : ℝ) + 1) 3]
      linarith
  · -- Case 2: z = ⟨z.i, true⟩ is a v-point in T(A)
    obtain ⟨b, hbB, hb_min⟩ := cex_exists_min_natAbs B a.i
    set k := (a.i - b.i).natAbs
    by_cases hk2 : k ≤ 2
    · have hex : ∃ y ∈ (T B : Set CexPt), (z.i - y.i).natAbs ≤ 1 := by
        by_cases hle : z.i ≤ b.i - 1
        · refine ⟨⟨b.i - 2, false⟩,
            (cex_mem_T_iff hf_cont B _).mpr ⟨b, hbB, Or.inl ⟨rfl, Or.inl rfl⟩⟩, ?_⟩
          dsimp only; rcases hza_v with e | e <;> omega
        · by_cases heq : z.i = b.i
          · refine ⟨⟨b.i + 1, false⟩,
              (cex_mem_T_iff hf_cont B _).mpr
                ⟨b, hbB, Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr rfl))⟩⟩, ?_⟩
            dsimp only; omega
          · refine ⟨⟨b.i + 2, false⟩,
              (cex_mem_T_iff hf_cont B _).mpr ⟨b, hbB, Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩⟩, ?_⟩
            dsimp only; rcases hza_v with e | e <;> omega
      obtain ⟨y, hyTB, hy_dist⟩ := hex
      have hpt : partialPtSetDist cexP z (T B : Set CexPt) ≤ 13 / 2 + cexG 1 := by
        refine (isPartialMetric_cexP.partialPtSetDist_le_of_mem z hyTB).trans ?_
        rw [cexP_eq_add (by simp [hz2])]
        have hk_le : cexK z.b y.b ≤ 13 / 2 := by cases z.b <;> cases y.b <;> norm_num [cexK]
        linarith [cexG_mono hy_dist]
      have hg1v : cexG 1 = 3 + 1 / 4 := by norm_num [cexG]
      linarith
    · have hk3 : 3 ≤ k := by omega
      have hex : ∃ y ∈ (T B : Set CexPt), (z.i - y.i).natAbs ≤ k - 1 := by
        by_cases hge : b.i ≤ a.i
        · refine ⟨⟨b.i + 2, false⟩,
            (cex_mem_T_iff hf_cont B _).mpr ⟨b, hbB, Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩⟩, ?_⟩
          dsimp only; rcases hza_v with e | e <;> omega
        · refine ⟨⟨b.i - 2, false⟩,
            (cex_mem_T_iff hf_cont B _).mpr ⟨b, hbB, Or.inl ⟨rfl, Or.inl rfl⟩⟩, ?_⟩
          dsimp only; rcases hza_v with e | e <;> omega
      obtain ⟨y, hyTB, hy_dist⟩ := hex
      have hpt : partialPtSetDist cexP z (T B : Set CexPt) ≤ 13 / 2 + cexG (k - 1) := by
        refine (isPartialMetric_cexP.partialPtSetDist_le_of_mem z hyTB).trans ?_
        rw [cexP_eq_add (by simp [hz2])]
        have hk_le : cexK z.b y.b ≤ 13 / 2 := by cases z.b <;> cases y.b <;> norm_num [cexK]
        linarith [cexG_mono hy_dist]
      have hAB : 4 + cexG k ≤ partialHausdorffDist cexP (A : Set CexPt) (B : Set CexPt) := by
        refine cex_hausdorff_ge_of_pt B.nonempty (hfin _) haA fun w hw ↦ ?_
        have hkw : k ≤ (a.i - w.i).natAbs := hb_min w hw
        have hne : a.i ≠ w.i := by omega
        linarith [cexG_mono hkw, cexP_ge_of_ne_fst hne]
      have hgap : 13 / 2 + cexG (k - 1) + 1 / 4 ≤ 4 + cexG k := by
        rw [cexG_eq (by omega : 1 ≤ k - 1), cexG_eq (by omega : 1 ≤ k)]
        have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ k)
        rw [hsub]
        have hk_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
        have h1 : 1 / (2 * ((k : ℝ) - 1 + 1)) ≤ 1 / 6 := by
          rw [one_div_le_one_div (by linarith) (by norm_num)]; linarith
        have h2 : (0 : ℝ) < 1 / (2 * ((k : ℝ) + 1)) := by positivity
        linarith
      linarith

/-- **Counterexample to `NaSeTheorem4.7` (`main.tex` L1125–1155) without orbit boundedness**:
there exist a complete partial metric space $(X, p)$, a 6-map $p^S$-continuous generalized
$(\psi, \varphi)$-IFS $(X; f_0, \dots, f_5)$ (every $f_i$ satisfies Definition 4.5), and Dorić
control functions $(\psi, \varphi)$ such that the Hutchinson operator $T = \mathcal{H}_f$
satisfies contraction (1.17) on all nonempty $p^S$-compact subsets $A, B \in \mathcal{H}_p(X)$,
yet $T$ has no fixed point in $\mathcal{H}_p(X)$. -/
theorem theorem4_7_unbounded_counterexample :
    ∃ (X : Type) (_ : Nonempty X) (p : X → X → ℝ) (hp : IsPartialMetric p)
      (k : ℕ) (_ : NeZero k) (f : Fin k → X → X)
      (hf_cont : ∀ i, @Continuous X X
        hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
        hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace (f i))
      (ψ φ : ℝ → ℝ),
      IsMetricLikeComplete p ∧ IsDoricPsi ψ ∧ IsDoricPhi φ ∧
      (∀ i, IsGenPsiPhiContraction p ψ φ (f i)) ∧
      (let τ := hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
       let T := @Dynamics.hutchinsonOp (Fin k) X τ _ _ f hf_cont
       (∀ A B : @NonemptyCompacts X τ,
         ψ (partialHausdorffDist p (T A).carrier (T B).carrier) ≤
           ψ (@hutchinsonMax X τ p T A B) - φ (@hutchinsonMax X τ p T A B)) ∧
       ∀ U : @NonemptyCompacts X τ, T U ≠ U) := by
  let _ : MetricSpace CexPt := isPartialMetric_cexP.partialSymmMetricSpace
  let _ : DiscreteTopology CexPt := discreteTopology_cexP
  have hf_cont : ∀ i : Fin 6, @Continuous CexPt CexPt
      isPartialMetric_cexP.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
      isPartialMetric_cexP.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace (cexF i) :=
    fun _ ↦ continuous_of_discreteTopology
  refine ⟨CexPt, ⟨⟨0, false⟩⟩, cexP, isPartialMetric_cexP, 6, ⟨by decide⟩, cexF, hf_cont,
    id, cexPhi, isMetricLikeComplete_cexP, isDoricPsi_id, isDoricPhi_cexPhi,
    cexF_isGenPsiPhiContraction, ?_, ?_⟩
  · intro A B
    let T := Dynamics.hutchinsonOp cexF hf_cont
    set M := hutchinsonMax cexP T A B
    have hM11 : 11 + 1 / 20 ≤ M := cex_hutchinsonMax_ge hf_cont A B
    have hM_AB : partialHausdorffDist cexP (A : Set CexPt) (B : Set CexPt) ≤ M :=
      le_max_left _ _
    have hM_avg :
        (partialHausdorffDist cexP (A : Set CexPt) (T B : Set CexPt) +
          partialHausdorffDist cexP (B : Set CexPt) (T A : Set CexPt)) / 2 ≤ M :=
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_of_le_right (le_max_right _ _)))))
    simp only [id_eq]
    change partialHausdorffDist cexP (T A : Set CexPt) (T B : Set CexPt) ≤ M - cexPhi M
    rw [partialHausdorffDist_apply, max_le_iff]
    constructor
    · rw [partialExcess_apply]
      refine csSup_le ((T A).nonempty.image _) ?_
      rintro _ ⟨z, hz, rfl⟩
      exact cex_pt_dist_le hf_cont hM11 hM_AB hM_avg hz
    · rw [partialExcess_apply]
      refine csSup_le ((T B).nonempty.image _) ?_
      rintro _ ⟨z, hz, rfl⟩
      exact cex_pt_dist_le hf_cont hM11
        (isPartialMetric_cexP.partialHausdorffDist_symm A B ▸ hM_AB)
        (by linarith) hz
  · intro U hU
    obtain ⟨aM, haM, haM_max⟩ := cex_exists_max_fst U
    have hmem : (⟨aM.i + 2, false⟩ : CexPt) ∈ (Dynamics.hutchinsonOp cexF hf_cont U : Set CexPt) :=
      (cex_mem_T_iff hf_cont U _).mpr ⟨aM, haM, Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩⟩
    rw [hU] at hmem
    have hle : aM.i + 2 ≤ aM.i := haM_max _ hmem
    omega

end Theorem47Counterexample

end Papers.arxiv_2308_02523
