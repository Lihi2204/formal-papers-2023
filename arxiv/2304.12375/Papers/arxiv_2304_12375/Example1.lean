module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena E. Berdysheva, Nira Dyn, Elza Farkhi,
   Alona Mokhov, "The pointwise limit of metric integral operators approximating set-valued
   functions", arXiv:2304.12375, https://arxiv.org/abs/2304.12375. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2304_12375.LimitSet
public import «Papers».arxiv_2304_12375.OneSidedSelections
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Section 4 First Counterexample and Positive Modification (`[BDFM:2021]`, Example 7.3)

This module formalizes the first worked example from Section 4 of `arXiv:2304.12375` (originally
Example 7.3 of Berdysheva, Dyn, Farkhi, and Mokhov, *J. Fourier Anal. Appl.* 27 (2021), Paper 17),
together with its positive modification $\widetilde{F}$:

- $F : [0, 2] \to \mathcal{K}(\mathbb{R}^2)$ takes values $B((-2, 2), 1)$ on $[0, 1)$,
  $B((-2, 2), 1) \cup \{(0, 0)\} \cup B((2, 2), 1)$ at $t = 1$, and $B((2, 2), 1)$ on $(1, 2]$.
- $F \in \mathcal{F}[0, 2]$ (`isInClassF_example1F`), satisfies Property 2 at $\xi = 1$
  (`hasProperty2_example1F`), fails Property 1 at $\xi = 1$ (`not_hasProperty1_example1F`), and
  admits a metric selection $s$ (`isMetricSelection_example1Sel`) with
  $\frac{1}{2}(s(1-) + s(1+)) = (0, 2 - \frac{\sqrt{2}}{2}) \in A_F(1) \setminus
  (\frac{1}{2} F(1-) \oplus \frac{1}{2} F(1+))$ (`not_limitSet_subset_example1F`).
- Removing the isolated singleton $(0, 0)$ at $t = 1$ yields $\widetilde{F} \in \mathcal{F}[0, 2]$
  satisfying both Property 1 and Property 2, so `theorem_mainResult` gives
  $A_{\widetilde{F}}(1) = \frac{1}{2}\widetilde{F}(1-) \oplus \frac{1}{2}\widetilde{F}(1+)$
  (`limitSet_example1FTilde_eq`).
-/

open Filter Set Topology

namespace Papers.arxiv_2304_12375

public section

/-! ### Reusable Compact-Set and Variation Helpers -/

section Helpers

/-- Coerce a nonempty compact set in a metric space into `TopologicalSpace.NonemptyCompacts`. -/
@[expose] noncomputable def mkNonemptyCompacts {α : Type*} [PseudoMetricSpace α]
    (s : Set α) (hs_ne : s.Nonempty) (hs_cp : IsCompact s) :
    TopologicalSpace.NonemptyCompacts α where
  carrier := s
  isCompact' := hs_cp
  nonempty' := hs_ne

@[simp]
lemma coe_mkNonemptyCompacts {α : Type*} [PseudoMetricSpace α]
    (s : Set α) (hs_ne : s.Nonempty) (hs_cp : IsCompact s) :
    ((mkNonemptyCompacts s hs_ne hs_cp : TopologicalSpace.NonemptyCompacts α) : Set α) = s :=
  rfl

@[simp]
lemma mem_mkNonemptyCompacts {α : Type*} [PseudoMetricSpace α]
    (s : Set α) (hs_ne : s.Nonempty) (hs_cp : IsCompact s) (x : α) :
    x ∈ mkNonemptyCompacts s hs_ne hs_cp ↔ x ∈ s :=
  Iff.rfl

/-- Total variation on `[a, b]` of a function that is constant on `[a, xi)` and on `(xi, b]`
is bounded by `edist yL yM + edist yM yR`. -/
lemma eVariationOn_piecewise_point_le {α : Type*} [PseudoEMetricSpace α]
    {f : ℝ → α} {a b xi : ℝ} (haxi : a < xi) (hxib : xi < b)
    {yL yM yR : α}
    (hL : ∀ t ∈ Ico a xi, f t = yL)
    (hM : f xi = yM)
    (hR : ∀ t ∈ Ioc xi b, f t = yR) :
    eVariationOn f (Icc a b) ≤ edist yL yM + edist yM yR := by
  have h1 : eVariationOn f (Icc a b) =
      eVariationOn f (Icc a xi) + eVariationOn f (Icc xi b) := by
    have h := (eVariationOn.Icc_add_Icc (s := univ) f haxi.le hxib.le (mem_univ xi)).symm
    simpa only [univ_inter] using h
  rw [h1]
  have hleft : eVariationOn f (Icc a xi) ≤ edist yL yM := by
    apply iSup_le
    rintro ⟨k, u, hu_mono, hu_mem⟩
    have hstep : ∀ i ∈ Finset.range k,
        edist (f (u (i + 1))) (f (u i)) ≤
          if u i < xi ∧ u (i + 1) = xi then edist yL yM else 0 := by
      intro i _
      by_cases h1eq : u (i + 1) = xi
      · by_cases h0eq : u i = xi
        · simp [h0eq, h1eq]
        · have h0lt : u i < xi := lt_of_le_of_ne (h1eq ▸ hu_mono (Nat.le_succ i)) h0eq
          rw [ite_eq_left ⟨h0lt, h1eq⟩, hL (u i) ⟨(hu_mem i).1, h0lt⟩, h1eq, hM, edist_comm]
      · have h1lt : u (i + 1) < xi := lt_of_le_of_ne (hu_mem (i + 1)).2 h1eq
        have h0lt : u i < xi := lt_of_le_of_lt (hu_mono (Nat.le_succ i)) h1lt
        rw [ite_eq_right (fun h ↦ h1eq h.2), hL (u (i + 1)) ⟨(hu_mem (i + 1)).1, h1lt⟩,
          hL (u i) ⟨(hu_mem i).1, h0lt⟩, edist_self]
    calc
      (∑ i ∈ Finset.range k, edist (f (u (i + 1))) (f (u i))) ≤
          ∑ i ∈ Finset.range k, (if u i < xi ∧ u (i + 1) = xi then edist yL yM else 0) :=
        Finset.sum_le_sum hstep
      _ ≤ edist yL yM := by
        by_cases hex : ∃ i ∈ Finset.range k, u i < xi ∧ u (i + 1) = xi
        · obtain ⟨i0, hi0_mem, hi0_lt, hi0_eq⟩ := hex
          rw [Finset.sum_eq_single i0]
          · rw [ite_eq_left ⟨hi0_lt, hi0_eq⟩]
          · intro j _ hne
            refine ite_eq_right fun ⟨hj_lt, hj_eq⟩ ↦ ?_
            rcases lt_or_gt_of_ne hne with hji | hij
            · have : u (j + 1) ≤ u i0 := hu_mono (Nat.succ_le_of_lt hji)
              linarith [hj_eq, hi0_lt]
            · have : u (i0 + 1) ≤ u j := hu_mono (Nat.succ_le_of_lt hij)
              linarith [hi0_eq, hj_lt]
          · intro hnot; exact absurd hi0_mem hnot
        · push Not at hex
          rw [Finset.sum_eq_zero fun i hi ↦ ite_eq_right fun h ↦ hex i hi h.1 h.2]
          exact zero_le
  have hright : eVariationOn f (Icc xi b) ≤ edist yM yR := by
    apply iSup_le
    rintro ⟨k, u, hu_mono, hu_mem⟩
    have hstep : ∀ i ∈ Finset.range k,
        edist (f (u (i + 1))) (f (u i)) ≤
          if u i = xi ∧ xi < u (i + 1) then edist yM yR else 0 := by
      intro i _
      by_cases h0eq : u i = xi
      · by_cases h1eq : u (i + 1) = xi
        · simp [h0eq, h1eq]
        · have h1gt : xi < u (i + 1) :=
            lt_of_le_of_ne (h0eq ▸ hu_mono (Nat.le_succ i)) (Ne.symm h1eq)
          rw [ite_eq_left ⟨h0eq, h1gt⟩, h0eq, hM, hR (u (i + 1)) ⟨h1gt, (hu_mem (i + 1)).2⟩,
            edist_comm]
      · have h0gt : xi < u i := lt_of_le_of_ne (hu_mem i).1 (Ne.symm h0eq)
        have h1gt : xi < u (i + 1) := lt_of_lt_of_le h0gt (hu_mono (Nat.le_succ i))
        rw [ite_eq_right (fun h ↦ h0eq h.1), hR (u (i + 1)) ⟨h1gt, (hu_mem (i + 1)).2⟩,
          hR (u i) ⟨h0gt, (hu_mem i).2⟩, edist_self]
    calc
      (∑ i ∈ Finset.range k, edist (f (u (i + 1))) (f (u i))) ≤
          ∑ i ∈ Finset.range k, (if u i = xi ∧ xi < u (i + 1) then edist yM yR else 0) :=
        Finset.sum_le_sum hstep
      _ ≤ edist yM yR := by
        by_cases hex : ∃ i ∈ Finset.range k, u i = xi ∧ xi < u (i + 1)
        · obtain ⟨i0, hi0_mem, hi0_eq, hi0_gt⟩ := hex
          rw [Finset.sum_eq_single i0]
          · rw [ite_eq_left ⟨hi0_eq, hi0_gt⟩]
          · intro j _ hne
            refine ite_eq_right fun ⟨hj_eq, hj_gt⟩ ↦ ?_
            rcases lt_or_gt_of_ne hne with hji | hij
            · have : u (j + 1) ≤ u i0 := hu_mono (Nat.succ_le_of_lt hji)
              linarith [hj_gt, hi0_eq]
            · have : u (i0 + 1) ≤ u j := hu_mono (Nat.succ_le_of_lt hij)
              linarith [hi0_gt, hj_eq]
          · intro hnot; exact absurd hi0_mem hnot
        · push Not at hex
          rw [Finset.sum_eq_zero fun i hi ↦ ite_eq_right fun h ↦ not_le_of_gt h.2 (hex i hi h.1)]
          exact zero_le
  exact add_le_add hleft hright

end Helpers

/-! ### Example 1 (`[BDFM:2021]`, Example 7.3): Property 2 without Property 1 -/

section Example1

/-- Ambient Euclidean plane $\mathbb{R}^2$. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Helper to construct a point `(x, y)` in `Plane`. -/
@[expose] noncomputable def mkPlane (x y : ℝ) : Plane :=
  WithLp.toLp 2 ![x, y]

@[simp]
lemma mkPlane_apply_zero (x y : ℝ) : (mkPlane x y) 0 = x := rfl

@[simp]
lemma mkPlane_apply_one (x y : ℝ) : (mkPlane x y) 1 = y := rfl

lemma plane_dist_sq (p q : Plane) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_two]
  simp [Real.dist_eq]

/-- Center `(-2, 2)` of the left unit disc in Example 1. -/
noncomputable def ex1CenterL : Plane := mkPlane (-2) 2

/-- Center `(2, 2)` of the right unit disc in Example 1. -/
noncomputable def ex1CenterR : Plane := mkPlane 2 2

/-- Closed unit disc $B((-2, 2), 1)$ as a nonempty compact subset of $\mathbb{R}^2$. -/
noncomputable def ex1BallL : TopologicalSpace.NonemptyCompacts Plane :=
  mkNonemptyCompacts (Metric.closedBall ex1CenterL 1)
    (Metric.nonempty_closedBall.mpr zero_le_one)
    (isCompact_closedBall ex1CenterL 1)

/-- Closed unit disc $B((2, 2), 1)$ as a nonempty compact subset of $\mathbb{R}^2$. -/
noncomputable def ex1BallR : TopologicalSpace.NonemptyCompacts Plane :=
  mkNonemptyCompacts (Metric.closedBall ex1CenterR 1)
    (Metric.nonempty_closedBall.mpr zero_le_one)
    (isCompact_closedBall ex1CenterR 1)

/-- Middle value $B((-2, 2), 1) \cup \{(0, 0)\} \cup B((2, 2), 1)$ at $\xi = 1$. -/
noncomputable def ex1MidSet : TopologicalSpace.NonemptyCompacts Plane :=
  mkNonemptyCompacts
    ((ex1BallL : Set Plane) ∪ {(0 : Plane)} ∪ (ex1BallR : Set Plane))
    ⟨0, Or.inl (Or.inr (mem_singleton 0))⟩
    ((ex1BallL.isCompact.union isCompact_singleton).union ex1BallR.isCompact)

/-- Union $B((-2, 2), 1) \cup B((2, 2), 1)$ at $\xi = 1$ for the modified map $\widetilde{F}$. -/
noncomputable def ex1TildeMidSet : TopologicalSpace.NonemptyCompacts Plane :=
  mkNonemptyCompacts
    ((ex1BallL : Set Plane) ∪ (ex1BallR : Set Plane))
    (ex1BallL.nonempty.mono subset_union_left)
    (ex1BallL.isCompact.union ex1BallR.isCompact)

/-- First example $F : [0, 2] \to \mathcal{K}(\mathbb{R}^2)$ from Section 4 (`[BDFM:2021]`,
Example 7.3) with jump point $\xi = 1$. -/
noncomputable def example1F (t : ℝ) : TopologicalSpace.NonemptyCompacts Plane :=
  if t < 1 then ex1BallL else if t = 1 then ex1MidSet else ex1BallR

/-- Modified set-valued map $\widetilde{F} : [0, 2] \to \mathcal{K}(\mathbb{R}^2)$ obtained by
removing the isolated point $(0, 0)$ at $\xi = 1$. -/
noncomputable def example1FTilde (t : ℝ) : TopologicalSpace.NonemptyCompacts Plane :=
  if t < 1 then ex1BallL else if t = 1 then ex1TildeMidSet else ex1BallR

/-- Left limit $F(1-) = B((-2, 2), 1)$. -/
theorem leftLimOn_example1F : leftLimOn example1F 1 = ex1BallL := by
  refine tendsto_nhds_unique (tendsto_nhds_limUnder ⟨ex1BallL, ?_⟩) ?_
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1)
    simp [example1F, ht]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1)
    simp [example1F, ht]

/-- Right limit $F(1+) = B((2, 2), 1)$. -/
theorem rightLimOn_example1F : rightLimOn example1F 1 = ex1BallR := by
  refine tendsto_nhds_unique (tendsto_nhds_limUnder ⟨ex1BallR, ?_⟩) ?_
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
    have h1 : ¬ t < 1 := not_lt.mpr ht.le
    have h2 : t ≠ 1 := ne_of_gt ht
    simp [example1F, h1, h2]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
    have h1 : ¬ t < 1 := not_lt.mpr ht.le
    have h2 : t ≠ 1 := ne_of_gt ht
    simp [example1F, h1, h2]

/-- $F \in \mathcal{F}[0, 2]$. -/
theorem isInClassF_example1F : IsInClassF example1F 0 2 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · have hle := eVariationOn_piecewise_point_le (f := example1F) (a := 0) (b := 2) (xi := 1)
      (yL := ex1BallL) (yM := ex1MidSet) (yR := ex1BallR)
      (by norm_num) (by norm_num)
      (fun t ht ↦ by simp [example1F, ht.2])
      (by simp [example1F])
      (fun t ht ↦ by
        have h1 : ¬ t < 1 := not_lt.mpr ht.1.le
        have h2 : t ≠ 1 := ne_of_gt ht.1
        simp [example1F, h1, h2])
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨edist_ne_top _ _, edist_ne_top _ _⟩) hle
  · have hsub : svfGraph example1F 0 2 =
        (Icc (0 : ℝ) 1 ×ˢ (ex1BallL : Set Plane)) ∪
        ({(1 : ℝ)} ×ˢ (ex1MidSet : Set Plane)) ∪
        (Icc (1 : ℝ) 2 ×ˢ (ex1BallR : Set Plane)) := by
      ext ⟨t, y⟩
      simp only [mem_svfGraph_iff, mem_union, mem_prod, mem_Icc, mem_singleton_iff]
      constructor
      · rintro ⟨⟨ht0, ht2⟩, hy⟩
        rcases lt_trichotomy t 1 with hlt | rfl | hgt
        · simp only [example1F, hlt, ↓reduceIte] at hy
          exact Or.inl (Or.inl ⟨⟨ht0, hlt.le⟩, hy⟩)
        · simp only [example1F, lt_irrefl, ↓reduceIte] at hy
          exact Or.inl (Or.inr ⟨rfl, hy⟩)
        · have h1 : ¬ t < 1 := not_lt.mpr hgt.le
          have h2 : t ≠ 1 := ne_of_gt hgt
          simp only [example1F, h1, h2, ↓reduceIte] at hy
          exact Or.inr ⟨⟨hgt.le, ht2⟩, hy⟩
      · rintro ((⟨⟨ht0, ht1⟩, hy⟩ | ⟨rfl, hy⟩) | ⟨⟨ht1, ht2⟩, hy⟩)
        · refine ⟨⟨ht0, ht1.trans (by norm_num)⟩, ?_⟩
          rcases lt_or_eq_of_le ht1 with hlt | rfl
          · simpa [example1F, hlt] using hy
          · simp only [example1F, lt_irrefl, ↓reduceIte, ex1MidSet]
            exact Or.inl (Or.inl hy)
        · refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
          simpa [example1F] using hy
        · refine ⟨⟨(by norm_num : (0 : ℝ) ≤ 1).trans ht1, ht2⟩, ?_⟩
          rcases lt_or_eq_of_le ht1 with hgt | rfl
          · have h1 : ¬ t < 1 := not_lt.mpr hgt.le
            have h2 : t ≠ 1 := ne_of_gt hgt
            simpa [example1F, h1, h2] using hy
          · simp only [example1F, lt_irrefl, ↓reduceIte, ex1MidSet]
            exact Or.inr hy
    rw [hsub]
    exact ((isCompact_Icc.prod ex1BallL.isCompact).union
      (isCompact_singleton.prod ex1MidSet.isCompact)).union
      (isCompact_Icc.prod ex1BallR.isCompact)

/-- $F$ does not satisfy Property 1 at $\xi = 1$ because
$(0, 0) \in F(1) \setminus (F(1-) \cup F(1+))$. -/
theorem not_hasProperty1_example1F : ¬ HasProperty1 example1F 1 := by
  rw [hasProperty1_iff, leftLimOn_example1F, rightLimOn_example1F]
  intro heq
  have h0 : (0 : Plane) ∈ (example1F 1 : Set Plane) := by
    simp [example1F, ex1MidSet]
  rw [heq] at h0
  rcases h0 with hL | hR
  · simp only [ex1BallL, coe_mkNonemptyCompacts, Metric.mem_closedBall] at hL
    have hsq := plane_dist_sq (0 : Plane) ex1CenterL
    have hle : dist (0 : Plane) ex1CenterL ^ 2 ≤ 1 := by
      nlinarith [dist_nonneg (x := (0 : Plane)) (y := ex1CenterL)]
    rw [hsq] at hle
    simp only [ex1CenterL, mkPlane_apply_zero, mkPlane_apply_one, PiLp.zero_apply] at hle
    linarith
  · simp only [ex1BallR, coe_mkNonemptyCompacts, Metric.mem_closedBall] at hR
    have hsq := plane_dist_sq (0 : Plane) ex1CenterR
    have hle : dist (0 : Plane) ex1CenterR ^ 2 ≤ 1 := by
      nlinarith [dist_nonneg (x := (0 : Plane)) (y := ex1CenterR)]
    rw [hsq] at hle
    simp only [ex1CenterR, mkPlane_apply_zero, mkPlane_apply_one, PiLp.zero_apply] at hle
    linarith

/-- $F$ satisfies Property 2 at $\xi = 1$ because $F$ is constant on $[0, 1)$ and on $(1, 2]$. -/
theorem hasProperty2_example1F : HasProperty2 example1F 0 2 1 := by
  rw [hasProperty2_iff, leftLimOn_example1F, rightLimOn_example1F]
  rintro ⟨yL, yR⟩ hp
  refine ⟨fun n ↦ 1 - 1 / ((n : ℝ) + 2), fun n ↦ 1 + 1 / ((n : ℝ) + 2),
    fun _ ↦ yL, fun _ ↦ yR, fun n ↦ ?_, ?_, ?_, tendsto_const_nhds, tendsto_const_nhds⟩
  · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have hlt1 : 1 / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    have hxm_lt : 1 - 1 / ((n : ℝ) + 2) < 1 := by linarith
    have hxp_gt : 1 < 1 + 1 / ((n : ℝ) + 2) := by linarith
    have hxp_ne : 1 + 1 / ((n : ℝ) + 2) ≠ 1 := ne_of_gt hxp_gt
    have hxp_not_lt : ¬ (1 + 1 / ((n : ℝ) + 2) < 1) := not_lt.mpr hxp_gt.le
    refine ⟨⟨by linarith, hxm_lt⟩, ⟨hxp_gt, by linarith⟩, ?_⟩
    simp only [example1F, hxm_lt, hxp_not_lt, hxp_ne, ↓reduceIte]
    exact hp
  · have hdiv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    simpa [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
  · have hdiv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    simpa [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hdiv

/-- Left limiting selection value $p^- = (-2 + \frac{\sqrt{2}}{2}, 2 - \frac{\sqrt{2}}{2})$. -/
noncomputable def ex1SelPtL : Plane :=
  mkPlane (-2 + Real.sqrt 2 / 2) (2 - Real.sqrt 2 / 2)

/-- Right limiting selection value $p^+ = (2 - \frac{\sqrt{2}}{2}, 2 - \frac{\sqrt{2}}{2})$. -/
noncomputable def ex1SelPtR : Plane :=
  mkPlane (2 - Real.sqrt 2 / 2) (2 - Real.sqrt 2 / 2)

/-- Midpoint $(0, 2 - \frac{\sqrt{2}}{2}) = \frac{1}{2}(p^- + p^+)$. -/
noncomputable def ex1Midpoint : Plane :=
  mkPlane 0 (2 - Real.sqrt 2 / 2)

/-- Explicit metric selection $s$ of $F$ passing through $(0, 0)$ at $\xi = 1$. -/
noncomputable def example1Sel (t : ℝ) : Plane :=
  if t < 1 then ex1SelPtL else if t = 1 then 0 else ex1SelPtR

lemma ex1SelPtL_mem_ballL : ex1SelPtL ∈ (ex1BallL : Set Plane) := by
  simp only [ex1BallL, coe_mkNonemptyCompacts, Metric.mem_closedBall]
  have hsq := plane_dist_sq ex1SelPtL ex1CenterL
  have hsqrt : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have heq : dist ex1SelPtL ex1CenterL ^ 2 = 1 := by
    rw [hsq]
    simp only [ex1SelPtL, ex1CenterL, mkPlane_apply_zero, mkPlane_apply_one]
    linarith [show ((-2 + Real.sqrt 2 / 2) - -2) ^ 2 + ((2 - Real.sqrt 2 / 2) - 2) ^ 2 =
      Real.sqrt 2 ^ 2 / 2 by ring]
  nlinarith [dist_nonneg (x := ex1SelPtL) (y := ex1CenterL)]

lemma ex1SelPtR_mem_ballR : ex1SelPtR ∈ (ex1BallR : Set Plane) := by
  simp only [ex1BallR, coe_mkNonemptyCompacts, Metric.mem_closedBall]
  have hsq := plane_dist_sq ex1SelPtR ex1CenterR
  have hsqrt : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have heq : dist ex1SelPtR ex1CenterR ^ 2 = 1 := by
    rw [hsq]
    simp only [ex1SelPtR, ex1CenterR, mkPlane_apply_zero, mkPlane_apply_one]
    linarith [show ((2 - Real.sqrt 2 / 2) - 2) ^ 2 + ((2 - Real.sqrt 2 / 2) - 2) ^ 2 =
      Real.sqrt 2 ^ 2 / 2 by ring]
  nlinarith [dist_nonneg (x := ex1SelPtR) (y := ex1CenterR)]

lemma ex1SelPtL_mem_metricProj_zero :
    ex1SelPtL ∈ metricProj (ex1BallL : Set Plane) 0 := by
  rw [mem_metricProj_iff]
  refine ⟨ex1SelPtL_mem_ballL, le_antisymm ?_ (Metric.infDist_le_dist_of_mem ex1SelPtL_mem_ballL)⟩
  have : Nonempty (ex1BallL : Set Plane) := ex1BallL.nonempty.to_subtype
  rw [Metric.infDist_eq_iInf]
  refine le_ciInf fun y ↦ ?_
  have hy : dist (y : Plane) ex1CenterL ≤ 1 := by
    simpa [ex1BallL, coe_mkNonemptyCompacts, Metric.mem_closedBall] using y.2
  have htri : dist (0 : Plane) ex1CenterL ≤
      dist (0 : Plane) (y : Plane) + dist (y : Plane) ex1CenterL :=
    dist_triangle _ _ _
  have h0c : dist (0 : Plane) ex1CenterL = 2 * Real.sqrt 2 := by
    have hsq := plane_dist_sq (0 : Plane) ex1CenterL
    have hsqrt : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h8 : dist (0 : Plane) ex1CenterL ^ 2 = (2 * Real.sqrt 2) ^ 2 := by
      rw [hsq]
      simp only [ex1CenterL, mkPlane_apply_zero, mkPlane_apply_one, PiLp.zero_apply]
      linarith
    nlinarith [dist_nonneg (x := (0 : Plane)) (y := ex1CenterL), Real.sqrt_nonneg 2]
  have h0L : dist (0 : Plane) ex1SelPtL = 2 * Real.sqrt 2 - 1 := by
    have hsq := plane_dist_sq (0 : Plane) ex1SelPtL
    have hsqrt : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hcalc : dist (0 : Plane) ex1SelPtL ^ 2 = (2 * Real.sqrt 2 - 1) ^ 2 := by
      rw [hsq]
      simp only [ex1SelPtL, mkPlane_apply_zero, mkPlane_apply_one, PiLp.zero_apply]
      linarith [show (0 - (-2 + Real.sqrt 2 / 2)) ^ 2 + (0 - (2 - Real.sqrt 2 / 2)) ^ 2 =
        8 - 4 * Real.sqrt 2 + Real.sqrt 2 ^ 2 / 2 by ring,
        show (2 * Real.sqrt 2 - 1) ^ 2 = 4 * Real.sqrt 2 ^ 2 - 4 * Real.sqrt 2 + 1 by ring]
    have hpos : 0 ≤ 2 * Real.sqrt 2 - 1 := by
      have : 1 ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    nlinarith [dist_nonneg (x := (0 : Plane)) (y := ex1SelPtL)]
  linarith

lemma ex1SelPtR_mem_metricProj_zero :
    ex1SelPtR ∈ metricProj (ex1BallR : Set Plane) 0 := by
  rw [mem_metricProj_iff]
  refine ⟨ex1SelPtR_mem_ballR, le_antisymm ?_ (Metric.infDist_le_dist_of_mem ex1SelPtR_mem_ballR)⟩
  have : Nonempty (ex1BallR : Set Plane) := ex1BallR.nonempty.to_subtype
  rw [Metric.infDist_eq_iInf]
  refine le_ciInf fun y ↦ ?_
  have hy : dist (y : Plane) ex1CenterR ≤ 1 := by
    simpa [ex1BallR, coe_mkNonemptyCompacts, Metric.mem_closedBall] using y.2
  have htri : dist (0 : Plane) ex1CenterR ≤
      dist (0 : Plane) (y : Plane) + dist (y : Plane) ex1CenterR :=
    dist_triangle _ _ _
  have h0c : dist (0 : Plane) ex1CenterR = 2 * Real.sqrt 2 := by
    have hsq := plane_dist_sq (0 : Plane) ex1CenterR
    have hsqrt : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h8 : dist (0 : Plane) ex1CenterR ^ 2 = (2 * Real.sqrt 2) ^ 2 := by
      rw [hsq]
      simp only [ex1CenterR, mkPlane_apply_zero, mkPlane_apply_one, PiLp.zero_apply]
      linarith
    nlinarith [dist_nonneg (x := (0 : Plane)) (y := ex1CenterR), Real.sqrt_nonneg 2]
  have h0R : dist (0 : Plane) ex1SelPtR = 2 * Real.sqrt 2 - 1 := by
    have hsq := plane_dist_sq (0 : Plane) ex1SelPtR
    have hsqrt : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hcalc : dist (0 : Plane) ex1SelPtR ^ 2 = (2 * Real.sqrt 2 - 1) ^ 2 := by
      rw [hsq]
      simp only [ex1SelPtR, mkPlane_apply_zero, mkPlane_apply_one, PiLp.zero_apply]
      linarith [show (0 - (2 - Real.sqrt 2 / 2)) ^ 2 + (0 - (2 - Real.sqrt 2 / 2)) ^ 2 =
        8 - 4 * Real.sqrt 2 + Real.sqrt 2 ^ 2 / 2 by ring,
        show (2 * Real.sqrt 2 - 1) ^ 2 = 4 * Real.sqrt 2 ^ 2 - 4 * Real.sqrt 2 + 1 by ring]
    have hpos : 0 ≤ 2 * Real.sqrt 2 - 1 := by
      have : 1 ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    nlinarith [dist_nonneg (x := (0 : Plane)) (y := ex1SelPtR)]
  linarith

/-- Uniform partition of `[0, 2]` with `2 * (k + 2)` subintervals of mesh `1 / (k + 2)`, so node
`k + 2` is `1`. -/
private noncomputable def ex1Partition (k : ℕ) : Partition 0 2 where
  n := 2 * (k + 2)
  n_pos := by omega
  pts i := (i.1 : ℝ) / ((k : ℝ) + 2)
  strictMono i j hij := by
    have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hk
  left_eq := by simp
  right_eq := by
    have hk : ((k : ℝ) + 2) ≠ 0 := by positivity
    simp only [Fin.val_last]
    push_cast
    field_simp [hk]

private lemma ex1Partition_pts (k : ℕ) (i : Fin ((ex1Partition k).n + 1)) :
    (ex1Partition k).pts i = (i.1 : ℝ) / ((k : ℝ) + 2) :=
  rfl

private noncomputable def ex1Chain (k : ℕ) : Fin ((ex1Partition k).n + 1) → Plane := fun i ↦
  if i.1 < k + 2 then ex1SelPtL else if i.1 = k + 2 then 0 else ex1SelPtR

/-- `example1Sel` is a metric selection of `example1F` on `[0, 2]`. -/
theorem isMetricSelection_example1Sel : IsMetricSelection example1F 0 2 example1Sel := by
  rw [isMetricSelection_iff]
  refine ⟨fun x _ ↦ ?_, ex1Partition, ex1Chain, fun k ↦ ?_, ?_, fun x hx ↦ ?_⟩
  · dsimp [example1Sel, example1F]
    rcases lt_trichotomy x 1 with hlt | rfl | hgt
    · simp only [hlt, ↓reduceIte]
      exact ex1SelPtL_mem_ballL
    · simp [ex1MidSet]
    · have h1 : ¬ x < 1 := not_lt.mpr hgt.le
      have h2 : x ≠ 1 := ne_of_gt hgt
      simp only [h1, h2, ↓reduceIte]
      exact ex1SelPtR_mem_ballR
  · rw [isMetricChain_iff]
    have hpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [ex1Partition_pts]
      dsimp [ex1Chain, example1F]
      rcases lt_trichotomy i.1 (k + 2) with hlt | heq | hgt
      · have hpt : (i.1 : ℝ) / ((k : ℝ) + 2) < 1 := by
          rw [div_lt_one hpos]; exact_mod_cast hlt
        simp only [hlt, hpt, ↓reduceIte]
        exact ex1SelPtL_mem_ballL
      · have hpt : ((k + 2 : ℕ) : ℝ) / ((k : ℝ) + 2) = 1 := by
          push_cast; exact div_self hpos.ne'
        simp only [heq, hpt, lt_irrefl, ↓reduceIte, ex1MidSet]
        simp
      · have hpt : 1 < (i.1 : ℝ) / ((k : ℝ) + 2) := by
          rw [one_lt_div hpos]; exact_mod_cast hgt
        have h1 : ¬ i.1 < k + 2 := not_lt.mpr hgt.le
        have h2 : i.1 ≠ k + 2 := ne_of_gt hgt
        have h3 : ¬ (i.1 : ℝ) / ((k : ℝ) + 2) < 1 := not_lt.mpr hpt.le
        have h4 : (i.1 : ℝ) / ((k : ℝ) + 2) ≠ 1 := ne_of_gt hpt
        simp only [h1, h2, h3, h4, ↓reduceIte]
        exact ex1SelPtR_mem_ballR
    · rw [ex1Partition_pts, ex1Partition_pts]
      dsimp [ex1Chain, example1F]
      by_cases hi1 : i.1 + 1 < k + 2
      · have hi0 : i.1 < k + 2 := Nat.lt_of_succ_lt hi1
        have hp0 : (i.1 : ℝ) / ((k : ℝ) + 2) < 1 := by
          rw [div_lt_one hpos]; exact_mod_cast hi0
        have hp1 : ((i.1 + 1 : ℕ) : ℝ) / ((k : ℝ) + 2) < 1 := by
          rw [div_lt_one hpos]; exact_mod_cast hi1
        simp only [hi0, hi1, hp0, hp1, ↓reduceIte,
          mem_metricPairs_iff, ex1SelPtL_mem_ballL, true_and]
        exact Or.inl (mem_metricProj_iff.mpr
          ⟨ex1SelPtL_mem_ballL, by rw [dist_self, Metric.infDist_zero_of_mem ex1SelPtL_mem_ballL]⟩)
      · by_cases hi0 : i.1 < k + 2
        · have hieq : i.1 + 1 = k + 2 := by omega
          have hp0 : (i.1 : ℝ) / ((k : ℝ) + 2) < 1 := by
            rw [div_lt_one hpos]; exact_mod_cast hi0
          have hp1 : ((k + 2 : ℕ) : ℝ) / ((k : ℝ) + 2) = 1 := by
            push_cast; exact div_self hpos.ne'
          simp only [hi0, hieq, hp0, hp1, lt_irrefl,
            ↓reduceIte, mem_metricPairs_iff, ex1SelPtL_mem_ballL, true_and]
          exact ⟨by simp [ex1MidSet], Or.inl ex1SelPtL_mem_metricProj_zero⟩
        · by_cases hieq : i.1 = k + 2
          · have hgt1 : k + 2 < i.1 + 1 := by omega
            have hne1 : i.1 + 1 ≠ k + 2 := ne_of_gt hgt1
            have hp0 : ((k + 2 : ℕ) : ℝ) / ((k : ℝ) + 2) = 1 := by
              push_cast; exact div_self hpos.ne'
            have hp1 : 1 < ((i.1 + 1 : ℕ) : ℝ) / ((k : ℝ) + 2) := by
              rw [one_lt_div hpos]; exact_mod_cast hgt1
            have hp1_lt : ¬ ((i.1 + 1 : ℕ) : ℝ) / ((k : ℝ) + 2) < 1 := not_lt.mpr hp1.le
            have hp1_ne : ((i.1 + 1 : ℕ) : ℝ) / ((k : ℝ) + 2) ≠ 1 := ne_of_gt hp1
            rw [hieq] at hp1_lt hp1_ne
            have h1 : ¬ (k + 2 + 1 < k + 2) := by omega
            have h2 : k + 2 + 1 ≠ k + 2 := by omega
            simp only [hieq, hp0, hp1_lt, hp1_ne, lt_irrefl, ↓reduceIte, mem_metricPairs_iff]
            rw [ite_eq_right h1, ite_eq_right h2]
            exact ⟨by simp [ex1MidSet], ex1SelPtR_mem_ballR, Or.inr ex1SelPtR_mem_metricProj_zero⟩
          · have hgt0 : k + 2 < i.1 := by omega
            have hgt1 : k + 2 < i.1 + 1 := by omega
            have hne1 : i.1 + 1 ≠ k + 2 := ne_of_gt hgt1
            have hp0 : 1 < (i.1 : ℝ) / ((k : ℝ) + 2) := by
              rw [one_lt_div hpos]; exact_mod_cast hgt0
            have hp1 : 1 < ((i.1 + 1 : ℕ) : ℝ) / ((k : ℝ) + 2) := by
              rw [one_lt_div hpos]; exact_mod_cast hgt1
            have hp0_lt : ¬ (i.1 : ℝ) / ((k : ℝ) + 2) < 1 := not_lt.mpr hp0.le
            have hp0_ne : (i.1 : ℝ) / ((k : ℝ) + 2) ≠ 1 := ne_of_gt hp0
            have hp1_lt : ¬ ((i.1 + 1 : ℕ) : ℝ) / ((k : ℝ) + 2) < 1 := not_lt.mpr hp1.le
            have hp1_ne : ((i.1 + 1 : ℕ) : ℝ) / ((k : ℝ) + 2) ≠ 1 := ne_of_gt hp1
            simp only [hi0, hi1, hieq, hne1, hp0_lt, hp0_ne,
              hp1_lt, hp1_ne, ↓reduceIte, mem_metricPairs_iff, ex1SelPtR_mem_ballR, true_and]
            exact Or.inl (mem_metricProj_iff.mpr
              ⟨ex1SelPtR_mem_ballR,
                by rw [dist_self, Metric.infDist_zero_of_mem ex1SelPtR_mem_ballR]⟩)
  · refine squeeze_zero (fun k ↦ ?_)
      (g := fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) (fun k ↦ ?_) ?_
    · exact le_trans
        (sub_nonneg.mpr ((ex1Partition k).strictMono.monotone (Fin.castSucc_le_succ _)))
        (Finset.le_sup' (fun i : Fin (ex1Partition k).n ↦
          (ex1Partition k).pts i.succ - (ex1Partition k).pts i.castSucc)
          (Finset.mem_univ ⟨0, (ex1Partition k).n_pos⟩))
    · rw [mesh_def]
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      dsimp [ex1Partition]
      push_cast
      rw [← sub_div, add_sub_cancel_left]
    · exact tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  · rcases lt_trichotomy x 1 with hlt | rfl | hgt
    · obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 - x))
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ ?_
      have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hk_gt : 1 / (1 - x) < (k : ℝ) + 2 :=
        hN.trans (by exact_mod_cast (by omega : N < k + 2))
      have hstep_lt : 1 / ((k : ℝ) + 2) < 1 - x := (one_div_lt (sub_pos.mpr hlt) hk_pos).mp hk_gt
      have hsub : ∃ m : Fin (ex1Partition k).n,
          x ∈ Ico ((ex1Partition k).pts m.castSucc) ((ex1Partition k).pts m.succ) :=
        exists_subinterval_of_mem_Ico (ex1Partition k) hx.1 (hlt.trans (by norm_num))
      obtain ⟨m, hm⟩ := hsub
      rw [chainFunc_of_mem_Ico (ex1Partition k) (ex1Chain k) m hm]
      have hm_lt : m.1 < k + 2 := by
        by_contra hge
        have hle : 1 ≤ (ex1Partition k).pts m.castSucc := by
          rw [ex1Partition_pts, one_le_div hk_pos]
          exact_mod_cast (not_lt.mp hge)
        linarith [hm.1]
      simp [ex1Chain, example1Sel, hm_lt, hlt]
    · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun k _ ↦ ?_
      let idx : Fin ((ex1Partition k).n + 1) := ⟨k + 2, by dsimp [ex1Partition]; omega⟩
      have hpt : (ex1Partition k).pts idx = 1 := by
        rw [ex1Partition_pts]
        have hk : ((k : ℝ) + 2) ≠ 0 := by positivity
        dsimp [idx]; push_cast; exact div_self hk
      calc
        chainFunc (ex1Partition k) (ex1Chain k) 1 =
            chainFunc (ex1Partition k) (ex1Chain k) ((ex1Partition k).pts idx) := by rw [hpt]
        _ = ex1Chain k idx := chainFunc_pts (ex1Partition k) (ex1Chain k) idx
        _ = example1Sel 1 := by simp [ex1Chain, example1Sel, idx]
    · obtain ⟨N, hN⟩ := exists_nat_gt (1 / (x - 1))
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ ?_
      have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hk_gt : 1 / (x - 1) < (k : ℝ) + 2 :=
        hN.trans (by exact_mod_cast (by omega : N < k + 2))
      have hstep_lt : 1 / ((k : ℝ) + 2) < x - 1 := (one_div_lt (sub_pos.mpr hgt) hk_pos).mp hk_gt
      have h1 : ¬ x < 1 := not_lt.mpr hgt.le
      have h2 : x ≠ 1 := ne_of_gt hgt
      rcases eq_or_lt_of_le hx.2 with rfl | hx2
      · rw [chainFunc_right (by norm_num) (ex1Partition k) (ex1Chain k)]
        have hgt_last : k + 2 < (Fin.last (ex1Partition k).n).1 := by
          dsimp [ex1Partition]; omega
        have hne_last : (Fin.last (ex1Partition k).n).1 ≠ k + 2 := ne_of_gt hgt_last
        have hlt_last : ¬ (Fin.last (ex1Partition k).n).1 < k + 2 := not_lt.mpr hgt_last.le
        simp only [ex1Chain, example1Sel, hlt_last, hne_last, h1, h2, ↓reduceIte]
      · obtain ⟨m, hm⟩ := exists_subinterval_of_mem_Ico (ex1Partition k) hx.1 hx2
        rw [chainFunc_of_mem_Ico (ex1Partition k) (ex1Chain k) m hm]
        have hm_gt : k + 2 < m.1 := by
          by_contra hle
          have hle_pt : (ex1Partition k).pts m.succ ≤ 1 + 1 / ((k : ℝ) + 2) := by
            rw [ex1Partition_pts]
            have hm1 : ((m.succ.1 : ℕ) : ℝ) ≤ (k : ℝ) + 3 := by
              exact_mod_cast (by omega : m.1 + 1 ≤ k + 3)
            calc
              ((m.succ.1 : ℕ) : ℝ) / ((k : ℝ) + 2) ≤ ((k : ℝ) + 3) / ((k : ℝ) + 2) :=
                div_le_div_of_nonneg_right hm1 hk_pos.le
              _ = 1 + 1 / ((k : ℝ) + 2) := by field_simp [hk_pos.ne']; ring
          linarith [hm.2]
        have hlt_m : ¬ m.1 < k + 2 := not_lt.mpr hm_gt.le
        have hne_m : m.1 ≠ k + 2 := ne_of_gt hm_gt
        simp [ex1Chain, example1Sel, hlt_m, hne_m, h1, h2]

/-- The midpoint $(0, 2 - \frac{\sqrt{2}}{2})$ belongs to the limit set $A_F(1)$. -/
theorem midpoint_mem_limitSet_example1F :
    ex1Midpoint ∈ limitSet example1F 0 2 1 := by
  rw [mem_limitSet_iff]
  refine ⟨example1Sel, isMetricSelection_example1Sel, ?_⟩
  have hL : leftLimOn example1Sel 1 = ex1SelPtL := by
    refine tendsto_nhds_unique (tendsto_nhds_limUnder ⟨ex1SelPtL, ?_⟩) ?_
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1)
      simp [example1Sel, ht]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1)
      simp [example1Sel, ht]
  have hR : rightLimOn example1Sel 1 = ex1SelPtR := by
    refine tendsto_nhds_unique (tendsto_nhds_limUnder ⟨ex1SelPtR, ?_⟩) ?_
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
      have h1 : ¬ t < 1 := not_lt.mpr ht.le
      have h2 : t ≠ 1 := ne_of_gt ht
      simp [example1Sel, h1, h2]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
      have h1 : ¬ t < 1 := not_lt.mpr ht.le
      have h2 : t ≠ 1 := ne_of_gt ht
      simp [example1Sel, h1, h2]
  rw [hL, hR]
  ext i
  fin_cases i <;> simp [ex1SelPtL, ex1SelPtR, ex1Midpoint, mkPlane] <;> ring

/-- The midpoint $(0, 2 - \frac{\sqrt{2}}{2})$ does NOT belong to
$\frac{1}{2} F(1-) \oplus \frac{1}{2} F(1+)$. -/
theorem midpoint_not_mem_metricLinearComb2_example1F :
    ex1Midpoint ∉ metricLinearComb2 (1 / 2 : ℝ) (1 / 2 : ℝ)
      (leftLimOn example1F 1) (rightLimOn example1F 1) := by
  rw [leftLimOn_example1F, rightLimOn_example1F, mem_metricLinearComb2_iff]
  rintro ⟨yL, yR, hpair, heq⟩
  obtain ⟨hyL, hyR, hproj⟩ := mem_metricPairs_iff.mp hpair
  simp only [ex1BallL, ex1BallR, coe_mkNonemptyCompacts, Metric.mem_closedBall] at hyL hyR
  have hyL_sq : (yL 0 + 2) ^ 2 + (yL 1 - 2) ^ 2 ≤ 1 := by
    have hsq := plane_dist_sq yL ex1CenterL
    have hle : dist yL ex1CenterL ^ 2 ≤ 1 := by nlinarith [dist_nonneg (x := yL) (y := ex1CenterL)]
    rw [hsq] at hle
    simpa only [ex1CenterL, mkPlane_apply_zero, mkPlane_apply_one, sub_neg_eq_add] using hle
  have hyR_sq : (yR 0 - 2) ^ 2 + (yR 1 - 2) ^ 2 ≤ 1 := by
    have hsq := plane_dist_sq yR ex1CenterR
    have hle : dist yR ex1CenterR ^ 2 ≤ 1 := by nlinarith [dist_nonneg (x := yR) (y := ex1CenterR)]
    rw [hsq] at hle
    simpa only [ex1CenterR, mkPlane_apply_zero, mkPlane_apply_one] using hle
  have hcoord0 : (1 / 2 : ℝ) * yL 0 + (1 / 2 : ℝ) * yR 0 = 0 := by
    have h0 := congr_arg (fun v : Plane ↦ v 0) heq
    simpa [ex1Midpoint, mkPlane] using h0
  have hcoord1 : (1 / 2 : ℝ) * yL 1 + (1 / 2 : ℝ) * yR 1 = 2 - Real.sqrt 2 / 2 := by
    have h1 := congr_arg (fun v : Plane ↦ v 1) heq
    simpa [ex1Midpoint, mkPlane] using h1
  generalize hu1 : yL 0 + 2 = u1
  generalize hu2 : yL 1 - 2 = u2
  generalize hv2 : yR 1 - 2 = v2
  have hv1 : yR 0 - 2 = -u1 := by linarith
  have hu1_sq : u1 ^ 2 + u2 ^ 2 ≤ 1 := by simpa [hu1, hu2] using hyL_sq
  have hv1_sq : (-u1) ^ 2 + v2 ^ 2 ≤ 1 := by
    have h1 : (yR 0 - 2) ^ 2 + v2 ^ 2 ≤ 1 := by simpa [hv2] using hyR_sq
    rwa [hv1] at h1
  have huv2 : u2 + v2 = -Real.sqrt 2 := by linarith
  have hu1_lt_one : u1 < 1 := by
    by_contra hge
    have hu1_ge : 1 ≤ u1 := not_lt.mp hge
    have hu1_eq : u1 = 1 := by nlinarith [sq_nonneg u2]
    have hu2_eq : u2 = 0 := by nlinarith
    have hv2_eq : v2 = 0 := by nlinarith
    have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hdist_ge : 4 - 2 * u1 ≤ dist yL yR := by
    have hsq := plane_dist_sq yL yR
    have h0diff : yL 0 - yR 0 = 2 * u1 - 4 := by linarith
    have hnonneg : 0 ≤ 4 - 2 * u1 := by linarith
    have hcmp : (4 - 2 * u1) ^ 2 ≤ dist yL yR ^ 2 := by
      rw [hsq, h0diff]
      nlinarith [sq_nonneg (yL 1 - yR 1)]
    nlinarith [dist_nonneg (x := yL) (y := yR)]
  rcases hproj with hL | hR
  · have hinf_eq : dist yR yL = Metric.infDist yR (ex1BallL : Set Plane) :=
      (mem_metricProj_iff.mp hL).2
    have hcenter_ne : yR ≠ ex1CenterL := by
      intro h
      rw [h] at hcoord0
      simp only [ex1CenterL, mkPlane_apply_zero] at hcoord0
      have : yL 0 = 2 := by linarith only [hcoord0]
      rw [this] at hyL_sq
      nlinarith only [hyL_sq, sq_nonneg (yL 1 - 2)]
    have hd_pos : 0 < dist yR ex1CenterL := dist_pos.mpr hcenter_ne
    generalize hd : dist yR ex1CenterL = d at hd_pos ⊢
    let w : Plane := ex1CenterL + (1 / d : ℝ) • (yR - ex1CenterL)
    have hw_mem : w ∈ (ex1BallL : Set Plane) := by
      simp only [ex1BallL, coe_mkNonemptyCompacts, Metric.mem_closedBall, w, dist_eq_norm,
        add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hd_pos)]
      rw [← dist_eq_norm, hd]
      exact (one_div_mul_cancel hd_pos.ne').le
    have hinf_le : Metric.infDist yR (ex1BallL : Set Plane) ≤ d - 1 := by
      refine (Metric.infDist_le_dist_of_mem hw_mem).trans_eq ?_
      simp only [w, dist_eq_norm]
      have hvec : yR - (ex1CenterL + (1 / d) • (yR - ex1CenterL)) =
          (1 - 1 / d) • (yR - ex1CenterL) := by module
      rw [hvec, norm_smul, Real.norm_eq_abs, ← dist_eq_norm, hd]
      have hd_ge1 : 1 ≤ d := by
        have hsq := plane_dist_sq yR ex1CenterL
        have hyR0 : yR 0 - -2 = 4 - u1 := by linarith only [hv1]
        rw [hd] at hsq
        simp only [ex1CenterL, mkPlane_apply_zero, mkPlane_apply_one] at hsq
        have h2 : 1 ≤ d ^ 2 := by
          have hs : 0 ≤ v2 ^ 2 := sq_nonneg v2
          have hid : d ^ 2 = (4 - u1) ^ 2 + v2 ^ 2 := by rw [hsq, hyR0, hv2]
          have hpos1 : 0 < 1 - u1 := by linarith only [hu1_lt_one]
          have hpos7 : 0 < 7 - u1 := by linarith only [hu1_lt_one]
          have hsq4 : (4 - u1) ^ 2 - 9 = (1 - u1) * (7 - u1) := by ring
          have hpos4 : 0 < (1 - u1) * (7 - u1) := by positivity
          linarith only [hid, hs, hsq4, hpos4]
        have hd_nonneg : 0 ≤ d := le_of_lt hd_pos
        nlinarith only [h2, hd_nonneg]
      rw [abs_of_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hd_ge1 (by positivity)))]
      field_simp [hd_pos.ne']
    have hd_lt : d < 5 - 2 * u1 := by
      have hsq := plane_dist_sq yR ex1CenterL
      have hyR0 : yR 0 - -2 = 4 - u1 := by linarith only [hv1]
      rw [hd] at hsq
      simp only [ex1CenterL, mkPlane_apply_zero, mkPlane_apply_one] at hsq
      have hcmp : d ^ 2 < (5 - 2 * u1) ^ 2 := by
        have hpos1 : 0 < 1 - u1 := by linarith only [hu1_lt_one]
        have hpos2 : 0 < 2 - u1 := by linarith only [hu1_lt_one]
        have hprod : 0 < 4 * (1 - u1) * (2 - u1) := by positivity
        have hid : (5 - 2 * u1) ^ 2 - ((4 - u1) ^ 2 + v2 ^ 2) =
            4 * (1 - u1) * (2 - u1) + (1 - ((-u1) ^ 2 + v2 ^ 2)) := by ring
        rw [hsq, hyR0, hv2]
        linarith only [hv1_sq, hprod, hid]
      have hd_nonneg : 0 ≤ d := le_of_lt hd_pos
      have hrhs_nonneg : 0 ≤ 5 - 2 * u1 := by linarith only [hu1_lt_one]
      nlinarith only [hcmp, hd_nonneg, hrhs_nonneg]
    rw [dist_comm] at hdist_ge
    linarith only [hinf_eq, hinf_le, hd_lt, hdist_ge]
  · have hinf_eq : dist yL yR = Metric.infDist yL (ex1BallR : Set Plane) :=
      (mem_metricProj_iff.mp hR).2
    have hcenter_ne : yL ≠ ex1CenterR := by
      intro h
      rw [h] at hcoord0
      simp only [ex1CenterR, mkPlane_apply_zero] at hcoord0
      have : yR 0 = -2 := by linarith only [hcoord0]
      rw [this] at hyR_sq
      nlinarith only [hyR_sq, sq_nonneg (yR 1 - 2)]
    have hd_pos : 0 < dist yL ex1CenterR := dist_pos.mpr hcenter_ne
    generalize hd : dist yL ex1CenterR = d at hd_pos ⊢
    let w : Plane := ex1CenterR + (1 / d : ℝ) • (yL - ex1CenterR)
    have hw_mem : w ∈ (ex1BallR : Set Plane) := by
      simp only [ex1BallR, coe_mkNonemptyCompacts, Metric.mem_closedBall, w, dist_eq_norm,
        add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hd_pos)]
      rw [← dist_eq_norm, hd]
      exact (one_div_mul_cancel hd_pos.ne').le
    have hinf_le : Metric.infDist yL (ex1BallR : Set Plane) ≤ d - 1 := by
      refine (Metric.infDist_le_dist_of_mem hw_mem).trans_eq ?_
      simp only [w, dist_eq_norm]
      have hvec : yL - (ex1CenterR + (1 / d) • (yL - ex1CenterR)) =
          (1 - 1 / d) • (yL - ex1CenterR) := by module
      rw [hvec, norm_smul, Real.norm_eq_abs, ← dist_eq_norm, hd]
      have hd_ge1 : 1 ≤ d := by
        have hsq := plane_dist_sq yL ex1CenterR
        have hyL0 : yL 0 - 2 = u1 - 4 := by linarith only [hu1]
        rw [hd] at hsq
        simp only [ex1CenterR, mkPlane_apply_zero, mkPlane_apply_one] at hsq
        have h2 : 1 ≤ d ^ 2 := by
          have hs : 0 ≤ u2 ^ 2 := sq_nonneg u2
          have hid : d ^ 2 = (u1 - 4) ^ 2 + u2 ^ 2 := by rw [hsq, hyL0, hu2]
          have hpos1 : 0 < 1 - u1 := by linarith only [hu1_lt_one]
          have hpos7 : 0 < 7 - u1 := by linarith only [hu1_lt_one]
          have hsq4 : (u1 - 4) ^ 2 - 9 = (1 - u1) * (7 - u1) := by ring
          have hpos4 : 0 < (1 - u1) * (7 - u1) := by positivity
          linarith only [hid, hs, hsq4, hpos4]
        have hd_nonneg : 0 ≤ d := le_of_lt hd_pos
        nlinarith only [h2, hd_nonneg]
      rw [abs_of_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hd_ge1 (by positivity)))]
      field_simp [hd_pos.ne']
    have hd_lt : d < 5 - 2 * u1 := by
      have hsq := plane_dist_sq yL ex1CenterR
      have hyL0 : yL 0 - 2 = u1 - 4 := by linarith only [hu1]
      rw [hd] at hsq
      simp only [ex1CenterR, mkPlane_apply_zero, mkPlane_apply_one] at hsq
      have hcmp : d ^ 2 < (5 - 2 * u1) ^ 2 := by
        have hpos1 : 0 < 1 - u1 := by linarith only [hu1_lt_one]
        have hpos2 : 0 < 2 - u1 := by linarith only [hu1_lt_one]
        have hprod : 0 < 4 * (1 - u1) * (2 - u1) := by positivity
        have hid : (5 - 2 * u1) ^ 2 - ((u1 - 4) ^ 2 + u2 ^ 2) =
            4 * (1 - u1) * (2 - u1) + (1 - (u1 ^ 2 + u2 ^ 2)) := by ring
        rw [hsq, hyL0, hu2]
        linarith only [hu1_sq, hprod, hid]
      have hd_nonneg : 0 ≤ d := le_of_lt hd_pos
      have hrhs_nonneg : 0 ≤ 5 - 2 * u1 := by linarith only [hu1_lt_one]
      nlinarith only [hcmp, hd_nonneg, hrhs_nonneg]
    linarith only [hinf_eq, hinf_le, hd_lt, hdist_ge]

/-- Consequently, $A_F(1) \not\subseteq \frac{1}{2} F(1-) \oplus \frac{1}{2} F(1+)$. -/
theorem not_limitSet_subset_example1F :
    ¬ (limitSet example1F 0 2 1 ⊆
      metricLinearComb2 (1 / 2 : ℝ) (1 / 2 : ℝ)
        (leftLimOn example1F 1) (rightLimOn example1F 1)) :=
  fun hsub ↦ midpoint_not_mem_metricLinearComb2_example1F (hsub midpoint_mem_limitSet_example1F)

/-- The modified map $\widetilde{F}$ lies in $\mathcal{F}[0, 2]$ and satisfies both Property 1 and
Property 2 at $\xi = 1$, hence $A_{\widetilde{F}}(1) = \frac{1}{2}\widetilde{F}(1-) \oplus
\frac{1}{2}\widetilde{F}(1+)$. -/
theorem limitSet_example1FTilde_eq :
    IsInClassF example1FTilde 0 2 ∧
    HasProperty1 example1FTilde 1 ∧
    HasProperty2 example1FTilde 0 2 1 ∧
    limitSet example1FTilde 0 2 1 =
      metricLinearComb2 (1 / 2 : ℝ) (1 / 2 : ℝ)
        (leftLimOn example1FTilde 1) (rightLimOn example1FTilde 1) := by
  have hL : leftLimOn example1FTilde 1 = ex1BallL := by
    refine tendsto_nhds_unique (tendsto_nhds_limUnder ⟨ex1BallL, ?_⟩) ?_
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1)
      simp [example1FTilde, ht]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1)
      simp [example1FTilde, ht]
  have hR : rightLimOn example1FTilde 1 = ex1BallR := by
    refine tendsto_nhds_unique (tendsto_nhds_limUnder ⟨ex1BallR, ?_⟩) ?_
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
      have h1 : ¬ t < 1 := not_lt.mpr ht.le
      have h2 : t ≠ 1 := ne_of_gt ht
      simp [example1FTilde, h1, h2]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
      have h1 : ¬ t < 1 := not_lt.mpr ht.le
      have h2 : t ≠ 1 := ne_of_gt ht
      simp [example1FTilde, h1, h2]
  have hF : IsInClassF example1FTilde 0 2 := by
    refine ⟨by norm_num, ?_, ?_⟩
    · have hle := eVariationOn_piecewise_point_le (f := example1FTilde) (a := 0) (b := 2) (xi := 1)
        (yL := ex1BallL) (yM := ex1TildeMidSet) (yR := ex1BallR)
        (by norm_num) (by norm_num)
        (fun t ht ↦ by simp [example1FTilde, ht.2])
        (by simp [example1FTilde])
        (fun t ht ↦ by
          have h1 : ¬ t < 1 := not_lt.mpr ht.1.le
          have h2 : t ≠ 1 := ne_of_gt ht.1
          simp [example1FTilde, h1, h2])
      exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨edist_ne_top _ _, edist_ne_top _ _⟩) hle
    · have hsub : svfGraph example1FTilde 0 2 =
          (Icc (0 : ℝ) 1 ×ˢ (ex1BallL : Set Plane)) ∪
          (Icc (1 : ℝ) 2 ×ˢ (ex1BallR : Set Plane)) := by
        ext ⟨t, y⟩
        simp only [mem_svfGraph_iff, mem_union, mem_prod, mem_Icc]
        constructor
        · rintro ⟨⟨ht0, ht2⟩, hy⟩
          rcases lt_trichotomy t 1 with hlt | rfl | hgt
          · simp only [example1FTilde, hlt, ↓reduceIte] at hy
            exact Or.inl ⟨⟨ht0, hlt.le⟩, hy⟩
          · simp only [example1FTilde, lt_irrefl, ↓reduceIte, ex1TildeMidSet,
              coe_mkNonemptyCompacts, mem_union] at hy
            rcases hy with hyL | hyR
            · exact Or.inl ⟨⟨ht0, le_rfl⟩, hyL⟩
            · exact Or.inr ⟨⟨le_rfl, ht2⟩, hyR⟩
          · have h1 : ¬ t < 1 := not_lt.mpr hgt.le
            have h2 : t ≠ 1 := ne_of_gt hgt
            simp only [example1FTilde, h1, h2, ↓reduceIte] at hy
            exact Or.inr ⟨⟨hgt.le, ht2⟩, hy⟩
        · rintro (⟨⟨ht0, ht1⟩, hy⟩ | ⟨⟨ht1, ht2⟩, hy⟩)
          · refine ⟨⟨ht0, ht1.trans (by norm_num)⟩, ?_⟩
            rcases lt_or_eq_of_le ht1 with hlt | rfl
            · simpa [example1FTilde, hlt] using hy
            · simp only [example1FTilde, lt_irrefl, ↓reduceIte, ex1TildeMidSet,
                coe_mkNonemptyCompacts, mem_union]
              exact Or.inl hy
          · refine ⟨⟨(by norm_num : (0 : ℝ) ≤ 1).trans ht1, ht2⟩, ?_⟩
            rcases lt_or_eq_of_le ht1 with hgt | rfl
            · have h1 : ¬ t < 1 := not_lt.mpr hgt.le
              have h2 : t ≠ 1 := ne_of_gt hgt
              simpa [example1FTilde, h1, h2] using hy
            · simp only [example1FTilde, lt_irrefl, ↓reduceIte, ex1TildeMidSet,
                coe_mkNonemptyCompacts, mem_union]
              exact Or.inr hy
      rw [hsub]
      exact (isCompact_Icc.prod ex1BallL.isCompact).union (isCompact_Icc.prod ex1BallR.isCompact)
  have hp1 : HasProperty1 example1FTilde 1 := by
    rw [hasProperty1_iff, hL, hR]
    simp [example1FTilde, ex1TildeMidSet]
  have hp2 : HasProperty2 example1FTilde 0 2 1 := by
    rw [hasProperty2_iff, hL, hR]
    rintro ⟨yL, yR⟩ hp
    refine ⟨fun n ↦ 1 - 1 / ((n : ℝ) + 2), fun n ↦ 1 + 1 / ((n : ℝ) + 2),
      fun _ ↦ yL, fun _ ↦ yR, fun n ↦ ?_, ?_, ?_, tendsto_const_nhds, tendsto_const_nhds⟩
    · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have hlt1 : 1 / ((n : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      have hxm_lt : 1 - 1 / ((n : ℝ) + 2) < 1 := by linarith
      have hxp_gt : 1 < 1 + 1 / ((n : ℝ) + 2) := by linarith
      have hxp_ne : 1 + 1 / ((n : ℝ) + 2) ≠ 1 := ne_of_gt hxp_gt
      have hxp_not_lt : ¬ (1 + 1 / ((n : ℝ) + 2) < 1) := not_lt.mpr hxp_gt.le
      refine ⟨⟨by linarith, hxm_lt⟩, ⟨hxp_gt, by linarith⟩, ?_⟩
      simp only [example1FTilde, hxm_lt, hxp_not_lt, hxp_ne, ↓reduceIte]
      exact hp
    · have hdiv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
      simpa [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
    · have hdiv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
      simpa [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hdiv
  exact ⟨hF, hp1, hp2, theorem_mainResult hF ⟨by norm_num, by norm_num⟩ hp1 hp2⟩

end Example1

end

end Papers.arxiv_2304_12375
