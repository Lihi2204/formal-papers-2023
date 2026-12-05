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

public import «Papers».arxiv_2304_12375.Example1

/-!
# Section 4 Second Counterexample (`[BDFM:2021]`, Example 7.4) and Proposition 3.2 Erratum

This module formalizes the second worked example from Section 4 of `arXiv:2304.12375` (originally
Example 7.4 of Berdysheva, Dyn, Farkhi, and Mokhov, *J. Fourier Anal. Appl.* 27 (2021), Paper 17),
together with its positive modification $\widetilde{G}$ and a compiling counterexample to an
intermediate graph-compactness assertion in the proof of Proposition 3.2
(`Propos_RightContSelections`):

1. **Second Example (`example2G` and `example2GTilde` on $[0, 2] \subset \mathbb{R}$ into
   $\mathbb{R}$ at $\xi = 1$)**:
   - $G(t) = \{-\frac{1}{4}, 0, \frac{1}{4}\}$ on $[0, 1)$,
     $\{-1, -\frac{1}{4}, 0, \frac{1}{4}, 1\}$ at $t = 1$, and $\{t - 2, t\}$ on $(1, 2]$.
   - $G \in \mathcal{F}[0, 2]$ (`isInClassF_example2G`), satisfies Property 1 at $\xi = 1$
     (`hasProperty1_example2G`), fails Property 2 at $\xi = 1$ (`not_hasProperty2_example2G`),
     and satisfies $\frac{1}{2} \in (\frac{1}{2} G(1-) \oplus \frac{1}{2} G(1+)) \setminus A_G(1)$
     (`not_metricLinearComb2_subset_example2G`).
   - Replacing $\{t - 2, t\}$ on $(1, 2]$ by $\{-1, 1\}$ yields
     $\widetilde{G} \in \mathcal{F}[0, 2]$ satisfying both Property 1 and Property 2, so
     `theorem_mainResult` gives
     $A_{\widetilde{G}}(1) = \frac{1}{2}\widetilde{G}(1-) \oplus \frac{1}{2}\widetilde{G}(1+)$
     (`limitSet_example2GTilde_eq`).

2. **Proposition 3.2 Proof-Step Counterexample (`erratumStepSVF`)**:
   - For $F(t) = \{0\}$ on $[0, 1)$, $\{0, 1\}$ at $t = 1$, and $\{1\}$ on $(1, 2]$, we have
     $F \in \mathcal{F}[0, 2]$ (`isInClassF_erratumStepSVF`), $F(1-) = \{0\}$, and $F(1+) = \{1\}$,
     yet neither $\widetilde{F}^- = \mathrm{update}\ F\ 1\ F(1-)$ nor
     $\widetilde{F}^+ = \mathrm{update}\ F\ 1\ F(1+)$ has a compact graph
     (`not_isCompact_svfGraph_update_left` and `not_isCompact_svfGraph_update_right`).
-/

open Filter Set Topology

namespace Papers.arxiv_2304_12375

public section

/-! ### Example 2 (`[BDFM:2021]`, Example 7.4): Property 1 without Property 2 -/

section Example2

/-- Left value $\{-\frac{1}{4}, 0, \frac{1}{4}\}$. -/
noncomputable def ex2SetL : TopologicalSpace.NonemptyCompacts ℝ :=
  mkNonemptyCompacts ({-1 / 4, 0, 1 / 4} : Set ℝ)
    ⟨0, Or.inr (Or.inl rfl)⟩
    ((isCompact_singleton.insert (0 : ℝ)).insert (-1 / 4))

/-- Jump value $\{-1, -\frac{1}{4}, 0, \frac{1}{4}, 1\}$ at $\xi = 1$. -/
noncomputable def ex2SetM : TopologicalSpace.NonemptyCompacts ℝ :=
  mkNonemptyCompacts ({-1, -1 / 4, 0, 1 / 4, 1} : Set ℝ)
    ⟨0, Or.inr (Or.inr (Or.inl rfl))⟩
    ((((isCompact_singleton.insert (1 / 4 : ℝ)).insert 0).insert (-1 / 4)).insert (-1))

/-- Right value $\{t - 2, t\}$ for $t \in (1, 2]$. -/
noncomputable def ex2SetR (t : ℝ) : TopologicalSpace.NonemptyCompacts ℝ :=
  mkNonemptyCompacts ({t - 2, t} : Set ℝ)
    ⟨t, Or.inr rfl⟩
    (isCompact_singleton.insert (t - 2))

/-- Constant right value $\{-1, 1\}$ for the modified map $\widetilde{G}$. -/
noncomputable def ex2TildeSetR : TopologicalSpace.NonemptyCompacts ℝ :=
  mkNonemptyCompacts ({-1, 1} : Set ℝ)
    ⟨1, Or.inr rfl⟩
    (isCompact_singleton.insert (-1))

/-- Second example $G : [0, 2] \to \mathcal{K}(\mathbb{R})$ from Section 4 (`[BDFM:2021]`,
Example 7.4) with jump point $\xi = 1$. -/
noncomputable def example2G (t : ℝ) : TopologicalSpace.NonemptyCompacts ℝ :=
  if t < 1 then ex2SetL else if t = 1 then ex2SetM else ex2SetR t

/-- Modified set-valued map $\widetilde{G} : [0, 2] \to \mathcal{K}(\mathbb{R})$ obtained by
replacing $\{t - 2, t\}$ on $(1, 2]$ by $\{-1, 1\}$. -/
noncomputable def example2GTilde (t : ℝ) : TopologicalSpace.NonemptyCompacts ℝ :=
  if t < 1 then ex2SetL else if t = 1 then ex2SetM else ex2TildeSetR

private lemma dist_ex2SetR_le {u v : ℝ} : dist (ex2SetR u) (ex2SetR v) ≤ |u - v| := by
  rw [TopologicalSpace.NonemptyCompacts.dist_eq]
  refine Metric.hausdorffDist_le_of_infDist (abs_nonneg _) (fun x hx ↦ ?_) (fun y hy ↦ ?_)
  · change x ∈ ({u - 2, u} : Set ℝ) at hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · refine (Metric.infDist_le_dist_of_mem (y := v - 2)
        (by change v - 2 ∈ ({v - 2, v} : Set ℝ); simp)).trans_eq ?_
      rw [Real.dist_eq]
      congr 1
      ring
    · refine (Metric.infDist_le_dist_of_mem (y := v)
        (by change v ∈ ({v - 2, v} : Set ℝ); simp)).trans_eq ?_
      rw [Real.dist_eq]
  · change y ∈ ({v - 2, v} : Set ℝ) at hy
    simp only [mem_insert_iff, mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · refine (Metric.infDist_le_dist_of_mem (y := u - 2)
        (by change u - 2 ∈ ({u - 2, u} : Set ℝ); simp)).trans_eq ?_
      rw [Real.dist_eq, abs_sub_comm]
      congr 1
      ring
    · refine (Metric.infDist_le_dist_of_mem (y := u)
        (by change u ∈ ({u - 2, u} : Set ℝ); simp)).trans_eq ?_
      rw [Real.dist_eq, abs_sub_comm]

/-- Left limit $G(1-) = \{-\frac{1}{4}, 0, \frac{1}{4}\}$. -/
theorem leftLimOn_example2G : leftLimOn example2G 1 = ex2SetL := by
  refine tendsto_nhds_unique (tendsto_nhds_limUnder ⟨ex2SetL, ?_⟩) ?_
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1)
    simp [example2G, ht]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1)
    simp [example2G, ht]

/-- Right limit $G(1+) = \{-1, 1\}$. -/
theorem rightLimOn_example2G : rightLimOn example2G 1 = ex2TildeSetR := by
  have hlim : Tendsto example2G (𝓝[>] 1) (𝓝 ex2TildeSetR) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro eps heps
    refine ⟨eps, heps, fun t ht hdist ↦ ?_⟩
    have h1 : ¬ t < 1 := not_lt.mpr ht.le
    have h2 : t ≠ 1 := ne_of_gt ht
    have heq : example2G t = ex2SetR t := by simp [example2G, h1, h2]
    have htilde : ex2TildeSetR = ex2SetR 1 := by
      ext y
      change y ∈ ({-1, 1} : Set ℝ) ↔ y ∈ ({(1 : ℝ) - 2, 1} : Set ℝ)
      norm_num
    rw [heq, htilde]
    exact (dist_ex2SetR_le).trans_lt (by simpa [Real.dist_eq] using hdist)
  exact tendsto_nhds_unique (tendsto_nhds_limUnder ⟨ex2TildeSetR, hlim⟩) hlim

/-- $G \in \mathcal{F}[0, 2]$. -/
theorem isInClassF_example2G : IsInClassF example2G 0 2 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · have hsplit : eVariationOn example2G (Icc 0 2) =
        eVariationOn example2G (Icc 0 1) + eVariationOn example2G (Icc 1 2) := by
      have h := (eVariationOn.Icc_add_Icc (s := univ) example2G
        (a := 0) (b := 1) (c := 2) (by norm_num) (by norm_num) (mem_univ 1)).symm
      simpa only [univ_inter] using h
    change eVariationOn example2G (Icc 0 2) ≠ ⊤
    rw [hsplit]
    have hL : eVariationOn example2G (Icc 0 1) ≤ edist ex2SetL ex2SetM + edist ex2SetM ex2SetM := by
      apply iSup_le
      rintro ⟨k, u, hu_mono, hu_mem⟩
      have hstep : ∀ i ∈ Finset.range k,
          edist (example2G (u (i + 1))) (example2G (u i)) ≤
            if u i < 1 ∧ u (i + 1) = 1 then edist ex2SetL ex2SetM else 0 := by
        intro i _
        by_cases h1eq : u (i + 1) = 1
        · by_cases h0eq : u i = 1
          · simp [h0eq, h1eq]
          · have h0lt : u i < 1 := lt_of_le_of_ne (h1eq ▸ hu_mono (Nat.le_succ i)) h0eq
            rw [ite_eq_left ⟨h0lt, h1eq⟩]
            simp [example2G, h0lt, h1eq, edist_comm]
        · have h1lt : u (i + 1) < 1 := lt_of_le_of_ne (hu_mem (i + 1)).2 h1eq
          have h0lt : u i < 1 := lt_of_le_of_lt (hu_mono (Nat.le_succ i)) h1lt
          rw [ite_eq_right (fun h ↦ h1eq h.2)]
          simp [example2G, h0lt, h1lt]
      calc
        (∑ i ∈ Finset.range k, edist (example2G (u (i + 1))) (example2G (u i))) ≤
            ∑ i ∈ Finset.range k, (if u i < 1 ∧ u (i + 1) = 1 then edist ex2SetL ex2SetM else 0) :=
          Finset.sum_le_sum hstep
        _ ≤ edist ex2SetL ex2SetM + edist ex2SetM ex2SetM := by
          rw [edist_self, add_zero]
          by_cases hex : ∃ i ∈ Finset.range k, u i < 1 ∧ u (i + 1) = 1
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
    have hR : eVariationOn example2G (Icc 1 2) ≤
        edist ex2SetM (ex2SetR 1) + ENNReal.ofReal 1 := by
      apply iSup_le
      rintro ⟨k, u, hu_mono, hu_mem⟩
      have hstep : ∀ i ∈ Finset.range k,
          edist (example2G (u (i + 1))) (example2G (u i)) ≤
            (if u i = 1 ∧ 1 < u (i + 1) then edist ex2SetM (ex2SetR 1) else 0) +
              ENNReal.ofReal (u (i + 1) - u i) := by
        intro i _
        by_cases h0eq : u i = 1
        · by_cases h1eq : u (i + 1) = 1
          · simp [h0eq, h1eq]
          · have h1gt : 1 < u (i + 1) :=
              lt_of_le_of_ne (h0eq ▸ hu_mono (Nat.le_succ i)) (Ne.symm h1eq)
            rw [ite_eq_left ⟨h0eq, h1gt⟩]
            have h1 : ¬ u (i + 1) < 1 := not_lt.mpr h1gt.le
            have h2 : u (i + 1) ≠ 1 := ne_of_gt h1gt
            simp only [h0eq, example2G, lt_irrefl, ↓reduceIte, h1, h2]
            calc
              edist (ex2SetR (u (i + 1))) ex2SetM ≤
                  edist (ex2SetR (u (i + 1))) (ex2SetR 1) + edist (ex2SetR 1) ex2SetM :=
                edist_triangle _ _ _
              _ ≤ edist ex2SetM (ex2SetR 1) + ENNReal.ofReal (u (i + 1) - 1) := by
                rw [add_comm, edist_comm (ex2SetR 1) ex2SetM]
                refine add_le_add le_rfl ?_
                rw [edist_dist]
                exact ENNReal.ofReal_le_ofReal
                  ((dist_ex2SetR_le).trans_eq (abs_of_nonneg (sub_nonneg.mpr h1gt.le)))
        · have h0gt : 1 < u i := lt_of_le_of_ne (hu_mem i).1 (Ne.symm h0eq)
          have h1gt : 1 < u (i + 1) := lt_of_lt_of_le h0gt (hu_mono (Nat.le_succ i))
          rw [ite_eq_right (fun h ↦ h0eq h.1), zero_add]
          have h0a : ¬ u i < 1 := not_lt.mpr h0gt.le
          have h1a : ¬ u (i + 1) < 1 := not_lt.mpr h1gt.le
          have h1b : u (i + 1) ≠ 1 := ne_of_gt h1gt
          simp only [example2G, h0a, h0eq, h1a, h1b, ↓reduceIte]
          rw [edist_dist]
          exact ENNReal.ofReal_le_ofReal
            ((dist_ex2SetR_le).trans_eq (abs_of_nonneg (sub_nonneg.mpr (hu_mono (Nat.le_succ i)))))
      calc
        (∑ i ∈ Finset.range k, edist (example2G (u (i + 1))) (example2G (u i))) ≤
            ∑ i ∈ Finset.range k,
              ((if u i = 1 ∧ 1 < u (i + 1) then edist ex2SetM (ex2SetR 1) else 0) +
                ENNReal.ofReal (u (i + 1) - u i)) :=
          Finset.sum_le_sum hstep
        _ = (∑ i ∈ Finset.range k,
              (if u i = 1 ∧ 1 < u (i + 1) then edist ex2SetM (ex2SetR 1) else 0)) +
            (∑ i ∈ Finset.range k, ENNReal.ofReal (u (i + 1) - u i)) :=
          Finset.sum_add_distrib
        _ ≤ edist ex2SetM (ex2SetR 1) + ENNReal.ofReal 1 := by
          refine add_le_add ?_ ?_
          · by_cases hex : ∃ i ∈ Finset.range k, u i = 1 ∧ 1 < u (i + 1)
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
              rw [Finset.sum_eq_zero fun i hi ↦
                ite_eq_right fun h ↦ not_le_of_gt h.2 (hex i hi h.1)]
              exact zero_le
          · rw [← ENNReal.ofReal_sum_of_nonneg
              (fun i _ ↦ sub_nonneg.mpr (hu_mono (Nat.le_succ i))), Finset.sum_range_sub]
            rcases Nat.eq_zero_or_pos k with rfl | hk_pos
            · simp
            · exact ENNReal.ofReal_le_ofReal (by linarith [(hu_mem k).2, (hu_mem 0).1])
    exact ENNReal.add_ne_top.mpr
      ⟨ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨edist_ne_top _ _, edist_ne_top _ _⟩) hL,
        ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨edist_ne_top _ _, ENNReal.ofReal_ne_top⟩) hR⟩
  · have hsub : svfGraph example2G 0 2 =
        (Icc (0 : ℝ) 1 ×ˢ (ex2SetL : Set ℝ)) ∪
        ({(1 : ℝ)} ×ˢ (ex2SetM : Set ℝ)) ∪
        ((fun t : ℝ ↦ (t, t - 2)) '' Icc 1 2) ∪
        ((fun t : ℝ ↦ (t, t)) '' Icc 1 2) := by
      ext ⟨t, y⟩
      simp only [mem_svfGraph_iff, mem_union, mem_prod, mem_Icc, mem_singleton_iff, mem_image]
      constructor
      · rintro ⟨⟨ht0, ht2⟩, hy⟩
        rcases lt_trichotomy t 1 with hlt | rfl | hgt
        · simp only [example2G, hlt, ↓reduceIte] at hy
          exact Or.inl (Or.inl (Or.inl ⟨⟨ht0, hlt.le⟩, hy⟩))
        · simp only [example2G, lt_irrefl, ↓reduceIte] at hy
          exact Or.inl (Or.inl (Or.inr ⟨rfl, hy⟩))
        · have h1 : ¬ t < 1 := not_lt.mpr hgt.le
          have h2 : t ≠ 1 := ne_of_gt hgt
          simp only [example2G, h1, h2, ↓reduceIte] at hy
          change y ∈ ({t - 2, t} : Set ℝ) at hy
          simp only [mem_insert_iff, mem_singleton_iff] at hy
          rcases hy with hy1 | hy2
          · exact Or.inl (Or.inr ⟨t, ⟨hgt.le, ht2⟩, Prod.ext rfl hy1.symm⟩)
          · exact Or.inr ⟨t, ⟨hgt.le, ht2⟩, Prod.ext rfl hy2.symm⟩
      · rintro (((⟨⟨ht0, ht1⟩, hy⟩ | ⟨rfl, hy⟩) | ⟨s, ⟨hs1, hs2⟩, hpair⟩) | ⟨s, ⟨hs1, hs2⟩, hpair⟩)
        · refine ⟨⟨ht0, ht1.trans (by norm_num)⟩, ?_⟩
          rcases lt_or_eq_of_le ht1 with hlt | rfl
          · simpa [example2G, hlt] using hy
          · simp only [example2G, lt_irrefl, ↓reduceIte, ex2SetM, ex2SetL] at hy ⊢
            change y ∈ ({-1 / 4, 0, 1 / 4} : Set ℝ) at hy
            change y ∈ ({-1, -1 / 4, 0, 1 / 4, 1} : Set ℝ)
            simp only [mem_insert_iff, mem_singleton_iff] at hy ⊢
            rcases hy with rfl | rfl | rfl <;> simp
        · refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
          simpa [example2G] using hy
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
          refine ⟨⟨(by norm_num : (0 : ℝ) ≤ 1).trans hs1, hs2⟩, ?_⟩
          rcases lt_or_eq_of_le hs1 with hgt | rfl
          · have h1 : ¬ s < 1 := not_lt.mpr hgt.le
            have h2 : s ≠ 1 := ne_of_gt hgt
            simp only [example2G, h1, h2, ↓reduceIte]
            change s - 2 ∈ ({s - 2, s} : Set ℝ)
            simp
          · simp only [example2G, lt_irrefl, ↓reduceIte]
            change (1 - 2 : ℝ) ∈ ({-1, -1 / 4, 0, 1 / 4, 1} : Set ℝ)
            norm_num
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
          refine ⟨⟨(by norm_num : (0 : ℝ) ≤ 1).trans hs1, hs2⟩, ?_⟩
          rcases lt_or_eq_of_le hs1 with hgt | rfl
          · have h1 : ¬ s < 1 := not_lt.mpr hgt.le
            have h2 : s ≠ 1 := ne_of_gt hgt
            simp only [example2G, h1, h2, ↓reduceIte]
            change s ∈ ({s - 2, s} : Set ℝ)
            simp
          · simp only [example2G, lt_irrefl, ↓reduceIte]
            change (1 : ℝ) ∈ ({-1, -1 / 4, 0, 1 / 4, 1} : Set ℝ)
            simp
    rw [hsub]
    exact (((isCompact_Icc.prod ex2SetL.isCompact).union
      (isCompact_singleton.prod ex2SetM.isCompact)).union
      (isCompact_Icc.image (by fun_prop))).union
      (isCompact_Icc.image (by fun_prop))

/-- $G$ satisfies Property 1 at $\xi = 1$. -/
theorem hasProperty1_example2G : HasProperty1 example2G 1 := by
  rw [hasProperty1_iff, leftLimOn_example2G, rightLimOn_example2G]
  ext y
  simp only [example2G, lt_irrefl, ↓reduceIte]
  change y ∈ ({-1, -1 / 4, 0, 1 / 4, 1} : Set ℝ) ↔
    y ∈ ({-1 / 4, 0, 1 / 4} : Set ℝ) ∪ ({-1, 1} : Set ℝ)
  simp only [mem_union, mem_insert_iff, mem_singleton_iff]
  tauto

/-- $\frac{1}{2} \in \frac{1}{2} G(1-) \oplus \frac{1}{2} G(1+)$. -/
theorem half_mem_metricLinearComb2_example2G :
    (1 / 2 : ℝ) ∈ metricLinearComb2 (1 / 2 : ℝ) (1 / 2 : ℝ)
      (leftLimOn example2G 1) (rightLimOn example2G 1) := by
  rw [leftLimOn_example2G, rightLimOn_example2G, mem_metricLinearComb2_iff]
  refine ⟨0, 1, mem_metricPairs_iff.mpr ⟨?_, ?_, Or.inr (mem_metricProj_iff.mpr ⟨?_, ?_⟩)⟩, ?_⟩
  · change (0 : ℝ) ∈ ({-1 / 4, 0, 1 / 4} : Set ℝ); simp
  · change (1 : ℝ) ∈ ({-1, 1} : Set ℝ); simp
  · change (1 : ℝ) ∈ ({-1, 1} : Set ℝ); simp
  · refine le_antisymm ?_ ?_
    · refine (Metric.le_infDist ex2TildeSetR.nonempty).mpr fun y hy ↦ ?_
      change y ∈ ({-1, 1} : Set ℝ) at hy
      simp only [mem_insert_iff, mem_singleton_iff] at hy
      rcases hy with rfl | rfl <;> norm_num [Real.dist_eq]
    · exact Metric.infDist_le_dist_of_mem (by change (1 : ℝ) ∈ ({-1, 1} : Set ℝ); simp)
  · norm_num

/-- $G$ does NOT satisfy Property 2 at $\xi = 1$. -/
theorem not_hasProperty2_example2G : ¬ HasProperty2 example2G 0 2 1 := by
  rw [hasProperty2_iff, leftLimOn_example2G, rightLimOn_example2G]
  intro hsub
  have hp01 : ((0 : ℝ), (1 : ℝ)) ∈ metricPairs (ex2SetL : Set ℝ) (ex2TildeSetR : Set ℝ) := by
    rw [mem_metricPairs_iff]
    refine ⟨by change (0 : ℝ) ∈ ({-1 / 4, 0, 1 / 4} : Set ℝ); simp,
      by change (1 : ℝ) ∈ ({-1, 1} : Set ℝ); simp,
      Or.inr (mem_metricProj_iff.mpr
        ⟨by change (1 : ℝ) ∈ ({-1, 1} : Set ℝ); simp, ?_⟩)⟩
    refine le_antisymm ?_ ?_
    · refine (Metric.le_infDist ex2TildeSetR.nonempty).mpr fun y hy ↦ ?_
      change y ∈ ({-1, 1} : Set ℝ) at hy
      simp only [mem_insert_iff, mem_singleton_iff] at hy
      rcases hy with rfl | rfl <;> norm_num [Real.dist_eq]
    · exact Metric.infDist_le_dist_of_mem (by change (1 : ℝ) ∈ ({-1, 1} : Set ℝ); simp)
  obtain ⟨xm, xp, ym, yp, hmem, _, hxp_lim, hym_lim, hyp_lim⟩ := hsub ((0 : ℝ), (1 : ℝ)) hp01
  have hev_xp : ∀ᶠ n in atTop, dist (xp n) 1 < 1 / 4 :=
    hxp_lim (Metric.ball_mem_nhds 1 (by norm_num))
  have hev_ym : ∀ᶠ n in atTop, dist (ym n) 0 < 1 / 4 :=
    hym_lim (Metric.ball_mem_nhds 0 (by norm_num))
  have hev_yp : ∀ᶠ n in atTop, dist (yp n) 1 < 1 / 4 :=
    hyp_lim (Metric.ball_mem_nhds 1 (by norm_num))
  obtain ⟨n, hdxp, hdym, hdyp⟩ := (hev_xp.and (hev_ym.and hev_yp)).exists
  obtain ⟨⟨_, hxm_lt⟩, ⟨hxp_gt, _⟩, hpair⟩ := hmem n
  obtain ⟨hym_mem, hyp_mem, hproj⟩ := mem_metricPairs_iff.mp hpair
  simp only [example2G, hxm_lt, ↓reduceIte] at hym_mem
  change ym n ∈ ({-1 / 4, 0, 1 / 4} : Set ℝ) at hym_mem
  simp only [mem_insert_iff, mem_singleton_iff] at hym_mem
  have hym_eq : ym n = 0 := by
    rw [Real.dist_eq, sub_zero, abs_lt] at hdym
    rcases hym_mem with h | h | h <;> linarith
  have h1 : ¬ xp n < 1 := not_lt.mpr hxp_gt.le
  have h2 : xp n ≠ 1 := ne_of_gt hxp_gt
  simp only [example2G, h1, h2, ↓reduceIte] at hyp_mem
  change yp n ∈ ({xp n - 2, xp n} : Set ℝ) at hyp_mem
  simp only [mem_insert_iff, mem_singleton_iff] at hyp_mem
  have hyp_eq : yp n = xp n := by
    rw [Real.dist_eq, abs_lt] at hdxp hdyp
    rcases hyp_mem with h | h
    · linarith
    · exact h
  rw [hym_eq, hyp_eq] at hproj
  rcases hproj with hL | hR
  · have heq := (mem_metricProj_iff.mp hL).2
    dsimp only at heq
    have hle : Metric.infDist (xp n) (example2G (xm n) : Set ℝ) ≤ dist (xp n) (1 / 4) :=
      Metric.infDist_le_dist_of_mem (by
        simp only [example2G, hxm_lt, ↓reduceIte]
        change (1 / 4 : ℝ) ∈ ({-1 / 4, 0, 1 / 4} : Set ℝ); simp)
    rw [Real.dist_eq, abs_lt] at hdxp
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)] at heq
    rw [Real.dist_eq, abs_of_pos (by linarith)] at hle
    linarith
  · have heq := (mem_metricProj_iff.mp hR).2
    dsimp only at heq
    have hle : Metric.infDist (0 : ℝ) (example2G (xp n) : Set ℝ) ≤ dist (0 : ℝ) (xp n - 2) :=
      Metric.infDist_le_dist_of_mem (by
        simp only [example2G, h1, h2, ↓reduceIte]
        change xp n - 2 ∈ ({xp n - 2, xp n} : Set ℝ); simp)
    rw [Real.dist_eq, abs_lt] at hdxp
    rw [Real.dist_eq, zero_sub, abs_of_neg (by linarith), neg_neg] at heq
    rw [Real.dist_eq, zero_sub, abs_of_nonneg (by linarith)] at hle
    linarith

/-- No metric selection $s$ of $G$ has $\frac{1}{2}(s(1-) + s(1+)) = \frac{1}{2}$, hence
$\frac{1}{2} \notin A_G(1)$. -/
theorem half_not_mem_limitSet_example2G :
    (1 / 2 : ℝ) ∉ limitSet example2G 0 2 1 := by
  rw [mem_limitSet_iff]
  rintro ⟨s, hs, hmid⟩
  have hlimL : leftLimOn s 1 ∈ (ex2SetL : Set ℝ) := by
    rw [← leftLimOn_example2G,
      propos_rightContSelections_left isInClassF_example2G ⟨by norm_num, by norm_num⟩]
    exact ⟨s, hs, rfl⟩
  have hlimR : rightLimOn s 1 ∈ (ex2TildeSetR : Set ℝ) := by
    rw [← rightLimOn_example2G,
      propos_rightContSelections_right isInClassF_example2G ⟨by norm_num, by norm_num⟩]
    exact ⟨s, hs, rfl⟩
  change leftLimOn s 1 ∈ ({-1 / 4, 0, 1 / 4} : Set ℝ) at hlimL
  change rightLimOn s 1 ∈ ({-1, 1} : Set ℝ) at hlimR
  simp only [mem_insert_iff, mem_singleton_iff] at hlimL hlimR
  have hsum : leftLimOn s 1 + rightLimOn s 1 = 1 := by
    simp only [smul_eq_mul] at hmid; linarith
  have hsL_eq : leftLimOn s 1 = 0 := by
    rcases hlimL with h1 | h1 | h1 <;> rcases hlimR with h2 | h2 <;> linarith
  have hsR_eq : rightLimOn s 1 = 1 := by linarith
  obtain ⟨-, chi, phi, hchain, hmesh, hconv⟩ := isMetricSelection_iff.mp hs
  have hs_bv : BoundedVariationOn s (Icc 0 2) :=
    (result_metrSel_inheritVariation isInClassF_example2G hs).1
  have htL := tendsto_leftLimOn hs_bv ⟨(by norm_num : (0 : ℝ) < 1), (by norm_num : (1 : ℝ) ≤ 2)⟩
  have htR := tendsto_rightLimOn hs_bv ⟨(by norm_num : (0 : ℝ) ≤ 1), (by norm_num : (1 : ℝ) < 2)⟩
  rw [hsL_eq] at htL
  rw [hsR_eq] at htR
  obtain ⟨dL, hdL_pos, hdL⟩ := Metric.tendsto_nhdsWithin_nhds.mp htL (1 / 8) (by norm_num)
  obtain ⟨dR, hdR_pos, hdR⟩ := Metric.tendsto_nhdsWithin_nhds.mp htR (1 / 8) (by norm_num)
  let delta := min (dL / 2) (min (dR / 2) (1 / 8 : ℝ))
  have hdelta_pos : 0 < delta :=
    lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  let xL := 1 - delta
  let xR := 1 + delta
  have hxL_ab : xL ∈ Icc (0 : ℝ) 2 := by
    dsimp [xL, delta]
    have h1 := min_le_right (dL / 2) (min (dR / 2) (1 / 8 : ℝ))
    have h2 := min_le_right (dR / 2) (1 / 8 : ℝ)
    exact ⟨by linarith, by linarith⟩
  have hxR_ab : xR ∈ Icc (0 : ℝ) 2 := by
    dsimp [xR, delta]
    have h1 := min_le_right (dL / 2) (min (dR / 2) (1 / 8 : ℝ))
    have h2 := min_le_right (dR / 2) (1 / 8 : ℝ)
    exact ⟨by linarith, by linarith⟩
  have hs_xL : |s xL| < 1 / 8 := by
    have h := hdL (sub_lt_self 1 hdelta_pos) (by
      rw [Real.dist_eq, abs_of_neg (by linarith), neg_sub]
      have : 1 - xL = delta := sub_sub_cancel 1 delta
      rw [this]
      dsimp [delta]
      linarith [min_le_left (dL / 2) (min (dR / 2) (1 / 8 : ℝ))])
    simpa [Real.dist_eq] using h
  have hs_xR : |s xR - 1| < 1 / 8 := by
    have h := hdR (lt_add_of_pos_right 1 hdelta_pos) (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hdelta_pos]
      dsimp [delta]
      linarith [min_le_right (dL / 2) (min (dR / 2) (1 / 8 : ℝ)),
        min_le_left (dR / 2) (1 / 8 : ℝ)])
    simpa [Real.dist_eq] using h
  have hev_mesh : ∀ᶠ k in atTop, mesh (chi k) < delta / 2 := by
    filter_upwards [hmesh (Metric.ball_mem_nhds 0 (half_pos hdelta_pos))] with k hk
    change mesh (chi k) ∈ Metric.ball 0 (delta / 2) at hk
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hk
    exact (le_abs_self _).trans_lt hk
  have hev_cL : ∀ᶠ k in atTop, |chainFunc (chi k) (phi k) xL - s xL| < 1 / 8 := by
    filter_upwards [(hconv xL hxL_ab)
      (Metric.ball_mem_nhds (s xL) (ε := 1 / 8) (by norm_num))] with k hk
    change chainFunc (chi k) (phi k) xL ∈ Metric.ball (s xL) (1 / 8) at hk
    rwa [Metric.mem_ball, Real.dist_eq] at hk
  have hev_cR : ∀ᶠ k in atTop, |chainFunc (chi k) (phi k) xR - s xR| < 1 / 8 := by
    filter_upwards [(hconv xR hxR_ab)
      (Metric.ball_mem_nhds (s xR) (ε := 1 / 8) (by norm_num))] with k hk
    change chainFunc (chi k) (phi k) xR ∈ Metric.ball (s xR) (1 / 8) at hk
    rwa [Metric.mem_ball, Real.dist_eq] at hk
  obtain ⟨k, hmk, hcL, hcR⟩ := (hev_mesh.and (hev_cL.and hev_cR)).exists
  obtain ⟨mL, hmL⟩ := exists_subinterval_of_mem_Ico (chi k) hxL_ab.1 (by dsimp [xL]; linarith)
  obtain ⟨mR, hmR⟩ := exists_subinterval_of_mem_Ico (chi k) hxR_ab.1 (by
    dsimp [xR, delta]
    have h1 := min_le_right (dL / 2) (min (dR / 2) (1 / 8 : ℝ))
    have h2 := min_le_right (dR / 2) (1 / 8 : ℝ)
    linarith)
  have hstep_le : ∀ idx : Fin (chi k).n,
      (chi k).pts idx.succ - (chi k).pts idx.castSucc < delta / 2 := fun idx ↦
    (Finset.le_sup' (fun i : Fin (chi k).n ↦ (chi k).pts i.succ - (chi k).pts i.castSucc)
      (Finset.mem_univ idx)).trans_lt hmk
  have hxL_pt_lt : (chi k).pts mL.castSucc < 1 := lt_of_le_of_lt hmL.1 (by dsimp [xL]; linarith)
  have hxR_pt_gt : 1 < (chi k).pts mR.castSucc := by
    have := hstep_le mR
    dsimp [xR] at hmR
    linarith [hmR.2]
  have hxR_pt_lt : (chi k).pts mR.castSucc ≤ 1 + delta :=
    hmR.1.trans (by dsimp [xR]; exact le_rfl)
  have hphi_mL : phi k mL.castSucc = 0 := by
    rw [chainFunc_of_mem_Ico (chi k) (phi k) mL hmL] at hcL
    have hm := (isMetricChain_iff.mp (hchain k)).1 mL.castSucc
    simp only [example2G, hxL_pt_lt, ↓reduceIte] at hm
    change phi k mL.castSucc ∈ ({-1 / 4, 0, 1 / 4} : Set ℝ) at hm
    simp only [mem_insert_iff, mem_singleton_iff] at hm
    rw [abs_lt] at hs_xL hcL
    rcases hm with h | h | h <;> linarith
  have hphi_mR : phi k mR.castSucc = (chi k).pts mR.castSucc := by
    rw [chainFunc_of_mem_Ico (chi k) (phi k) mR hmR] at hcR
    have hm := (isMetricChain_iff.mp (hchain k)).1 mR.castSucc
    have h1 : ¬ (chi k).pts mR.castSucc < 1 := not_lt.mpr hxR_pt_gt.le
    have h2 : (chi k).pts mR.castSucc ≠ 1 := ne_of_gt hxR_pt_gt
    simp only [example2G, h1, h2, ↓reduceIte] at hm
    change phi k mR.castSucc ∈
      ({(chi k).pts mR.castSucc - 2, (chi k).pts mR.castSucc} : Set ℝ) at hm
    simp only [mem_insert_iff, mem_singleton_iff] at hm
    have hdelta_le : delta ≤ 1 / 8 :=
      (min_le_right _ _).trans (min_le_right _ _)
    rw [abs_lt] at hs_xR hcR
    rcases hm with h | h
    · linarith
    · exact h
  have hprop_L : ∀ d : ℕ, (hbd : mL.castSucc.1 + d < (chi k).n + 1) →
      (chi k).pts ⟨mL.castSucc.1 + d, hbd⟩ < 1 →
      phi k ⟨mL.castSucc.1 + d, hbd⟩ = 0 := by
    intro d
    induction d with
    | zero =>
      intro _ _
      exact hphi_mL
    | succ d ih =>
      intro hbd hpt
      have hbd0 : mL.castSucc.1 + d < (chi k).n + 1 := by omega
      have hpt0 : (chi k).pts ⟨mL.castSucc.1 + d, hbd0⟩ < 1 :=
        ((chi k).strictMono (Fin.mk_lt_mk.mpr (by omega))).trans hpt
      have h0_eq : phi k ⟨mL.castSucc.1 + d, hbd0⟩ = 0 := ih hbd0 hpt0
      let idx : Fin (chi k).n := ⟨mL.castSucc.1 + d, by omega⟩
      have hp := (isMetricChain_iff.mp (hchain k)).2 idx
      change (phi k ⟨mL.castSucc.1 + d, hbd0⟩, phi k ⟨mL.castSucc.1 + (d + 1), hbd⟩) ∈
        metricPairs (example2G ((chi k).pts ⟨mL.castSucc.1 + d, hbd0⟩) : Set ℝ)
          (example2G ((chi k).pts ⟨mL.castSucc.1 + (d + 1), hbd⟩) : Set ℝ) at hp
      rw [h0_eq] at hp
      simp only [example2G, hpt0, hpt, ↓reduceIte, mem_metricPairs_iff] at hp
      obtain ⟨_, hmem_next, hproj⟩ := hp
      change phi k ⟨mL.castSucc.1 + (d + 1), hbd⟩ ∈ ({-1 / 4, 0, 1 / 4} : Set ℝ) at hmem_next
      simp only [mem_insert_iff, mem_singleton_iff] at hmem_next
      rcases hmem_next with hval | hval | hval
      · exfalso
        rcases hproj with hL_p | hR_p
        · have heq := (mem_metricProj_iff.mp hL_p).2
          change dist (phi k ⟨mL.castSucc.1 + (d + 1), hbd⟩) 0 =
            Metric.infDist (phi k ⟨mL.castSucc.1 + (d + 1), hbd⟩)
              ({-1 / 4, 0, 1 / 4} : Set ℝ) at heq
          have hle : Metric.infDist (phi k ⟨mL.castSucc.1 + (d + 1), hbd⟩) {-1 / 4, 0, 1 / 4} ≤
              dist (phi k ⟨mL.castSucc.1 + (d + 1), hbd⟩) (-1 / 4) :=
            Metric.infDist_le_dist_of_mem (by simp)
          rw [hval] at heq hle
          norm_num [Real.dist_eq] at heq hle
          linarith
        · have heq := (mem_metricProj_iff.mp hR_p).2
          change dist (0 : ℝ) (phi k ⟨mL.castSucc.1 + (d + 1), hbd⟩) =
            Metric.infDist (0 : ℝ) ({-1 / 4, 0, 1 / 4} : Set ℝ) at heq
          have hle : Metric.infDist (0 : ℝ) {-1 / 4, 0, 1 / 4} ≤ dist (0 : ℝ) 0 :=
            Metric.infDist_le_dist_of_mem (by simp)
          rw [hval] at heq
          norm_num [Real.dist_eq] at heq hle
          linarith
      · exact hval
      · exfalso
        rcases hproj with hL_p | hR_p
        · have heq := (mem_metricProj_iff.mp hL_p).2
          change dist (phi k ⟨mL.castSucc.1 + (d + 1), hbd⟩) 0 =
            Metric.infDist (phi k ⟨mL.castSucc.1 + (d + 1), hbd⟩)
              ({-1 / 4, 0, 1 / 4} : Set ℝ) at heq
          have hle : Metric.infDist (phi k ⟨mL.castSucc.1 + (d + 1), hbd⟩) {-1 / 4, 0, 1 / 4} ≤
              dist (phi k ⟨mL.castSucc.1 + (d + 1), hbd⟩) (1 / 4) :=
            Metric.infDist_le_dist_of_mem (by simp)
          rw [hval] at heq hle
          norm_num [Real.dist_eq] at heq hle
          linarith
        · have heq := (mem_metricProj_iff.mp hR_p).2
          change dist (0 : ℝ) (phi k ⟨mL.castSucc.1 + (d + 1), hbd⟩) =
            Metric.infDist (0 : ℝ) ({-1 / 4, 0, 1 / 4} : Set ℝ) at heq
          have hle : Metric.infDist (0 : ℝ) {-1 / 4, 0, 1 / 4} ≤ dist (0 : ℝ) 0 :=
            Metric.infDist_le_dist_of_mem (by simp)
          rw [hval] at heq
          norm_num [Real.dist_eq] at heq hle
          linarith
  have hprop_R : ∀ d : ℕ, (hbd : d ≤ mR.1) →
      1 < (chi k).pts ⟨mR.1 - d, by omega⟩ →
      phi k ⟨mR.1 - d, by omega⟩ = (chi k).pts ⟨mR.1 - d, by omega⟩ := by
    intro d
    induction d with
    | zero =>
      intro _ _
      exact hphi_mR
    | succ d ih =>
      intro hbd hpt
      have hmR_lt : mR.1 < (chi k).n := mR.2
      have hbd0 : d ≤ mR.1 := by omega
      have hpt0 : 1 < (chi k).pts ⟨mR.1 - d, by omega⟩ :=
        lt_of_lt_of_le hpt ((chi k).strictMono.monotone (Fin.mk_le_mk.mpr (by omega)))
      have h0_eq : phi k ⟨mR.1 - d, by omega⟩ =
          (chi k).pts ⟨mR.1 - d, by omega⟩ := ih hbd0 hpt0
      have hpt0_le : (chi k).pts ⟨mR.1 - d, by omega⟩ ≤ 1 + delta :=
        ((chi k).strictMono.monotone (Fin.mk_le_mk.mpr (by omega))).trans hxR_pt_lt
      let idx : Fin (chi k).n := ⟨mR.1 - (d + 1), by omega⟩
      have hsucc_eq : idx.succ = ⟨mR.1 - d, by omega⟩ := by
        ext; dsimp [idx]; omega
      have hp := (isMetricChain_iff.mp (hchain k)).2 idx
      rw [hsucc_eq, h0_eq] at hp
      have h1a : ¬ (chi k).pts idx.castSucc < 1 := not_lt.mpr hpt.le
      have h1b : (chi k).pts idx.castSucc ≠ 1 := ne_of_gt hpt
      have h2a : ¬ (chi k).pts ⟨mR.1 - d, by omega⟩ < 1 := not_lt.mpr hpt0.le
      have h2b : (chi k).pts ⟨mR.1 - d, by omega⟩ ≠ 1 := ne_of_gt hpt0
      simp only [example2G, h1a, h1b, h2a, h2b, ↓reduceIte, mem_metricPairs_iff] at hp
      obtain ⟨hmem_prev, _, hproj⟩ := hp
      change phi k idx.castSucc ∈ ({(chi k).pts idx.castSucc - 2, (chi k).pts idx.castSucc} : Set ℝ)
        at hmem_prev
      simp only [mem_insert_iff, mem_singleton_iff] at hmem_prev
      rcases hmem_prev with hval | hval
      · exfalso
        have hdelta_le : delta ≤ 1 / 8 := (min_le_right _ _).trans (min_le_right _ _)
        have hstep_d := hstep_le idx
        rw [hsucc_eq] at hstep_d
        have hidx_le : idx.castSucc ≤ mR.castSucc :=
          Fin.mk_le_mk.mpr (by dsimp only [idx, Fin.val_castSucc]; omega)
        have hpt_le : (chi k).pts idx.castSucc ≤ 1 + delta :=
          ((chi k).strictMono.monotone hidx_le).trans hxR_pt_lt
        have hphi_lt : phi k idx.castSucc < -3 / 4 := by linarith
        rcases hproj with hL_p | hR_p
        · have heq := (mem_metricProj_iff.mp hL_p).2
          change dist ((chi k).pts ⟨mR.1 - d, by omega⟩) (phi k idx.castSucc) =
            Metric.infDist ((chi k).pts ⟨mR.1 - d, by omega⟩)
              ({(chi k).pts idx.castSucc - 2, (chi k).pts idx.castSucc} : Set ℝ) at heq
          have hle : Metric.infDist ((chi k).pts ⟨mR.1 - d, by omega⟩)
              {(chi k).pts idx.castSucc - 2, (chi k).pts idx.castSucc} ≤
              dist ((chi k).pts ⟨mR.1 - d, by omega⟩) ((chi k).pts idx.castSucc) :=
            Metric.infDist_le_dist_of_mem (by simp)
          have hpts_le : (chi k).pts idx.castSucc ≤ (chi k).pts ⟨mR.1 - d, by omega⟩ :=
            (chi k).strictMono.monotone
              (Fin.mk_le_mk.mpr (by dsimp only [idx, Fin.val_castSucc]; omega))
          rw [Real.dist_eq, abs_of_pos (by linarith)] at heq
          rw [Real.dist_eq, abs_of_nonneg (by linarith)] at hle
          linarith
        · have heq := (mem_metricProj_iff.mp hR_p).2
          change dist (phi k idx.castSucc) ((chi k).pts ⟨mR.1 - d, by omega⟩) =
            Metric.infDist (phi k idx.castSucc)
              ({(chi k).pts ⟨mR.1 - d, by omega⟩ - 2,
                (chi k).pts ⟨mR.1 - d, by omega⟩} : Set ℝ) at heq
          have hle : Metric.infDist (phi k idx.castSucc)
              {(chi k).pts ⟨mR.1 - d, by omega⟩ - 2, (chi k).pts ⟨mR.1 - d, by omega⟩} ≤
              dist (phi k idx.castSucc) ((chi k).pts ⟨mR.1 - d, by omega⟩ - 2) :=
            Metric.infDist_le_dist_of_mem (by simp)
          rw [Real.dist_eq, abs_of_neg (by linarith), neg_sub] at heq
          rw [Real.dist_eq] at hle
          have hpts_le : (chi k).pts idx.castSucc ≤ (chi k).pts ⟨mR.1 - d, by omega⟩ :=
            (chi k).strictMono.monotone
              (Fin.mk_le_mk.mpr (by dsimp only [idx, Fin.val_castSucc]; omega))
          have habs_le : |phi k idx.castSucc - ((chi k).pts ⟨mR.1 - d, by omega⟩ - 2)| ≤
              delta / 2 := by
            rw [abs_le]; constructor <;> linarith
          linarith
      · exact hval
  have hmLR_lt : mL.castSucc.1 < mR.castSucc.1 :=
    (chi k).strictMono.lt_iff_lt.mp (hxL_pt_lt.trans hxR_pt_gt)
  have hex_cross : ∃ idx : Fin (chi k).n,
      mL.castSucc.1 ≤ idx.1 ∧ idx.1 < mR.castSucc.1 ∧
      (chi k).pts idx.castSucc < 1 ∧ 1 ≤ (chi k).pts idx.succ := by
    let S := (Finset.univ.filter fun i : Fin (chi k).n ↦
      mL.castSucc.1 ≤ i.1 ∧ i.1 < mR.castSucc.1 ∧ (chi k).pts i.castSucc < 1)
    have hS_ne : S.Nonempty := ⟨mL, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, le_rfl, hmLR_lt, hxL_pt_lt⟩⟩
    let jstar := S.max' hS_ne
    have hjstar_mem := Finset.mem_filter.mp (Finset.max'_mem S hS_ne)
    refine ⟨jstar, hjstar_mem.2.1, hjstar_mem.2.2.1, hjstar_mem.2.2.2, ?_⟩
    by_contra hlt1
    have hlt1' : (chi k).pts jstar.succ < 1 := not_le.mp hlt1
    have hsucc_lt_mR : jstar.1 + 1 < mR.castSucc.1 := by
      by_contra hge
      have heq : jstar.succ = mR.castSucc := by
        ext
        simp only [Fin.val_succ, Fin.val_castSucc] at hge ⊢
        have := hjstar_mem.2.2.1
        simp only [Fin.val_castSucc] at this
        omega
      rw [heq] at hlt1'
      linarith [hxR_pt_gt]
    let jnext : Fin (chi k).n := ⟨jstar.1 + 1, by
      have := hjstar_mem.2.2.1
      simp only [Fin.val_castSucc] at this
      omega⟩
    have hjnext_mem : jnext ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by
        have := hjstar_mem.2.1
        simp only [Fin.val_castSucc] at this
        dsimp [jnext]; omega, hsucc_lt_mR, hlt1'⟩
    have hle_max := Finset.le_max' S jnext hjnext_mem
    change jnext.1 ≤ jstar.1 at hle_max
    dsimp [jnext] at hle_max
    omega
  obtain ⟨jstar, hjstar_ge, hjstar_lt, hj_pt_lt, hj_succ_ge⟩ := hex_cross
  have hphi_j : phi k jstar.castSucc = 0 := by
    have hbd : mL.castSucc.1 + (jstar.1 - mL.castSucc.1) < (chi k).n + 1 := by
      simp only [Fin.val_castSucc] at hjstar_ge ⊢
      omega
    have heq : (⟨mL.castSucc.1 + (jstar.1 - mL.castSucc.1), hbd⟩ :
        Fin ((chi k).n + 1)) = jstar.castSucc := by
      ext
      simp only [Fin.val_castSucc] at hjstar_ge ⊢
      omega
    have h := hprop_L (jstar.1 - mL.castSucc.1) hbd (heq ▸ hj_pt_lt)
    rwa [heq] at h
  have hdelta_le : delta ≤ 1 / 8 := (min_le_right _ _).trans (min_le_right _ _)
  rcases eq_or_lt_of_le hj_succ_ge with hj_eq1 | hj_gt1
  · have hj1_lt_mR : jstar.succ.1 < mR.castSucc.1 := by
      by_contra hge
      have heq : jstar.succ = mR.castSucc := by
        ext
        simp only [Fin.val_succ, Fin.val_castSucc] at hge hjstar_lt ⊢
        omega
      rw [heq] at hj_eq1
      linarith [hxR_pt_gt]
    let j2 : Fin (chi k).n := ⟨jstar.1 + 1, by
      simp only [Fin.val_succ, Fin.val_castSucc] at hj1_lt_mR
      omega⟩
    have hj2_gt1 : 1 < (chi k).pts j2.succ :=
      hj_eq1 ▸ (chi k).strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hphi_j2_succ : phi k j2.succ = (chi k).pts j2.succ := by
      have hmR_lt : mR.1 < (chi k).n := mR.2
      have hle : j2.succ.1 ≤ mR.1 := by
        dsimp only [j2, Fin.val_succ]
        simp only [Fin.val_succ, Fin.val_castSucc] at hj1_lt_mR
        omega
      have hsub_le : mR.1 - j2.succ.1 ≤ mR.1 := Nat.sub_le _ _
      have heq : j2.succ = (⟨mR.1 - (mR.1 - j2.succ.1), by omega⟩ :
          Fin ((chi k).n + 1)) := by
        ext
        dsimp only
        omega
      have h := hprop_R (mR.1 - j2.succ.1) hsub_le (heq ▸ hj2_gt1)
      rwa [← heq] at h
    have hp1 := (isMetricChain_iff.mp (hchain k)).2 jstar
    rw [hphi_j] at hp1
    simp only [example2G, hj_pt_lt, ← hj_eq1, lt_irrefl, ↓reduceIte, mem_metricPairs_iff] at hp1
    obtain ⟨_, hmem_j1, hproj1⟩ := hp1
    change phi k jstar.succ ∈ ({-1, -1 / 4, 0, 1 / 4, 1} : Set ℝ) at hmem_j1
    simp only [mem_insert_iff, mem_singleton_iff] at hmem_j1
    have hphi_j1 : phi k jstar.succ = 0 := by
      rcases hmem_j1 with h | h | h | h | h
      · exfalso
        rcases hproj1 with hL_p | hR_p
        · have heq := (mem_metricProj_iff.mp hL_p).2
          change dist (phi k jstar.succ) 0 =
            Metric.infDist (phi k jstar.succ) ({-1 / 4, 0, 1 / 4} : Set ℝ) at heq
          have hle : Metric.infDist (phi k jstar.succ) {-1 / 4, 0, 1 / 4} ≤
              dist (phi k jstar.succ) (-1 / 4) :=
            Metric.infDist_le_dist_of_mem (by simp)
          rw [h] at heq hle; norm_num [Real.dist_eq] at heq hle; linarith
        · have heq := (mem_metricProj_iff.mp hR_p).2
          change dist (0 : ℝ) (phi k jstar.succ) =
            Metric.infDist (0 : ℝ) ({-1, -1 / 4, 0, 1 / 4, 1} : Set ℝ) at heq
          have hle : Metric.infDist (0 : ℝ) {-1, -1 / 4, 0, 1 / 4, 1} ≤ dist (0 : ℝ) 0 :=
            Metric.infDist_le_dist_of_mem (by simp)
          rw [h] at heq; norm_num [Real.dist_eq] at heq hle; linarith
      · exfalso
        rcases hproj1 with hL_p | hR_p
        · have heq := (mem_metricProj_iff.mp hL_p).2
          change dist (phi k jstar.succ) 0 =
            Metric.infDist (phi k jstar.succ) ({-1 / 4, 0, 1 / 4} : Set ℝ) at heq
          have hle : Metric.infDist (phi k jstar.succ) {-1 / 4, 0, 1 / 4} ≤
              dist (phi k jstar.succ) (-1 / 4) :=
            Metric.infDist_le_dist_of_mem (by simp)
          rw [h] at heq hle; norm_num [Real.dist_eq] at heq hle; linarith
        · have heq := (mem_metricProj_iff.mp hR_p).2
          change dist (0 : ℝ) (phi k jstar.succ) =
            Metric.infDist (0 : ℝ) ({-1, -1 / 4, 0, 1 / 4, 1} : Set ℝ) at heq
          have hle : Metric.infDist (0 : ℝ) {-1, -1 / 4, 0, 1 / 4, 1} ≤ dist (0 : ℝ) 0 :=
            Metric.infDist_le_dist_of_mem (by simp)
          rw [h] at heq; norm_num [Real.dist_eq] at heq hle; linarith
      · exact h
      · exfalso
        rcases hproj1 with hL_p | hR_p
        · have heq := (mem_metricProj_iff.mp hL_p).2
          change dist (phi k jstar.succ) 0 =
            Metric.infDist (phi k jstar.succ) ({-1 / 4, 0, 1 / 4} : Set ℝ) at heq
          have hle : Metric.infDist (phi k jstar.succ) {-1 / 4, 0, 1 / 4} ≤
              dist (phi k jstar.succ) (1 / 4) :=
            Metric.infDist_le_dist_of_mem (by simp)
          rw [h] at heq hle; norm_num [Real.dist_eq] at heq hle; linarith
        · have heq := (mem_metricProj_iff.mp hR_p).2
          change dist (0 : ℝ) (phi k jstar.succ) =
            Metric.infDist (0 : ℝ) ({-1, -1 / 4, 0, 1 / 4, 1} : Set ℝ) at heq
          have hle : Metric.infDist (0 : ℝ) {-1, -1 / 4, 0, 1 / 4, 1} ≤ dist (0 : ℝ) 0 :=
            Metric.infDist_le_dist_of_mem (by simp)
          rw [h] at heq; norm_num [Real.dist_eq] at heq hle; linarith
      · exfalso
        rcases hproj1 with hL_p | hR_p
        · have heq := (mem_metricProj_iff.mp hL_p).2
          change dist (phi k jstar.succ) 0 =
            Metric.infDist (phi k jstar.succ) ({-1 / 4, 0, 1 / 4} : Set ℝ) at heq
          have hle : Metric.infDist (phi k jstar.succ) {-1 / 4, 0, 1 / 4} ≤
              dist (phi k jstar.succ) (1 / 4) :=
            Metric.infDist_le_dist_of_mem (by simp)
          rw [h] at heq hle; norm_num [Real.dist_eq] at heq hle; linarith
        · have heq := (mem_metricProj_iff.mp hR_p).2
          change dist (0 : ℝ) (phi k jstar.succ) =
            Metric.infDist (0 : ℝ) ({-1, -1 / 4, 0, 1 / 4, 1} : Set ℝ) at heq
          have hle : Metric.infDist (0 : ℝ) {-1, -1 / 4, 0, 1 / 4, 1} ≤ dist (0 : ℝ) 0 :=
            Metric.infDist_le_dist_of_mem (by simp)
          rw [h] at heq; norm_num [Real.dist_eq] at heq hle; linarith
    have hp2 := (isMetricChain_iff.mp (hchain k)).2 j2
    have hj2_cs : j2.castSucc = jstar.succ := Fin.ext rfl
    rw [hj2_cs, hphi_j1, hphi_j2_succ, ← hj_eq1] at hp2
    have h1a : ¬ (chi k).pts j2.succ < 1 := not_lt.mpr hj2_gt1.le
    have h1b : (chi k).pts j2.succ ≠ 1 := ne_of_gt hj2_gt1
    have hstep2 := hstep_le j2
    rw [hj2_cs, ← hj_eq1] at hstep2
    simp only [example2G, lt_irrefl, h1a, h1b, ↓reduceIte, mem_metricPairs_iff] at hp2
    rcases hp2.2.2 with hL_p | hR_p
    · have heq := (mem_metricProj_iff.mp hL_p).2
      change dist ((chi k).pts j2.succ) 0 =
        Metric.infDist ((chi k).pts j2.succ) ({-1, -1 / 4, 0, 1 / 4, 1} : Set ℝ) at heq
      have hle : Metric.infDist ((chi k).pts j2.succ) {-1, -1 / 4, 0, 1 / 4, 1} ≤
          dist ((chi k).pts j2.succ) 1 :=
        Metric.infDist_le_dist_of_mem (by simp)
      rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)] at heq
      rw [Real.dist_eq, abs_of_pos (by linarith)] at hle
      linarith
    · have heq := (mem_metricProj_iff.mp hR_p).2
      change dist (0 : ℝ) ((chi k).pts j2.succ) =
        Metric.infDist (0 : ℝ) ({(chi k).pts j2.succ - 2, (chi k).pts j2.succ} : Set ℝ) at heq
      have hle : Metric.infDist (0 : ℝ) {(chi k).pts j2.succ - 2, (chi k).pts j2.succ} ≤
          dist (0 : ℝ) ((chi k).pts j2.succ - 2) :=
        Metric.infDist_le_dist_of_mem (by simp)
      rw [Real.dist_eq, zero_sub, abs_of_neg (by linarith), neg_neg] at heq
      rw [Real.dist_eq, zero_sub, abs_of_nonneg (by linarith)] at hle
      linarith
  · have hphi_j1 : phi k jstar.succ = (chi k).pts jstar.succ := by
      have hmR_lt : mR.1 < (chi k).n := mR.2
      have hle : jstar.succ.1 ≤ mR.1 := by
        simp only [Fin.val_succ, Fin.val_castSucc] at hjstar_lt ⊢
        omega
      have hsub_le : mR.1 - jstar.succ.1 ≤ mR.1 := Nat.sub_le _ _
      have heq : jstar.succ = (⟨mR.1 - (mR.1 - jstar.succ.1), by omega⟩ :
          Fin ((chi k).n + 1)) := by
        ext
        dsimp only
        omega
      have h := hprop_R (mR.1 - jstar.succ.1) hsub_le (heq ▸ hj_gt1)
      rwa [← heq] at h
    have hp := (isMetricChain_iff.mp (hchain k)).2 jstar
    rw [hphi_j, hphi_j1] at hp
    have h1a : ¬ (chi k).pts jstar.succ < 1 := not_lt.mpr hj_gt1.le
    have h1b : (chi k).pts jstar.succ ≠ 1 := ne_of_gt hj_gt1
    have hstep1 := hstep_le jstar
    simp only [example2G, hj_pt_lt, h1a, h1b, ↓reduceIte, mem_metricPairs_iff] at hp
    rcases hp.2.2 with hL_p | hR_p
    · have heq := (mem_metricProj_iff.mp hL_p).2
      change dist ((chi k).pts jstar.succ) 0 =
        Metric.infDist ((chi k).pts jstar.succ) ({-1 / 4, 0, 1 / 4} : Set ℝ) at heq
      have hle : Metric.infDist ((chi k).pts jstar.succ) {-1 / 4, 0, 1 / 4} ≤
          dist ((chi k).pts jstar.succ) (1 / 4) :=
        Metric.infDist_le_dist_of_mem (by simp)
      rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)] at heq
      rw [Real.dist_eq, abs_of_pos (by linarith)] at hle
      linarith
    · have heq := (mem_metricProj_iff.mp hR_p).2
      change dist (0 : ℝ) ((chi k).pts jstar.succ) =
        Metric.infDist (0 : ℝ)
          ({(chi k).pts jstar.succ - 2, (chi k).pts jstar.succ} : Set ℝ) at heq
      have hle : Metric.infDist (0 : ℝ) {(chi k).pts jstar.succ - 2, (chi k).pts jstar.succ} ≤
          dist (0 : ℝ) ((chi k).pts jstar.succ - 2) :=
        Metric.infDist_le_dist_of_mem (by simp)
      rw [Real.dist_eq, zero_sub, abs_of_neg (by linarith), neg_neg] at heq
      rw [Real.dist_eq, zero_sub, abs_of_nonneg (by linarith)] at hle
      linarith

/-- Consequently, $\frac{1}{2} G(1-) \oplus \frac{1}{2} G(1+) \not\subseteq A_G(1)$. -/
theorem not_metricLinearComb2_subset_example2G :
    ¬ (metricLinearComb2 (1 / 2 : ℝ) (1 / 2 : ℝ)
        (leftLimOn example2G 1) (rightLimOn example2G 1) ⊆ limitSet example2G 0 2 1) :=
  fun hsub ↦ half_not_mem_limitSet_example2G (hsub half_mem_metricLinearComb2_example2G)

/-- The modified map $\widetilde{G}$ lies in $\mathcal{F}[0, 2]$ and satisfies both Property 1 and
Property 2 at $\xi = 1$, hence $A_{\widetilde{G}}(1) = \frac{1}{2}\widetilde{G}(1-) \oplus
\frac{1}{2}\widetilde{G}(1+)$. -/
theorem limitSet_example2GTilde_eq :
    IsInClassF example2GTilde 0 2 ∧
    HasProperty1 example2GTilde 1 ∧
    HasProperty2 example2GTilde 0 2 1 ∧
    limitSet example2GTilde 0 2 1 =
      metricLinearComb2 (1 / 2 : ℝ) (1 / 2 : ℝ)
        (leftLimOn example2GTilde 1) (rightLimOn example2GTilde 1) := by
  have hL : leftLimOn example2GTilde 1 = ex2SetL := by
    refine tendsto_nhds_unique (tendsto_nhds_limUnder ⟨ex2SetL, ?_⟩) ?_
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1)
      simp [example2GTilde, ht]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1)
      simp [example2GTilde, ht]
  have hR : rightLimOn example2GTilde 1 = ex2TildeSetR := by
    refine tendsto_nhds_unique (tendsto_nhds_limUnder ⟨ex2TildeSetR, ?_⟩) ?_
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
      have h1 : ¬ t < 1 := not_lt.mpr ht.le
      have h2 : t ≠ 1 := ne_of_gt ht
      simp [example2GTilde, h1, h2]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
      have h1 : ¬ t < 1 := not_lt.mpr ht.le
      have h2 : t ≠ 1 := ne_of_gt ht
      simp [example2GTilde, h1, h2]
  have hF : IsInClassF example2GTilde 0 2 := by
    refine ⟨by norm_num, ?_, ?_⟩
    · have hle := eVariationOn_piecewise_point_le (f := example2GTilde) (a := 0) (b := 2) (xi := 1)
        (yL := ex2SetL) (yM := ex2SetM) (yR := ex2TildeSetR)
        (by norm_num) (by norm_num)
        (fun t ht ↦ by simp [example2GTilde, ht.2])
        (by simp [example2GTilde])
        (fun t ht ↦ by
          have h1 : ¬ t < 1 := not_lt.mpr ht.1.le
          have h2 : t ≠ 1 := ne_of_gt ht.1
          simp [example2GTilde, h1, h2])
      exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨edist_ne_top _ _, edist_ne_top _ _⟩) hle
    · have hsub : svfGraph example2GTilde 0 2 =
          (Icc (0 : ℝ) 1 ×ˢ (ex2SetL : Set ℝ)) ∪
          ({(1 : ℝ)} ×ˢ (ex2SetM : Set ℝ)) ∪
          (Icc (1 : ℝ) 2 ×ˢ (ex2TildeSetR : Set ℝ)) := by
        ext ⟨t, y⟩
        simp only [mem_svfGraph_iff, mem_union, mem_prod, mem_Icc, mem_singleton_iff]
        constructor
        · rintro ⟨⟨ht0, ht2⟩, hy⟩
          rcases lt_trichotomy t 1 with hlt | rfl | hgt
          · simp only [example2GTilde, hlt, ↓reduceIte] at hy
            exact Or.inl (Or.inl ⟨⟨ht0, hlt.le⟩, hy⟩)
          · simp only [example2GTilde, lt_irrefl, ↓reduceIte] at hy
            exact Or.inl (Or.inr ⟨rfl, hy⟩)
          · have h1 : ¬ t < 1 := not_lt.mpr hgt.le
            have h2 : t ≠ 1 := ne_of_gt hgt
            simp only [example2GTilde, h1, h2, ↓reduceIte] at hy
            exact Or.inr ⟨⟨hgt.le, ht2⟩, hy⟩
        · rintro ((⟨⟨ht0, ht1⟩, hy⟩ | ⟨rfl, hy⟩) | ⟨⟨ht1, ht2⟩, hy⟩)
          · refine ⟨⟨ht0, ht1.trans (by norm_num)⟩, ?_⟩
            rcases lt_or_eq_of_le ht1 with hlt | rfl
            · simpa [example2GTilde, hlt] using hy
            · simp only [example2GTilde, lt_irrefl, ↓reduceIte, ex2SetM, ex2SetL] at hy ⊢
              change y ∈ ({-1 / 4, 0, 1 / 4} : Set ℝ) at hy
              change y ∈ ({-1, -1 / 4, 0, 1 / 4, 1} : Set ℝ)
              simp only [mem_insert_iff, mem_singleton_iff] at hy ⊢
              rcases hy with rfl | rfl | rfl <;> simp
          · refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
            simpa [example2GTilde] using hy
          · refine ⟨⟨(by norm_num : (0 : ℝ) ≤ 1).trans ht1, ht2⟩, ?_⟩
            rcases lt_or_eq_of_le ht1 with hgt | rfl
            · have h1 : ¬ t < 1 := not_lt.mpr hgt.le
              have h2 : t ≠ 1 := ne_of_gt hgt
              simpa [example2GTilde, h1, h2] using hy
            · simp only [example2GTilde, lt_irrefl, ↓reduceIte, ex2SetM, ex2TildeSetR] at hy ⊢
              change y ∈ ({-1, 1} : Set ℝ) at hy
              change y ∈ ({-1, -1 / 4, 0, 1 / 4, 1} : Set ℝ)
              simp only [mem_insert_iff, mem_singleton_iff] at hy ⊢
              rcases hy with rfl | rfl <;> simp
      rw [hsub]
      exact ((isCompact_Icc.prod ex2SetL.isCompact).union
        (isCompact_singleton.prod ex2SetM.isCompact)).union
        (isCompact_Icc.prod ex2TildeSetR.isCompact)
  have hp1 : HasProperty1 example2GTilde 1 := by
    rw [hasProperty1_iff, hL, hR]
    ext y
    simp only [example2GTilde, lt_irrefl, ↓reduceIte]
    change y ∈ ({-1, -1 / 4, 0, 1 / 4, 1} : Set ℝ) ↔
      y ∈ ({-1 / 4, 0, 1 / 4} : Set ℝ) ∪ ({-1, 1} : Set ℝ)
    simp only [mem_union, mem_insert_iff, mem_singleton_iff]
    tauto
  have hp2 : HasProperty2 example2GTilde 0 2 1 := by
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
      simp only [example2GTilde, hxm_lt, hxp_not_lt, hxp_ne, ↓reduceIte]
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

end Example2

/-! ### Proposition 3.2 Proof-Step Erratum Counterexample -/

section ErratumCounterexample

/-- Singleton $\{0\} \in \mathcal{K}(\mathbb{R})$. -/
noncomputable def singletonZero : TopologicalSpace.NonemptyCompacts ℝ :=
  mkNonemptyCompacts ({0} : Set ℝ) (singleton_nonempty 0) isCompact_singleton

/-- Singleton $\{1\} \in \mathcal{K}(\mathbb{R})$. -/
noncomputable def singletonOne : TopologicalSpace.NonemptyCompacts ℝ :=
  mkNonemptyCompacts ({1} : Set ℝ) (singleton_nonempty 1) isCompact_singleton

/-- Pair $\{0, 1\} \in \mathcal{K}(\mathbb{R})$. -/
noncomputable def pairZeroOne : TopologicalSpace.NonemptyCompacts ℝ :=
  mkNonemptyCompacts ({0, 1} : Set ℝ) ⟨0, Or.inl rfl⟩
    (isCompact_singleton.insert (0 : ℝ))

/-- Step multifunction $F : [0, 2] \to \mathcal{K}(\mathbb{R})$ taking values $\{0\}$ on
$[0, 1)$, $\{0, 1\}$ at $t = 1$, and $\{1\}$ on $(1, 2]$. -/
noncomputable def erratumStepSVF (t : ℝ) : TopologicalSpace.NonemptyCompacts ℝ :=
  if t < 1 then singletonZero else if t = 1 then pairZeroOne else singletonOne

theorem leftLimOn_erratumStepSVF : leftLimOn erratumStepSVF 1 = singletonZero := by
  refine tendsto_nhds_unique (tendsto_nhds_limUnder ⟨singletonZero, ?_⟩) ?_
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1)
    simp [erratumStepSVF, ht]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1)
    simp [erratumStepSVF, ht]

theorem rightLimOn_erratumStepSVF : rightLimOn erratumStepSVF 1 = singletonOne := by
  refine tendsto_nhds_unique (tendsto_nhds_limUnder ⟨singletonOne, ?_⟩) ?_
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
    have h1 : ¬ t < 1 := not_lt.mpr ht.le
    have h2 : t ≠ 1 := ne_of_gt ht
    simp [erratumStepSVF, h1, h2]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
    have h1 : ¬ t < 1 := not_lt.mpr ht.le
    have h2 : t ≠ 1 := ne_of_gt ht
    simp [erratumStepSVF, h1, h2]

/-- $F \in \mathcal{F}[0, 2]$: it has bounded variation and compact graph
$([0, 1] \times \{0\}) \cup ([1, 2] \times \{1\})$. -/
theorem isInClassF_erratumStepSVF : IsInClassF erratumStepSVF 0 2 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · have hle := eVariationOn_piecewise_point_le (f := erratumStepSVF) (a := 0) (b := 2) (xi := 1)
      (yL := singletonZero) (yM := pairZeroOne) (yR := singletonOne)
      (by norm_num) (by norm_num)
      (fun t ht ↦ by simp [erratumStepSVF, ht.2])
      (by simp [erratumStepSVF])
      (fun t ht ↦ by
        have h1 : ¬ t < 1 := not_lt.mpr ht.1.le
        have h2 : t ≠ 1 := ne_of_gt ht.1
        simp [erratumStepSVF, h1, h2])
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨edist_ne_top _ _, edist_ne_top _ _⟩) hle
  · have hsub : svfGraph erratumStepSVF 0 2 =
        (Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ)) ∪ (Icc (1 : ℝ) 2 ×ˢ ({1} : Set ℝ)) := by
      ext ⟨t, y⟩
      simp only [mem_svfGraph_iff, mem_union, mem_prod, mem_Icc, mem_singleton_iff]
      constructor
      · rintro ⟨⟨ht0, ht2⟩, hy⟩
        rcases lt_trichotomy t 1 with hlt | rfl | hgt
        · simp only [erratumStepSVF, hlt, ↓reduceIte] at hy
          change y ∈ ({0} : Set ℝ) at hy
          exact Or.inl ⟨⟨ht0, hlt.le⟩, mem_singleton_iff.mp hy⟩
        · simp only [erratumStepSVF, lt_irrefl, ↓reduceIte] at hy
          change y ∈ ({0, 1} : Set ℝ) at hy
          simp only [mem_insert_iff, mem_singleton_iff] at hy
          rcases hy with rfl | rfl
          · exact Or.inl ⟨⟨ht0, le_rfl⟩, rfl⟩
          · exact Or.inr ⟨⟨le_rfl, ht2⟩, rfl⟩
        · have h1 : ¬ t < 1 := not_lt.mpr hgt.le
          have h2 : t ≠ 1 := ne_of_gt hgt
          simp only [erratumStepSVF, h1, h2, ↓reduceIte] at hy
          change y ∈ ({1} : Set ℝ) at hy
          exact Or.inr ⟨⟨hgt.le, ht2⟩, mem_singleton_iff.mp hy⟩
      · rintro (⟨⟨ht0, ht1⟩, rfl⟩ | ⟨⟨ht1, ht2⟩, rfl⟩)
        · refine ⟨⟨ht0, ht1.trans (by norm_num)⟩, ?_⟩
          rcases lt_or_eq_of_le ht1 with hlt | rfl
          · simp only [erratumStepSVF, hlt, ↓reduceIte]
            change (0 : ℝ) ∈ ({0} : Set ℝ); simp
          · simp only [erratumStepSVF, lt_irrefl, ↓reduceIte]
            change (0 : ℝ) ∈ ({0, 1} : Set ℝ); simp
        · refine ⟨⟨(by norm_num : (0 : ℝ) ≤ 1).trans ht1, ht2⟩, ?_⟩
          rcases lt_or_eq_of_le ht1 with hgt | rfl
          · have h1 : ¬ t < 1 := not_lt.mpr hgt.le
            have h2 : t ≠ 1 := ne_of_gt hgt
            simp only [erratumStepSVF, h1, h2, ↓reduceIte]
            change (1 : ℝ) ∈ ({1} : Set ℝ); simp
          · simp only [erratumStepSVF, lt_irrefl, ↓reduceIte]
            change (1 : ℝ) ∈ ({0, 1} : Set ℝ); simp
    rw [hsub]
    exact (isCompact_Icc.prod isCompact_singleton).union (isCompact_Icc.prod isCompact_singleton)

/-- Counterexample to the proof step in Proposition 3.2 (`Propos_RightContSelections`,
`main.tex:532`) claiming $\widetilde{F}^- \in \mathcal{F}[a, b]$: updating $F$ at $\xi = 1$ with
$F(1-) = \{0\}$ yields a multifunction whose graph is not closed and hence not compact. -/
theorem not_isCompact_svfGraph_update_left :
    ¬ IsCompact
      (svfGraph (Function.update erratumStepSVF 1 (leftLimOn erratumStepSVF 1)) 0 2) := by
  intro hcp
  have hcl := hcp.isClosed
  have hseq : ∀ n : ℕ, ((1 + 1 / ((n : ℝ) + 1), (1 : ℝ))) ∈
      svfGraph (Function.update erratumStepSVF 1 (leftLimOn erratumStepSVF 1)) 0 2 := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hle1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hgt : 1 < 1 + 1 / ((n : ℝ) + 1) := by linarith
    have hne : 1 + 1 / ((n : ℝ) + 1) ≠ 1 := ne_of_gt hgt
    have hnlt : ¬ (1 + 1 / ((n : ℝ) + 1) < 1) := not_lt.mpr hgt.le
    rw [mem_svfGraph_iff]
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rw [Function.update_of_ne hne]
    simp only [erratumStepSVF, hnlt, hne, ↓reduceIte]
    change (1 : ℝ) ∈ ({1} : Set ℝ); simp
  have hlim : Tendsto (fun n : ℕ ↦ ((1 + 1 / ((n : ℝ) + 1), (1 : ℝ)))) atTop (𝓝 (1, 1)) := by
    have hdiv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun n : ℕ ↦ 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      simpa [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hdiv
    exact h1.prodMk_nhds tendsto_const_nhds
  have hmem := hcl.mem_of_tendsto hlim (Eventually.of_forall hseq)
  rw [mem_svfGraph_iff, Function.update_self, leftLimOn_erratumStepSVF] at hmem
  exact absurd hmem.2 (by simp [singletonZero])

/-- Symmetrically, updating $F$ at $\xi = 1$ with $F(1+) = \{1\}$ also fails graph compactness. -/
theorem not_isCompact_svfGraph_update_right :
    ¬ IsCompact
      (svfGraph (Function.update erratumStepSVF 1 (rightLimOn erratumStepSVF 1)) 0 2) := by
  intro hcp
  have hcl := hcp.isClosed
  have hseq : ∀ n : ℕ, ((1 - 1 / ((n : ℝ) + 1), (0 : ℝ))) ∈
      svfGraph (Function.update erratumStepSVF 1 (rightLimOn erratumStepSVF 1)) 0 2 := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hle1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hlt : 1 - 1 / ((n : ℝ) + 1) < 1 := by linarith
    have hne : 1 - 1 / ((n : ℝ) + 1) ≠ 1 := ne_of_lt hlt
    rw [mem_svfGraph_iff]
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rw [Function.update_of_ne hne]
    simp only [erratumStepSVF, hlt, ↓reduceIte]
    change (0 : ℝ) ∈ ({0} : Set ℝ); simp
  have hlim : Tendsto (fun n : ℕ ↦ ((1 - 1 / ((n : ℝ) + 1), (0 : ℝ)))) atTop (𝓝 (1, 0)) := by
    have hdiv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      simpa [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
    exact h1.prodMk_nhds tendsto_const_nhds
  have hmem := hcl.mem_of_tendsto hlim (Eventually.of_forall hseq)
  rw [mem_svfGraph_iff, Function.update_self, rightLimOn_erratumStepSVF] at hmem
  exact absurd hmem.2 (by simp [singletonOne])

end ErratumCounterexample

end

end Papers.arxiv_2304_12375
