module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateusz Lichman, Michał Pawlikowski, Szymon
   Smolarek, Jarosław Swaczyna, "Free group of Hamel functions", arXiv:2306.12445,
   https://arxiv.org/abs/2306.12445. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12445.StepIChain

/-!
# Step I (Vertical Span Extension for Reduced Words) and Combined Stage Step

This module proves **Step I** (`main.tex:160-235`) of Theorem 1 using the
chain coordinate algebra and deterministic path classification from `StepIChain.lean`, and
combines Steps I, II, and III into `exists_stage_extension_wordPLIF`.
-/

@[expose] public section

noncomputable section

open Cardinal Function Module Set Submodule

namespace Papers.arxiv_2306_12445

/-- **Step I** of Theorem 1 (`main.tex:160-235`):
Given `WordPLIF F`, `#(familyCoords F) < 𝔠`, a nonempty reduced step list `S₀`, and `x₀ : ℝ`, we
can extend `F` by finitely many pairs so that `(0, x₀) ∈ span ℚ (evalSteps F' S₀).graph` while
preserving `WordPLIF`. -/
theorem exists_vertical_span_extension_wordPLIF {ι : Type*} (F : ι → PartialBij)
    (hplif : WordPLIF F) (hcard : #(familyCoords F) < 𝔠)
    (S₀ : List (ι × Bool)) (hne₀ : S₀ ≠ []) (hred₀ : FreeGroup.IsReduced S₀) (x₀ : ℝ) :
    ∃ F' : ι → PartialBij,
      (∀ β, F β ≤ F' β) ∧
      (0, x₀) ∈ span ℚ (evalSteps F' S₀).graph ∧
      (⋃ β, (F' β).graph \ (F β).graph).Finite ∧
      WordPLIF F' := by
  classical
  by_cases hmem : (0, x₀) ∈ span ℚ (evalSteps F S₀).graph
  · refine ⟨F, fun _ => le_rfl, hmem, ?_, hplif⟩
    simp
  have hs : 0 < S₀.length := List.length_pos_iff.mpr hne₀
  let C : Set ℝ := insert x₀ (familyCoords F)
  have hx₀C : x₀ ∈ C := mem_insert x₀ _
  have hC_lt : #C < 𝔠 := by
    refine (Cardinal.mk_insert_le.trans ?_).trans_lt
      (Cardinal.add_lt_of_lt aleph0_le_continuum hcard (nat_lt_continuum 1))
    rfl
  rcases exists_linearIndependent_disjoint_span_rat hC_lt (2 * S₀.length) with
    ⟨b, hli_b, hdisj_b⟩
  let F' : ι → PartialBij := stepIFamily F S₀ hs hred₀ x₀ hli_b hdisj_b
  have hle : ∀ β, F β ≤ F' β := fun β => subset_union_left
  have hvert : (0, x₀) ∈ span ℚ (evalSteps F' S₀).graph := by
    have hz_path := hasPath_S₀_full F S₀ hs hred₀ x₀ hli_b hdisj_b
    have hr_path := (hasPath_zPt_iff_rPt F S₀ hs hred₀ x₀ hli_b hdisj_b S₀ 0
      (Fin.last S₀.length)).mp hz_path
    have hpz : (zPt S₀.length hs b 0, zPt S₀.length hs b (Fin.last S₀.length)) ∈
        span ℚ (evalSteps F' S₀).graph := subset_span hz_path
    have hpr : (rPt S₀.length hs x₀ b 0, rPt S₀.length hs x₀ b (Fin.last S₀.length)) ∈
        span ℚ (evalSteps F' S₀).graph := subset_span hr_path
    have hsum := Submodule.add_mem _ hpz hpr
    simpa [Prod.mk_add_mk, zPt_zero_add_rPt_zero, zPt_last_add_rPt_last] using hsum
  have hfin : (⋃ β, (F' β).graph \ (F β).graph).Finite := by
    let allNew : Set (ℝ × ℝ) :=
      (range (zStepPair S₀ hs b)) ∪ (range (rStepPair S₀ hs x₀ b))
    have hall_fin : allNew.Finite := (Set.finite_range _).union (Set.finite_range _)
    refine hall_fin.subset ?_
    intro q hq
    rw [mem_iUnion] at hq
    rcases hq with ⟨β, hq₁, hq₂⟩
    rcases hq₁ with hold | ⟨t, _, rfl | rfl⟩
    · exact False.elim (hq₂ hold)
    · exact Or.inl (mem_range_self t)
    · exact Or.inr (mem_range_self t)
  refine ⟨F', hle, hvert, hfin, ?_⟩
  have hz_notC := fun k => zPt_notMem (C := C) hs hli_b hdisj_b k
  have hr_notC := fun k => rPt_notMem (C := C) hx₀C hs hli_b hdisj_b k
  have hz_inj := zPt_injective (C := C) hs hli_b hdisj_b
  have hr_inj := rPt_injective (C := C) hx₀C hs hli_b hdisj_b
  have hzr_ne := zPt_ne_rPt (C := C) hx₀C hs hli_b hdisj_b
  intro S hne hred
  have hL_pos : 0 < S.length := List.length_pos_iff.mpr hne
  change LinearIndependent ℚ ((↑) : (evalSteps F' S).graph → ℝ × ℝ)
  rw [linearIndependent_iff']
  intro s_fin g hsum
  let s_old := s_fin.filter (fun q => q.1 ∈ (evalSteps F S).graph)
  let zOut : Fin (S₀.length + 1) → Fin (S₀.length + 1) := fun k =>
    if hk : ∃ m, HasPath F' S (zPt S₀.length hs b k) (zPt S₀.length hs b m) then
      Classical.choose hk
    else 0
  have hzOut_eq : ∀ k m : Fin (S₀.length + 1),
      HasPath F' S (zPt S₀.length hs b k) (zPt S₀.length hs b m) → zOut k = m := by
    intro k m hm
    have hex : ∃ m', HasPath F' S (zPt S₀.length hs b k) (zPt S₀.length hs b m') := ⟨m, hm⟩
    have hspec : HasPath F' S (zPt S₀.length hs b k) (zPt S₀.length hs b (zOut k)) := by
      simpa [zOut, hex] using Classical.choose_spec hex
    exact hz_inj ((evalSteps F' S).right_unique hspec hm)
  have hrOut_eq : ∀ k m : Fin (S₀.length + 1),
      HasPath F' S (rPt S₀.length hs x₀ b k) (rPt S₀.length hs x₀ b m) → zOut k = m := by
    intro k m hm
    exact hzOut_eq k m ((hasPath_zPt_iff_rPt F S₀ hs hred₀ x₀ hli_b hdisj_b S k m).mpr hm)
  let μ : Fin (S₀.length + 1) → ℚ := fun k =>
    ∑ q ∈ s_fin.filter (fun q => q.1.1 = zPt S₀.length hs b k), g q
  let ν : Fin (S₀.length + 1) → ℚ := fun k =>
    ∑ q ∈ s_fin.filter (fun q => q.1.1 = rPt S₀.length hs x₀ b k), g q
  have hμ_apply : ∀ q ∈ s_fin, ∀ k : Fin (S₀.length + 1),
      q.1.1 = zPt S₀.length hs b k → μ k = g q := by
    intro q₀ hq₀ k hk
    have hsub : s_fin.filter (fun q => q.1.1 = zPt S₀.length hs b k) = {q₀} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨_, hqk⟩ => ?_, fun h => h ▸ ⟨hq₀, hk⟩⟩
      have hfst : q.1.1 = q₀.1.1 := hqk.trans hk.symm
      have hq_mem : (q₀.1.1, q.1.2) ∈ (evalSteps F' S).graph := by rw [← hfst]; exact q.2
      exact Subtype.ext (Prod.ext hfst ((evalSteps F' S).right_unique hq_mem q₀.2))
    simp [μ, hsub]
  have hν_apply : ∀ q ∈ s_fin, ∀ k : Fin (S₀.length + 1),
      q.1.1 = rPt S₀.length hs x₀ b k → ν k = g q := by
    intro q₀ hq₀ k hk
    have hsub : s_fin.filter (fun q => q.1.1 = rPt S₀.length hs x₀ b k) = {q₀} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨_, hqk⟩ => ?_, fun h => h ▸ ⟨hq₀, hk⟩⟩
      have hfst : q.1.1 = q₀.1.1 := hqk.trans hk.symm
      have hq_mem : (q₀.1.1, q.1.2) ∈ (evalSteps F' S).graph := by rw [← hfst]; exact q.2
      exact Subtype.ext (Prod.ext hfst ((evalSteps F' S).right_unique hq_mem q₀.2))
    simp [ν, hsub]
  have hμ_path : ∀ k : Fin (S₀.length + 1), μ k ≠ 0 →
      HasPath F' S (zPt S₀.length hs b k) (zPt S₀.length hs b (zOut k)) := by
    intro k hk_ne
    have hnonempty : (s_fin.filter (fun q => q.1.1 = zPt S₀.length hs b k)).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      exact hk_ne (by simp [μ, hemp])
    rcases hnonempty with ⟨q, hq⟩
    have hqk : q.1.1 = zPt S₀.length hs b k := (Finset.mem_filter.mp hq).2
    rcases hasPath_stepIFamily_partition F S₀ hs hred₀ x₀ hli_b hdisj_b S q.1.1 q.1.2 q.2 with
      hF | ⟨j, m, hj, hm⟩ | ⟨j, _, hj, _⟩
    · exact False.elim (hz_notC k (hqk ▸
        mem_insert_of_mem x₀ (mem_familyCoords_of_hasPath_nonempty hne hF).1))
    · have hjk : j = k := hz_inj (hj.symm.trans hqk)
      subst hjk
      have hp_zm : HasPath F' S (zPt S₀.length hs b j) (zPt S₀.length hs b m) := by
        have hq2 : HasPath F' S q.1.1 q.1.2 := q.2
        rwa [hj, hm] at hq2
      rwa [hzOut_eq j m hp_zm]
    · exact False.elim (hzr_ne k j (hqk.symm.trans hj))
  have hsum_decomp : ∑ q ∈ s_fin, g q • (q : ℝ × ℝ) =
      ∑ q ∈ s_old, g q • (q : ℝ × ℝ) +
      ∑ k : Fin (S₀.length + 1),
        μ k • (zPt S₀.length hs b k, zPt S₀.length hs b (zOut k)) +
      ∑ k : Fin (S₀.length + 1),
        ν k • (rPt S₀.length hs x₀ b k, rPt S₀.length hs x₀ b (zOut k)) := by
    have hz_term : ∑ k : Fin (S₀.length + 1),
        μ k • (zPt S₀.length hs b k, zPt S₀.length hs b (zOut k)) =
        ∑ q ∈ s_fin, ∑ k : Fin (S₀.length + 1),
          if q.1.1 = zPt S₀.length hs b k then g q • (q : ℝ × ℝ) else 0 := by
      have h1 : ∀ k : Fin (S₀.length + 1),
          μ k • (zPt S₀.length hs b k, zPt S₀.length hs b (zOut k)) =
          ∑ q ∈ s_fin, if q.1.1 = zPt S₀.length hs b k then g q • (q : ℝ × ℝ) else 0 := by
        intro k
        rw [← Finset.sum_filter]
        let Pz : (evalSteps F' S).graph → Prop := fun q => q.1.1 = zPt S₀.length hs b k
        have hsmul : μ k • (zPt S₀.length hs b k, zPt S₀.length hs b (zOut k)) =
            ∑ q ∈ s_fin.filter Pz,
              g q • (zPt S₀.length hs b k, zPt S₀.length hs b (zOut k)) := by
          dsimp only [μ, Pz]
          induction (s_fin.filter Pz) using Finset.induction_on with
          | empty => simp
          | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_smul, ih]
        rw [hsmul]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hqk : q.1.1 = zPt S₀.length hs b k := (Finset.mem_filter.mp hq).2
        rcases hasPath_stepIFamily_partition F S₀ hs hred₀ x₀ hli_b hdisj_b S q.1.1 q.1.2 q.2 with
          hF | ⟨j, m, hj, hm⟩ | ⟨j, _, hj, _⟩
        · exact False.elim (hz_notC k (hqk ▸
            mem_insert_of_mem x₀ (mem_familyCoords_of_hasPath_nonempty hne hF).1))
        · have hjk : j = k := hz_inj (hj.symm.trans hqk)
          subst hjk
          have hp_zm : HasPath F' S (zPt S₀.length hs b j) (zPt S₀.length hs b m) := by
            have hq2 : HasPath F' S q.1.1 q.1.2 := q.2
            rwa [hj, hm] at hq2
          rw [hzOut_eq j m hp_zm]
          have hpair_eq : (q : ℝ × ℝ) = (zPt S₀.length hs b j, zPt S₀.length hs b m) :=
            Prod.ext hqk hm
          rw [hpair_eq]
        · exact False.elim (hzr_ne k j (hqk.symm.trans hj))
      simp_rw [h1]
      exact Finset.sum_comm
    have hr_term : ∑ k : Fin (S₀.length + 1),
        ν k • (rPt S₀.length hs x₀ b k, rPt S₀.length hs x₀ b (zOut k)) =
        ∑ q ∈ s_fin, ∑ k : Fin (S₀.length + 1),
          if q.1.1 = rPt S₀.length hs x₀ b k then g q • (q : ℝ × ℝ) else 0 := by
      have h1 : ∀ k : Fin (S₀.length + 1),
          ν k • (rPt S₀.length hs x₀ b k, rPt S₀.length hs x₀ b (zOut k)) =
          ∑ q ∈ s_fin, if q.1.1 = rPt S₀.length hs x₀ b k then g q • (q : ℝ × ℝ) else 0 := by
        intro k
        rw [← Finset.sum_filter]
        let Pr : (evalSteps F' S).graph → Prop := fun q => q.1.1 = rPt S₀.length hs x₀ b k
        have hsmul : ν k • (rPt S₀.length hs x₀ b k, rPt S₀.length hs x₀ b (zOut k)) =
            ∑ q ∈ s_fin.filter Pr,
              g q • (rPt S₀.length hs x₀ b k, rPt S₀.length hs x₀ b (zOut k)) := by
          dsimp only [ν, Pr]
          induction (s_fin.filter Pr) using Finset.induction_on with
          | empty => simp
          | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_smul, ih]
        rw [hsmul]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hqk : q.1.1 = rPt S₀.length hs x₀ b k := (Finset.mem_filter.mp hq).2
        rcases hasPath_stepIFamily_partition F S₀ hs hred₀ x₀ hli_b hdisj_b S q.1.1 q.1.2 q.2 with
          hF | ⟨j, _, hj, _⟩ | ⟨j, m, hj, hm⟩
        · exact False.elim (hr_notC k (hqk ▸
            mem_insert_of_mem x₀ (mem_familyCoords_of_hasPath_nonempty hne hF).1))
        · exact False.elim (hzr_ne j k (hj.symm.trans hqk))
        · have hjk : j = k := hr_inj (hj.symm.trans hqk)
          subst hjk
          have hp_rm : HasPath F' S (rPt S₀.length hs x₀ b j) (rPt S₀.length hs x₀ b m) := by
            have hq2 : HasPath F' S q.1.1 q.1.2 := q.2
            rwa [hj, hm] at hq2
          rw [hrOut_eq j m hp_rm]
          have hpair_eq : (q : ℝ × ℝ) = (rPt S₀.length hs x₀ b j, rPt S₀.length hs x₀ b m) :=
            Prod.ext hqk hm
          rw [hpair_eq]
      simp_rw [h1]
      exact Finset.sum_comm
    have hold_term : ∑ q ∈ s_old, g q • (q : ℝ × ℝ) =
        ∑ q ∈ s_fin, if q.1 ∈ (evalSteps F S).graph then g q • (q : ℝ × ℝ) else 0 := by
      simp [s_old, Finset.sum_filter]
    rw [hold_term, hz_term, hr_term, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rcases hasPath_stepIFamily_partition F S₀ hs hred₀ x₀ hli_b hdisj_b S q.1.1 q.1.2 q.2 with
      hF | ⟨j, _, hj, _⟩ | ⟨j, _, hj, _⟩
    · have hF_mem : q.1 ∈ (evalSteps F S).graph := hF
      have hqC : q.1.1 ∈ C := mem_insert_of_mem x₀ (mem_familyCoords_of_hasPath_nonempty hne hF).1
      have hno_z : ∀ k, q.1.1 ≠ zPt S₀.length hs b k := fun k h => hz_notC k (h ▸ hqC)
      have hno_r : ∀ k, q.1.1 ≠ rPt S₀.length hs x₀ b k := fun k h => hr_notC k (h ▸ hqC)
      simp [hF_mem, hno_z, hno_r]
    · have hnot_F : q.1 ∉ (evalSteps F S).graph := fun hF =>
        hz_notC j (hj ▸ mem_insert_of_mem x₀ (mem_familyCoords_of_hasPath_nonempty hne hF).1)
      have hno_r : ∀ k, q.1.1 ≠ rPt S₀.length hs x₀ b k := fun k h =>
        hzr_ne j k (hj.symm.trans h)
      have hz_iff : ∀ k, (q.1.1 = zPt S₀.length hs b k) ↔ k = j := fun k =>
        ⟨fun h => hz_inj (h.symm.trans hj), fun h => h ▸ hj⟩
      simp [hnot_F, hno_r, hz_iff]
    · have hnot_F : q.1 ∉ (evalSteps F S).graph := fun hF =>
        hr_notC j (hj ▸ mem_insert_of_mem x₀ (mem_familyCoords_of_hasPath_nonempty hne hF).1)
      have hno_z : ∀ k, q.1.1 ≠ zPt S₀.length hs b k := fun k h =>
        hzr_ne k j (h.symm.trans hj)
      have hr_iff : ∀ k, (q.1.1 = rPt S₀.length hs x₀ b k) ↔ k = j := fun k =>
        ⟨fun h => hr_inj (h.symm.trans hj), fun h => h ▸ hj⟩
      simp [hnot_F, hno_z, hr_iff]
  have hfst_zero : (∑ q ∈ s_old, g q • q.1.1) +
      ((∑ k : Fin (S₀.length + 1), μ k • zPt S₀.length hs b k) +
       (∑ k : Fin (S₀.length + 1), ν k • rPt S₀.length hs x₀ b k)) = 0 := by
    have h1 := congrArg Prod.fst (hsum_decomp.symm.trans hsum)
    have hf1 : (∑ q ∈ s_old, g q • (q : ℝ × ℝ)).1 = ∑ q ∈ s_old, g q • q.1.1 :=
      map_sum (LinearMap.fst ℚ ℝ ℝ) (fun q => g q • (q : ℝ × ℝ)) s_old
    have hf2 : (∑ k : Fin (S₀.length + 1),
        μ k • (zPt S₀.length hs b k, zPt S₀.length hs b (zOut k))).1 =
        ∑ k : Fin (S₀.length + 1), μ k • zPt S₀.length hs b k :=
      map_sum (LinearMap.fst ℚ ℝ ℝ)
        (fun k => μ k • (zPt S₀.length hs b k, zPt S₀.length hs b (zOut k))) Finset.univ
    have hf3 : (∑ k : Fin (S₀.length + 1),
        ν k • (rPt S₀.length hs x₀ b k, rPt S₀.length hs x₀ b (zOut k))).1 =
        ∑ k : Fin (S₀.length + 1), ν k • rPt S₀.length hs x₀ b k :=
      map_sum (LinearMap.fst ℚ ℝ ℝ)
        (fun k => ν k • (rPt S₀.length hs x₀ b k, rPt S₀.length hs x₀ b (zOut k))) Finset.univ
    rw [Prod.fst_add, Prod.fst_add, hf1, hf2, hf3, add_assoc] at h1
    exact h1
  rw [sum_zPt_add_sum_rPt_eq, ← add_assoc] at hfst_zero
  have hold_in_C : (∑ q ∈ s_old, g q • q.1.1) + ν (Fin.last S₀.length) • x₀ ∈ span ℚ C := by
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun q hq => ?_)
      (Submodule.smul_mem _ _ (subset_span hx₀C))
    have hF : HasPath F S q.1.1 q.1.2 := (Finset.mem_filter.mp hq).2
    exact Submodule.smul_mem _ _ (subset_span
      (mem_insert_of_mem x₀ (mem_familyCoords_of_hasPath_nonempty hne hF).1))
  have hw1 := (coord_eq_zero_of_span_add_sum hli_b hdisj_b hold_in_C hfst_zero).2
  rcases extract_coord_zero hs hw1 with ⟨hμν0, hμνs, hmid_zero⟩
  have hsum_endpoints : ∑ q ∈ s_old, g q • (q : ℝ × ℝ) +
      μ 0 • ((zPt S₀.length hs b 0, zPt S₀.length hs b (zOut 0)) +
             (rPt S₀.length hs x₀ b 0, rPt S₀.length hs x₀ b (zOut 0))) +
      μ (Fin.last S₀.length) •
        ((zPt S₀.length hs b (Fin.last S₀.length),
          zPt S₀.length hs b (zOut (Fin.last S₀.length))) +
         (rPt S₀.length hs x₀ b (Fin.last S₀.length),
          rPt S₀.length hs x₀ b (zOut (Fin.last S₀.length)))) = 0 := by
    have h0_ne_last : (0 : Fin (S₀.length + 1)) ≠ Fin.last S₀.length := by
      intro h
      have hv := congrArg Fin.val h
      simp at hv
      omega
    have hpair_univ : (Finset.univ.filter fun k : Fin (S₀.length + 1) =>
        k = 0 ∨ k = Fin.last S₀.length) = {0, Fin.last S₀.length} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
    have hz_reduce : ∑ k : Fin (S₀.length + 1),
        μ k • (zPt S₀.length hs b k, zPt S₀.length hs b (zOut k)) =
        μ 0 • (zPt S₀.length hs b 0, zPt S₀.length hs b (zOut 0)) +
        μ (Fin.last S₀.length) •
          (zPt S₀.length hs b (Fin.last S₀.length),
           zPt S₀.length hs b (zOut (Fin.last S₀.length))) := by
      have heq : ∀ k : Fin (S₀.length + 1),
          μ k • (zPt S₀.length hs b k, zPt S₀.length hs b (zOut k)) =
          if k = 0 ∨ k = Fin.last S₀.length then
            μ k • (zPt S₀.length hs b k, zPt S₀.length hs b (zOut k))
          else 0 := by
        intro k
        by_cases hk : k = 0 ∨ k = Fin.last S₀.length
        · split_ifs; rfl
        · have hk0 : 0 < k.1 := by
            have hne0 : k.1 ≠ 0 := fun h => hk (Or.inl (Fin.ext h))
            omega
          have hks : k.1 < S₀.length := by
            have hnes : k.1 ≠ S₀.length := fun h => hk (Or.inr (Fin.ext h))
            omega
          simp [hk, (hmid_zero k hk0 hks).1]
      rw [Finset.sum_congr rfl fun k _ => heq k, ← Finset.sum_filter, hpair_univ,
        Finset.sum_pair h0_ne_last]
    have hr_reduce : ∑ k : Fin (S₀.length + 1),
        ν k • (rPt S₀.length hs x₀ b k, rPt S₀.length hs x₀ b (zOut k)) =
        μ 0 • (rPt S₀.length hs x₀ b 0, rPt S₀.length hs x₀ b (zOut 0)) +
        μ (Fin.last S₀.length) •
          (rPt S₀.length hs x₀ b (Fin.last S₀.length),
           rPt S₀.length hs x₀ b (zOut (Fin.last S₀.length))) := by
      have heq : ∀ k : Fin (S₀.length + 1),
          ν k • (rPt S₀.length hs x₀ b k, rPt S₀.length hs x₀ b (zOut k)) =
          if k = 0 ∨ k = Fin.last S₀.length then
            ν k • (rPt S₀.length hs x₀ b k, rPt S₀.length hs x₀ b (zOut k))
          else 0 := by
        intro k
        by_cases hk : k = 0 ∨ k = Fin.last S₀.length
        · split_ifs; rfl
        · have hk0 : 0 < k.1 := by
            have hne0 : k.1 ≠ 0 := fun h => hk (Or.inl (Fin.ext h))
            omega
          have hks : k.1 < S₀.length := by
            have hnes : k.1 ≠ S₀.length := fun h => hk (Or.inr (Fin.ext h))
            omega
          simp [hk, (hmid_zero k hk0 hks).2]
      rw [Finset.sum_congr rfl fun k _ => heq k, ← Finset.sum_filter, hpair_univ,
        Finset.sum_pair h0_ne_last, ← hμν0, ← hμνs]
    have htot := hsum_decomp.symm.trans hsum
    rw [hz_reduce, hr_reduce] at htot
    calc
      _ = ∑ q ∈ s_old, g q • (q : ℝ × ℝ) +
          (μ 0 • (zPt S₀.length hs b 0, zPt S₀.length hs b (zOut 0)) +
           μ (Fin.last S₀.length) •
             (zPt S₀.length hs b (Fin.last S₀.length),
              zPt S₀.length hs b (zOut (Fin.last S₀.length)))) +
          (μ 0 • (rPt S₀.length hs x₀ b 0, rPt S₀.length hs x₀ b (zOut 0)) +
           μ (Fin.last S₀.length) •
             (rPt S₀.length hs x₀ b (Fin.last S₀.length),
              rPt S₀.length hs x₀ b (zOut (Fin.last S₀.length)))) := by
        simp only [smul_add]
        abel
      _ = 0 := htot
  have hμ0_zero_and_μs_zero : μ 0 = 0 ∧ μ (Fin.last S₀.length) = 0 := by
    by_cases h0_ne : μ 0 = 0 <;> by_cases hs_ne : μ (Fin.last S₀.length) = 0
    · exact ⟨h0_ne, hs_ne⟩
    · have hp_s := hμ_path (Fin.last S₀.length) hs_ne
      rcases hasPath_zPt_backward F S₀ hs hred₀ x₀ hli_b hdisj_b S S₀.length le_rfl _
          hred hp_s (fun hlt => by omega) with ⟨hL_le, hget_back, hz_end⟩
      have hzOut_s : zOut (Fin.last S₀.length) = ⟨S₀.length - S.length, by omega⟩ :=
        hz_inj hz_end
      by_cases hL_eq : S.length = S₀.length
      · have hS_eq : S = FreeGroup.invRev S₀ := by
          have hrev_len : (FreeGroup.invRev S₀).length = S₀.length := by simp [FreeGroup.invRev]
          refine List.ext_getElem (hL_eq.trans hrev_len.symm) fun j hj₁ hj₂ => ?_
          rw [hget_back j hj₁]
          have heq_ir : FreeGroup.invRev S₀ = S₀.reverse.map invLetter := by
            induction S₀ with
            | nil => rfl
            | cons p tl ih =>
              rcases p with ⟨a, d⟩
              rw [FreeGroup.invRev, List.map_reverse] at ih ⊢
              rfl
          simp [heq_ir, List.getElem_reverse]
        have hzOut_s0 : zOut (Fin.last S₀.length) = 0 := by
          rw [hzOut_s]
          exact Fin.ext (by simp [hL_eq])
        rw [h0_ne, zero_smul, add_zero, hzOut_s0] at hsum_endpoints
        have hpair_sum : (zPt S₀.length hs b (Fin.last S₀.length), zPt S₀.length hs b 0) +
            (rPt S₀.length hs x₀ b (Fin.last S₀.length), rPt S₀.length hs x₀ b 0) = (x₀, 0) := by
          simp [Prod.mk_add_mk, zPt_last_add_rPt_last, zPt_zero_add_rPt_zero]
        rw [hpair_sum] at hsum_endpoints
        have hx₀0_in : (x₀, (0 : ℝ)) ∈ span ℚ (evalSteps F S).graph := by
          have hsmul_mem : μ (Fin.last S₀.length) • (x₀, (0 : ℝ)) ∈
              span ℚ (evalSteps F S).graph := by
            rw [eq_neg_of_add_eq_zero_right hsum_endpoints]
            refine Submodule.neg_mem _ (Submodule.sum_mem _ fun q hq => ?_)
            exact Submodule.smul_mem _ _ (subset_span (Finset.mem_filter.mp hq).2)
          simpa [inv_smul_smul₀ hs_ne] using
            Submodule.smul_mem _ (μ (Fin.last S₀.length))⁻¹ hsmul_mem
        have hswap_graph : (LinearEquiv.prodComm ℚ ℝ ℝ) '' (evalSteps F S).graph =
            (evalSteps F S₀).graph := by
          ext ⟨u, v⟩
          simp only [mem_image, Prod.exists, LinearEquiv.prodComm_apply, Prod.swap_prod_mk,
            Prod.mk.injEq, mem_evalSteps_graph]
          rw [hS_eq]
          constructor
          · rintro ⟨a, d, had, rfl, rfl⟩
            exact (hasPath_invRev F S₀ a d).mp had
          · intro huv
            exact ⟨v, u, (hasPath_invRev F S₀ v u).mpr huv, rfl, rfl⟩
        have hmap_sp : Submodule.map (LinearEquiv.prodComm ℚ ℝ ℝ).toLinearMap
            (span ℚ (evalSteps F S).graph) =
            span ℚ ((LinearEquiv.prodComm ℚ ℝ ℝ) '' (evalSteps F S).graph) :=
          Submodule.map_span (LinearEquiv.prodComm ℚ ℝ ℝ).toLinearMap (evalSteps F S).graph
        have h0x₀_in : ((0 : ℝ), x₀) ∈ span ℚ (evalSteps F S₀).graph := by
          rw [← hswap_graph, ← hmap_sp]
          exact ⟨(x₀, 0), hx₀0_in, rfl⟩
        exact False.elim (hmem h0x₀_in)
      · have hL_lt : S.length < S₀.length := Nat.lt_of_le_of_ne hL_le hL_eq
        let m : Fin (S₀.length + 1) := ⟨S₀.length - S.length, by omega⟩
        have hm_pos : 0 < m.1 := by dsimp [m]; omega
        have hm_lt : m.1 < S₀.length := by dsimp [m]; omega
        have hsnd := congrArg Prod.snd hsum_endpoints
        rw [h0_ne, zero_smul, add_zero, show zOut (Fin.last S₀.length) = m from hzOut_s] at hsnd
        have hsnd_old : (∑ q ∈ s_old, g q • (q : ℝ × ℝ)).2 = ∑ q ∈ s_old, g q • q.1.2 :=
          map_sum (LinearMap.snd ℚ ℝ ℝ) (fun q => g q • (q : ℝ × ℝ)) s_old
        rw [Prod.snd_add, Prod.smul_snd, Prod.snd_add, hsnd_old, Prod.snd_zero] at hsnd
        have hr_m : rPt S₀.length hs x₀ b m = b ⟨S₀.length - 1 + m.1, by omega⟩ :=
          rPt_eq_b_of_mid hs x₀ b m hm_pos hm_lt
        have hz_m : zPt S₀.length hs b m = b ⟨m.1, by omega⟩ :=
          zPt_eq_b_of_lt hs b m hm_lt
        let w2 : Fin (2 * S₀.length) → ℚ := fun i =>
          if i = ⟨m.1, by omega⟩ ∨ i = ⟨S₀.length - 1 + m.1, by omega⟩ then
            μ (Fin.last S₀.length)
          else 0
        have hw2_sum : ∑ i : Fin (2 * S₀.length), w2 i • b i =
            μ (Fin.last S₀.length) • (zPt S₀.length hs b m + rPt S₀.length hs x₀ b m) := by
          have hne_idx : (⟨m.1, by omega⟩ : Fin (2 * S₀.length)) ≠
              ⟨S₀.length - 1 + m.1, by omega⟩ := by
            intro h
            have hv := congrArg Fin.val h
            dsimp at hv
            omega
          simp_rw [w2, ite_smul, zero_smul, ← Finset.sum_filter]
          have hpair : (Finset.univ.filter fun i : Fin (2 * S₀.length) =>
              i = ⟨m.1, by omega⟩ ∨ i = ⟨S₀.length - 1 + m.1, by omega⟩) =
              {⟨m.1, by omega⟩, ⟨S₀.length - 1 + m.1, by omega⟩} := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton]
          rw [hpair, Finset.sum_pair hne_idx, hz_m, hr_m, smul_add]
        have hold2_in_C : ∑ q ∈ s_old, g q • q.1.2 ∈ span ℚ C := by
          refine Submodule.sum_mem _ fun q hq => ?_
          have hF : HasPath F S q.1.1 q.1.2 := (Finset.mem_filter.mp hq).2
          exact Submodule.smul_mem _ _ (subset_span
            (mem_insert_of_mem x₀ (mem_familyCoords_of_hasPath_nonempty hne hF).2))
        rw [← hw2_sum] at hsnd
        have hw2_zero := (coord_eq_zero_of_span_add_sum hli_b hdisj_b hold2_in_C hsnd).2
          ⟨m.1, by omega⟩
        exact False.elim (hs_ne (by simpa [w2] using hw2_zero))
    · have hp_0 := hμ_path 0 h0_ne
      rcases hasPath_zPt_forward F S₀ hs hred₀ x₀ hli_b hdisj_b S 0 (Nat.zero_le _) _
          hred hp_0 (fun hlt => by omega) with ⟨hL_le, hget_fwd, hz_end⟩
      have hzOut_0 : zOut 0 = ⟨S.length, by omega⟩ := by
        apply hz_inj
        simpa using hz_end
      by_cases hL_eq : S.length = S₀.length
      · have hS_eq : S = S₀ :=
          List.ext_getElem hL_eq fun j hj₁ _ => by simpa using hget_fwd j hj₁
        have hzOut_0s : zOut 0 = Fin.last S₀.length := by
          rw [hzOut_0]
          exact Fin.ext hL_eq
        rw [hs_ne, zero_smul, add_zero, hzOut_0s] at hsum_endpoints
        have hpair_sum : (zPt S₀.length hs b 0, zPt S₀.length hs b (Fin.last S₀.length)) +
            (rPt S₀.length hs x₀ b 0, rPt S₀.length hs x₀ b (Fin.last S₀.length)) = (0, x₀) := by
          simp [Prod.mk_add_mk, zPt_zero_add_rPt_zero, zPt_last_add_rPt_last]
        rw [hpair_sum] at hsum_endpoints
        have h0x₀_in : ((0 : ℝ), x₀) ∈ span ℚ (evalSteps F S₀).graph := by
          rw [← hS_eq]
          have hsmul_mem : μ 0 • ((0 : ℝ), x₀) ∈ span ℚ (evalSteps F S).graph := by
            rw [eq_neg_of_add_eq_zero_right hsum_endpoints]
            refine Submodule.neg_mem _ (Submodule.sum_mem _ fun q hq => ?_)
            exact Submodule.smul_mem _ _ (subset_span (Finset.mem_filter.mp hq).2)
          simpa [inv_smul_smul₀ h0_ne] using Submodule.smul_mem _ (μ 0)⁻¹ hsmul_mem
        exact False.elim (hmem h0x₀_in)
      · have hL_lt : S.length < S₀.length := Nat.lt_of_le_of_ne (by omega) hL_eq
        let m : Fin (S₀.length + 1) := ⟨S.length, by omega⟩
        have hm_lt : m.1 < S₀.length := hL_lt
        have hsnd := congrArg Prod.snd hsum_endpoints
        rw [hs_ne, zero_smul, add_zero, show zOut 0 = m from hzOut_0] at hsnd
        have hsnd_old : (∑ q ∈ s_old, g q • (q : ℝ × ℝ)).2 = ∑ q ∈ s_old, g q • q.1.2 :=
          map_sum (LinearMap.snd ℚ ℝ ℝ) (fun q => g q • (q : ℝ × ℝ)) s_old
        rw [Prod.snd_add, Prod.smul_snd, Prod.snd_add, hsnd_old, Prod.snd_zero] at hsnd
        have hr_m : rPt S₀.length hs x₀ b m = b ⟨S₀.length - 1 + m.1, by omega⟩ :=
          rPt_eq_b_of_mid hs x₀ b m hL_pos hm_lt
        have hz_m : zPt S₀.length hs b m = b ⟨m.1, by omega⟩ :=
          zPt_eq_b_of_lt hs b m hm_lt
        let w2 : Fin (2 * S₀.length) → ℚ := fun i =>
          if i = ⟨m.1, by omega⟩ ∨ i = ⟨S₀.length - 1 + m.1, by omega⟩ then μ 0 else 0
        have hw2_sum : ∑ i : Fin (2 * S₀.length), w2 i • b i =
            μ 0 • (zPt S₀.length hs b m + rPt S₀.length hs x₀ b m) := by
          have hne_idx : (⟨m.1, by omega⟩ : Fin (2 * S₀.length)) ≠
              ⟨S₀.length - 1 + m.1, by omega⟩ := by
            intro h
            have hv := congrArg Fin.val h
            dsimp [m] at hv
            omega
          simp_rw [w2, ite_smul, zero_smul, ← Finset.sum_filter]
          have hpair : (Finset.univ.filter fun i : Fin (2 * S₀.length) =>
              i = ⟨m.1, by omega⟩ ∨ i = ⟨S₀.length - 1 + m.1, by omega⟩) =
              {⟨m.1, by omega⟩, ⟨S₀.length - 1 + m.1, by omega⟩} := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton]
          rw [hpair, Finset.sum_pair hne_idx, hz_m, hr_m, smul_add]
        have hold2_in_C : ∑ q ∈ s_old, g q • q.1.2 ∈ span ℚ C := by
          refine Submodule.sum_mem _ fun q hq => ?_
          have hF : HasPath F S q.1.1 q.1.2 := (Finset.mem_filter.mp hq).2
          exact Submodule.smul_mem _ _ (subset_span
            (mem_insert_of_mem x₀ (mem_familyCoords_of_hasPath_nonempty hne hF).2))
        rw [← hw2_sum] at hsnd
        have hw2_zero := (coord_eq_zero_of_span_add_sum hli_b hdisj_b hold2_in_C hsnd).2
          ⟨m.1, by omega⟩
        exact False.elim (h0_ne (by simpa [w2] using hw2_zero))
    · have hp_0 := hμ_path 0 h0_ne
      have hp_s := hμ_path (Fin.last S₀.length) hs_ne
      rcases hasPath_zPt_forward F S₀ hs hred₀ x₀ hli_b hdisj_b S 0 (Nat.zero_le _) _
          hred hp_0 (fun hlt => by omega) with ⟨_, hget_fwd, hz_end0⟩
      rcases hasPath_zPt_backward F S₀ hs hred₀ x₀ hli_b hdisj_b S S₀.length le_rfl _
          hred hp_s (fun hlt => by omega) with ⟨hL_les, hget_back, hz_ends⟩
      have hnot_eq_s : S.length ≠ S₀.length := by
        intro hL_eq
        by_cases heven : S₀.length % 2 = 0
        · let m := S₀.length / 2
          have hj_lt : m - 1 < S.length := by dsimp [m]; omega
          have h1 := hget_fwd (m - 1) hj_lt
          have h2 := hget_back (m - 1) hj_lt
          have heq_m : S₀[0 + (m - 1)]'(by omega) =
              invLetter (S₀[S₀.length - 1 - (m - 1)]'(by omega)) := h1.symm.trans h2
          have hm1_lt : (m - 1) + 1 < S₀.length := by dsimp [m]; omega
          have hrhs : S₀[S₀.length - 1 - (m - 1)]'(by omega) = S₀[(m - 1) + 1]'hm1_lt := by
            congr 1
            dsimp [m]
            omega
          have hlhs : S₀[0 + (m - 1)]'(by omega) =
              S₀[m - 1]'((Nat.lt_succ_self _).trans hm1_lt) := by
            congr 1
            omega
          rw [hlhs, hrhs] at heq_m
          exact getElem_ne_invLetter_succ hred₀ (m - 1) hm1_lt heq_m
        · let m := S₀.length / 2
          have hj_lt : m < S.length := by dsimp [m]; omega
          have h1 := hget_fwd m hj_lt
          have h2 := hget_back m hj_lt
          have heq_m : S₀[0 + m]'(by omega) =
              invLetter (S₀[S₀.length - 1 - m]'(by omega)) := h1.symm.trans h2
          have hm_lt : m < S₀.length := by dsimp [m]; omega
          have hrhs : S₀[S₀.length - 1 - m]'(by omega) = S₀[m]'hm_lt := by
            congr 1
            dsimp [m]
            omega
          have hlhs : S₀[0 + m]'(by omega) = S₀[m]'hm_lt := by congr 1; omega
          rw [hlhs, hrhs] at heq_m
          have h2' := congrArg Prod.snd heq_m
          rw [invLetter_snd] at h2'
          cases (S₀[m]'hm_lt).2 <;> simp at h2'
      have hnot_half : S.length ≠ S₀.length - S.length := by
        intro hhalf
        have hj_lt : S.length - 1 < S.length := by omega
        have h1 := hget_fwd (S.length - 1) hj_lt
        have h2 := hget_back (S.length - 1) hj_lt
        have heq_l : S₀[0 + (S.length - 1)]'(by omega) =
            invLetter (S₀[S₀.length - 1 - (S.length - 1)]'(by omega)) := h1.symm.trans h2
        have hl1_lt : (S.length - 1) + 1 < S₀.length := by omega
        have hrhs : S₀[S₀.length - 1 - (S.length - 1)]'(by omega) =
            S₀[(S.length - 1) + 1]'hl1_lt := by
          congr 1
          omega
        have hlhs : S₀[0 + (S.length - 1)]'(by omega) =
            S₀[S.length - 1]'((Nat.lt_succ_self _).trans hl1_lt) := by congr 1; omega
        rw [hlhs, hrhs] at heq_l
        exact getElem_ne_invLetter_succ hred₀ (S.length - 1) hl1_lt heq_l
      have hL_lt : S.length < S₀.length := Nat.lt_of_le_of_ne hL_les hnot_eq_s
      let m₀ : Fin (S₀.length + 1) := ⟨S.length, by omega⟩
      let m₁ : Fin (S₀.length + 1) := ⟨S₀.length - S.length, by omega⟩
      have hzOut_0 : zOut 0 = m₀ := by
        apply hz_inj
        simpa [m₀] using hz_end0
      have hzOut_s : zOut (Fin.last S₀.length) = m₁ := hz_inj hz_ends
      have hm₀_ne_m₁ : m₀ ≠ m₁ := fun h => hnot_half (congrArg Fin.val h)
      have hsnd := congrArg Prod.snd hsum_endpoints
      have hsnd_old : (∑ q ∈ s_old, g q • (q : ℝ × ℝ)).2 = ∑ q ∈ s_old, g q • q.1.2 :=
        map_sum (LinearMap.snd ℚ ℝ ℝ) (fun q => g q • (q : ℝ × ℝ)) s_old
      rw [hzOut_0, hzOut_s, Prod.snd_add, Prod.snd_add, Prod.smul_snd, Prod.smul_snd,
        Prod.snd_add, Prod.snd_add, hsnd_old, Prod.snd_zero] at hsnd
      let μ₂ : Fin (S₀.length + 1) → ℚ := fun k =>
        if k = m₀ then μ 0 else if k = m₁ then μ (Fin.last S₀.length) else 0
      have hpair_m : (Finset.univ.filter fun k : Fin (S₀.length + 1) => k = m₀ ∨ k = m₁) =
          {m₀, m₁} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
      have hμ₂_m₀ : μ₂ m₀ = μ 0 := by simp [μ₂]
      have hμ₂_m₁ : μ₂ m₁ = μ (Fin.last S₀.length) := by
        have hm₁_ne : m₁ ≠ m₀ := hm₀_ne_m₁.symm
        simp [μ₂, hm₁_ne]
      have hpair_z : ∑ k : Fin (S₀.length + 1), μ₂ k • zPt S₀.length hs b k =
          μ 0 • zPt S₀.length hs b m₀ +
          μ (Fin.last S₀.length) • zPt S₀.length hs b m₁ := by
        have heq : ∀ k : Fin (S₀.length + 1),
            μ₂ k • zPt S₀.length hs b k =
            if k = m₀ ∨ k = m₁ then μ₂ k • zPt S₀.length hs b k else 0 := by
          intro k
          by_cases hk : k = m₀ ∨ k = m₁
          · split_ifs; rfl
          · have h1 : k ≠ m₀ := fun h => hk (Or.inl h)
            have h2 : k ≠ m₁ := fun h => hk (Or.inr h)
            simp [μ₂, h1, h2]
        rw [Finset.sum_congr rfl fun k _ => heq k, ← Finset.sum_filter, hpair_m,
          Finset.sum_pair hm₀_ne_m₁, hμ₂_m₀, hμ₂_m₁]
      have hpair_r : ∑ k : Fin (S₀.length + 1), μ₂ k • rPt S₀.length hs x₀ b k =
          μ 0 • rPt S₀.length hs x₀ b m₀ +
          μ (Fin.last S₀.length) • rPt S₀.length hs x₀ b m₁ := by
        have heq : ∀ k : Fin (S₀.length + 1),
            μ₂ k • rPt S₀.length hs x₀ b k =
            if k = m₀ ∨ k = m₁ then μ₂ k • rPt S₀.length hs x₀ b k else 0 := by
          intro k
          by_cases hk : k = m₀ ∨ k = m₁
          · split_ifs; rfl
          · have h1 : k ≠ m₀ := fun h => hk (Or.inl h)
            have h2 : k ≠ m₁ := fun h => hk (Or.inr h)
            simp [μ₂, h1, h2]
        rw [Finset.sum_congr rfl fun k _ => heq k, ← Finset.sum_filter, hpair_m,
          Finset.sum_pair hm₀_ne_m₁, hμ₂_m₀, hμ₂_m₁]
      have hsnd_comb : (∑ q ∈ s_old, g q • q.1.2) +
          ((∑ k : Fin (S₀.length + 1), μ₂ k • zPt S₀.length hs b k) +
           (∑ k : Fin (S₀.length + 1), μ₂ k • rPt S₀.length hs x₀ b k)) = 0 := by
        rw [hpair_z, hpair_r]
        simp only [smul_add] at hsnd
        linarith
      rw [sum_zPt_add_sum_rPt_eq, ← add_assoc] at hsnd_comb
      have hold2_in_C : (∑ q ∈ s_old, g q • q.1.2) + μ₂ (Fin.last S₀.length) • x₀ ∈ span ℚ C := by
        refine Submodule.add_mem _ (Submodule.sum_mem _ fun q hq => ?_)
          (Submodule.smul_mem _ _ (subset_span hx₀C))
        have hF : HasPath F S q.1.1 q.1.2 := (Finset.mem_filter.mp hq).2
        exact Submodule.smul_mem _ _ (subset_span
          (mem_insert_of_mem x₀ (mem_familyCoords_of_hasPath_nonempty hne hF).2))
      have hw2 := (coord_eq_zero_of_span_add_sum hli_b hdisj_b hold2_in_C hsnd_comb).2
      have hm₀_mid := (extract_coord_zero hs hw2).2.2 m₀ hL_pos hL_lt
      exact False.elim (h0_ne (hμ₂_m₀ ▸ hm₀_mid.1))
  have hμ_all_zero : ∀ k : Fin (S₀.length + 1), μ k = 0 := by
    intro k
    by_cases hk0 : k = 0
    · exact hk0 ▸ hμ0_zero_and_μs_zero.1
    · by_cases hks : k = Fin.last S₀.length
      · exact hks ▸ hμ0_zero_and_μs_zero.2
      · have hpos : 0 < k.1 := by
          have hne0 : k.1 ≠ 0 := fun h => hk0 (Fin.ext h)
          omega
        have hlt : k.1 < S₀.length := by
          have hnes : k.1 ≠ S₀.length := fun h => hks (Fin.ext h)
          omega
        exact (hmid_zero k hpos hlt).1
  have hν_all_zero : ∀ k : Fin (S₀.length + 1), ν k = 0 := by
    intro k
    by_cases hk0 : k = 0
    · rw [hk0, ← hμν0, hμ0_zero_and_μs_zero.1]
    · by_cases hks : k = Fin.last S₀.length
      · rw [hks, ← hμνs, hμ0_zero_and_μs_zero.2]
      · have hpos : 0 < k.1 := by
          have hne0 : k.1 ≠ 0 := fun h => hk0 (Fin.ext h)
          omega
        have hlt : k.1 < S₀.length := by
          have hnes : k.1 ≠ S₀.length := fun h => hks (Fin.ext h)
          omega
        exact (hmid_zero k hpos hlt).2
  have hs_old_sum : ∑ q ∈ s_old, g q • (q : ℝ × ℝ) = 0 := by
    have htot := hsum_decomp.symm.trans hsum
    simpa [hμ_all_zero, hν_all_zero] using htot
  let emb : { q // q ∈ s_old } → (evalSteps F S).graph :=
    fun q => ⟨q.1.1, (Finset.mem_filter.mp q.2).2⟩
  have hemb_inj : Injective emb := by
    intro a d had
    have hv : (emb a : ℝ × ℝ) = (emb d : ℝ × ℝ) := congrArg Subtype.val had
    exact Subtype.ext (Subtype.ext hv)
  have hli_old : LinearIndependent ℚ (fun q : { q // q ∈ s_old } => (q.1.1 : ℝ × ℝ)) :=
    (hplif S hne hred).linearIndependent.comp emb hemb_inj
  rw [Fintype.linearIndependent_iff] at hli_old
  have hsub_old : ∑ q : { q // q ∈ s_old }, g q.1 • (q.1.1 : ℝ × ℝ) = 0 := by
    rw [Finset.univ_eq_attach,
      Finset.sum_attach s_old (fun q : (evalSteps F' S).graph => g q • (q : ℝ × ℝ))]
    exact hs_old_sum
  intro q hqs
  rcases hasPath_stepIFamily_partition F S₀ hs hred₀ x₀ hli_b hdisj_b S q.1.1 q.1.2 q.2 with
    hF | ⟨j, _, hj, _⟩ | ⟨j, _, hj, _⟩
  · exact hli_old (fun r => g r.1) hsub_old ⟨q, Finset.mem_filter.mpr ⟨hqs, hF⟩⟩
  · rw [← hμ_apply q hqs j hj]
    exact hμ_all_zero j
  · rw [← hν_apply q hqs j hj]
    exact hν_all_zero j

/-- **Combined Successor Stage Extension** (Steps I + II + III of `main.tex:160-284`):
Given `WordPLIF F`, `#(⋃ β, (F β).graph) < 𝔠`, a nonempty reduced step list `S₀`, a generator
index `β₀ : ι`, and `x₀ : ℝ`, there exists `F₃ : ι → PartialBij` extending `F` by finitely many
pairs across all generators such that `(0, x₀) ∈ span ℚ (evalSteps F₃ S₀).graph` (condition V),
`x₀ ∈ (F₃ β₀).dom` (condition VI), `x₀ ∈ (F₃ β₀).rng` (condition VII), and `WordPLIF F₃`
(condition I). -/
theorem exists_stage_extension_wordPLIF {ι : Type*} (F : ι → PartialBij)
    (hplif : WordPLIF F) (hcard : #(⋃ β : ι, (F β).graph) < 𝔠)
    (S₀ : List (ι × Bool)) (hne₀ : S₀ ≠ []) (hred₀ : FreeGroup.IsReduced S₀)
    (β₀ : ι) (x₀ : ℝ) :
    ∃ F₃ : ι → PartialBij,
      (∀ β, F β ≤ F₃ β) ∧
      (0, x₀) ∈ span ℚ (evalSteps F₃ S₀).graph ∧
      x₀ ∈ (F₃ β₀).dom ∧
      x₀ ∈ (F₃ β₀).rng ∧
      (⋃ β, (F₃ β).graph \ (F β).graph).Finite ∧
      WordPLIF F₃ := by
  have hc₀ : #(familyCoords F) < 𝔠 := card_familyCoords_lt_of_card_iUnion_lt hcard
  rcases exists_vertical_span_extension_wordPLIF F hplif hc₀ S₀ hne₀ hred₀ x₀ with
    ⟨F₁, hle₁, hvert₁, hfin₁, hplif₁⟩
  have hcard₁ : #(⋃ β : ι, (F₁ β).graph) < 𝔠 := by
    have hsub : (⋃ β : ι, (F₁ β).graph) ⊆
        (⋃ β : ι, (F β).graph) ∪ (⋃ β : ι, (F₁ β).graph \ (F β).graph) := by
      intro q hq
      rw [mem_iUnion] at hq
      rcases hq with ⟨β, hqβ⟩
      by_cases hqF : q ∈ (F β).graph
      · exact Or.inl (mem_iUnion.mpr ⟨β, hqF⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨β, hqβ, hqF⟩)
    have hfin_lt : #(⋃ β : ι, (F₁ β).graph \ (F β).graph) < 𝔠 :=
      hfin₁.lt_aleph0.trans aleph0_lt_continuum
    exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt <|
      (Cardinal.mk_union_le _ _).trans_lt <|
        Cardinal.add_lt_of_lt aleph0_le_continuum hcard hfin_lt
  have hc₁ : #(familyCoords F₁) < 𝔠 := card_familyCoords_lt_of_card_iUnion_lt hcard₁
  rcases exists_dom_extension_wordPLIF F₁ hplif₁ hc₁ β₀ x₀ with
    ⟨F₂, hle₂, hdom₂, hfin₂, hplif₂⟩
  have hcard₂ : #(⋃ β : ι, (F₂ β).graph) < 𝔠 := by
    have hsub : (⋃ β : ι, (F₂ β).graph) ⊆
        (⋃ β : ι, (F₁ β).graph) ∪ (⋃ β : ι, (F₂ β).graph \ (F₁ β).graph) := by
      intro q hq
      rw [mem_iUnion] at hq
      rcases hq with ⟨β, hqβ⟩
      by_cases hqF₁ : q ∈ (F₁ β).graph
      · exact Or.inl (mem_iUnion.mpr ⟨β, hqF₁⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨β, hqβ, hqF₁⟩)
    have hfin_lt : #(⋃ β : ι, (F₂ β).graph \ (F₁ β).graph) < 𝔠 :=
      hfin₂.lt_aleph0.trans aleph0_lt_continuum
    exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt <|
      (Cardinal.mk_union_le _ _).trans_lt <|
        Cardinal.add_lt_of_lt aleph0_le_continuum hcard₁ hfin_lt
  have hc₂ : #(familyCoords F₂) < 𝔠 := card_familyCoords_lt_of_card_iUnion_lt hcard₂
  rcases exists_rng_extension_wordPLIF F₂ hplif₂ hc₂ β₀ x₀ with
    ⟨F₃, hle₃, hrng₃, hfin₃, hplif₃⟩
  have hle_13 : ∀ β, F₁ β ≤ F₃ β := fun β => (hle₂ β).trans (hle₃ β)
  refine ⟨F₃, fun β => (hle₁ β).trans (hle_13 β), ?_, ?_, hrng₃, ?_, hplif₃⟩
  · exact span_mono (evalSteps_mono hle_13 S₀) hvert₁
  · exact PartialBij.dom_mono (hle₃ β₀) hdom₂
  · refine ((hfin₁.union hfin₂).union hfin₃).subset ?_
    intro q hq
    rw [mem_iUnion] at hq
    rcases hq with ⟨β, hq₃, hq₀⟩
    by_cases hq₂ : q ∈ (F₂ β).graph
    · by_cases hq₁ : q ∈ (F₁ β).graph
      · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨β, hq₁, hq₀⟩))
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨β, hq₂, hq₁⟩))
    · exact Or.inr (mem_iUnion.mpr ⟨β, hq₃, hq₂⟩)

end Papers.arxiv_2306_12445
