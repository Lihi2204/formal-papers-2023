module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Wojciech Bielas, Mateusz Kula, Szymon Plewik, "On compact subsets of the reals",
   arXiv:2312.13047 (v1), https://arxiv.org/abs/2312.13047. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2312_13047.LCantorvalLimit

import TauCeti.Topology.ConnectedComponents

/-!
# Construction of `L`-Cantorvals and Special `L`-Cantorvals (`arXiv:2312.13047`, Section 3)

This module formalizes the characterization theorem for compact metric spaces homeomorphic to
`L`-Cantorvals and its special `L`-Cantorval specialization from Section 3 of
Wojciech Bielas, Mateusz Kula, and Szymon Plewik, *On compact subsets of the reals*
(`arXiv:2312.13047v1`):
1. Theorem 9 (`\label{thm11}`, `exists_homeomorph_isLCantorval_of_hasArcOpenComponents`): any
   nonempty compact metric space satisfying condition $(\star)$ whose nonempty clopen subsets each
   contain a nontrivial component with a unique free endpoint is homeomorphic to an `L`-Cantorval.
2. Corollary 13 (`exists_homeomorph_isSpecialLCantorval_of_dense_nontrivial`): if moreover the
   union of nontrivial components is dense and every nontrivial component has a unique free
   endpoint, then the space is homeomorphic to a special `L`-Cantorval.

## Source correspondence (`main.tex`, `arXiv:2312.13047v1`)

- Section 3, Theorem 9 (`\label{thm11}`, lines 339--377):
  `exists_homeomorph_isLCantorval_of_hasArcOpenComponents`.
- Section 3, Corollary 13 (lines 422--430):
  `exists_homeomorph_isSpecialLCantorval_of_dense_nontrivial`.
-/

public section

open Filter Function Metric Set TopologicalSpace Topology

namespace Papers.arxiv_2312_13047

/-! ### Theorem 9 (`\label{thm11}`) and Corollary 13 -/

section Theorem9AndCorollary13

private lemma gap_sSup_mem_interval_of_limit {X₁ I_min : Set ℝ} (hX₁c : IsCompact X₁)
    (hsInf_min : sInf X₁ ∈ I_min) (G_enum : ℕ → ↥(gapsOf X₁))
    {g : ℕ → ℝ → ℝ} {act : ℕ → Bool} {f : ℕ → ℝ → ℝ} {V : ℕ → ℕ → Set ℝ}
    {p q : ℕ → ℝ} {aSeq : ℕ → ℕ → ℝ} {iSeq : ℕ → ℕ → Set ℝ}
    (hg0 : g 0 = id) (hg_succ : ∀ n : ℕ, g (n + 1) = f n ∘ g n)
    (hg_homeo : ∀ n : ℕ, ∃ e : ↥X₁ ≃ₜ ↥(g n '' X₁), ∀ x : ↥X₁, (e x : ℝ) = g n x.1)
    (hsInf_g : ∀ n : ℕ, sInf (g n '' X₁) = sInf X₁)
    (hact_iff : ∀ i : ℕ, act i = true ↔
      (∀ j : ℕ, j < i → G_enum j ≠ G_enum i) ∧
        ∃ p₀ q₀ : ℝ, p₀ < q₀ ∧ (G_enum i).1 = Ioo p₀ q₀ ∧
          connectedComponentIn X₁ q₀ = {q₀})
    (hact_false : ∀ i : ℕ, act i = false → f i = id)
    (hact_q : ∀ i : ℕ, act i = true →
      ∃ p₀ q₀ : ℝ, p₀ < q₀ ∧ (G_enum i).1 = Ioo p₀ q₀ ∧
        connectedComponentIn X₁ q₀ = {q₀} ∧ q i = g (i + 1) q₀ ∧ q i = g i q₀)
    (hact_true : ∀ i : ℕ, act i = true →
      p i < q i ∧
      IsRightGapCorrection (g i '' X₁) (p i) (q i) ((1 / 2 : ℝ) ^ (i + 2)) (f i) (V i) ∧
      (∃ η : ℝ, 0 < η ∧ η < min (q i - p i) ((1 / 2 : ℝ) ^ (i + 2)) ∧
        (⋃ k : ℕ, V i k) = (g i '' X₁) ∩ Ioo (q i) (q i + η)) ∧
      q i ∈ g (i + 1) '' X₁ ∧
      connectedComponentIn (g (i + 1) '' X₁) (q i) = {q i} ∧
      (∀ k : ℕ, 0 < k → aSeq i k ∈ iSeq i k ∧ iSeq i k ∈ intervalsOf (g (i + 1) '' X₁) ∧
        sInf (iSeq i k) = aSeq i k ∧ aSeq i k < q i ∧
        f i (sInf (V i k)) = aSeq i k ∧ iSeq i k ⊆ Ioo (p i) (q i)) ∧
      (∀ {j k : ℕ}, 0 < j → j < k → aSeq i j < aSeq i k) ∧
      (∀ r < q i, ∃ k : ℕ, 0 < k ∧ r < aSeq i k))
    (hbar_step : ∀ {i j : ℕ}, i < j → act i = true → act j = true →
      ∀ c : ℝ, (c = q i ∨ ∃ k > 0, c = aSeq i k) → c ≠ q j ∧ c ∉ ⋃ l > 0, V j l)
    {h : ℝ → ℝ} (hh_eq : h = fun x ↦ ⨅ n : ℕ, g n x)
    (hX_inf_ne : (h '' X₁).Nonempty) (hX_inf_c : IsCompact (h '' X₁))
    (e_inf : ↥X₁ ≃ₜ ↥(h '' X₁)) (he_inf_app : ∀ x : ↥X₁, (e_inf x : ℝ) = h x.1)
    (hI_min_inf : I_min ∈ intervalsOf (h '' X₁)) (hsInf_inf_eq : sInf (h '' X₁) = sInf X₁)
    (hh_inj : InjOn h X₁)
    (hg_anti : ∀ x ∈ X₁, Antitone (fun n ↦ g n x))
    (hh_bdd : ∀ x ∈ X₁, BddBelow (range fun n ↦ g n x))
    (hh_approx : ∀ x ∈ X₁, ∀ n : ℕ, 0 ≤ g n x - h x ∧ g n x - h x ≤ (1 / 2 : ℝ) ^ n)
    (hbar_stay : ∀ {i m : ℕ}, i + 1 ≤ m → act i = true →
      ∀ {c : ℝ}, (c = q i ∨ ∃ k > 0, c = aSeq i k) →
        c ∈ g m '' X₁ ∧ ∀ z ∈ X₁, c ≤ g (i + 1) z → c ≤ g m z)
    (hG_surj : Surjective G_enum) :
    ∀ G ∈ gapsOf (h '' X₁), BddAbove G → ∃ I ∈ intervalsOf (h '' X₁), sSup G ∈ I := by
  let X_inf : Set ℝ := h '' X₁
  have hh_def : ∀ x, h x = ⨅ n : ℕ, g n x := fun x ↦ congrFun hh_eq x
  intro G hG hGb
  rcases IsGapOf.eq_Iio_or_Ioi_or_Ioo hX_inf_c hX_inf_ne hG with
    rfl | rfl | ⟨c, d, hcd, _, hd_inf, hcd_compl, rfl⟩
  · rw [csSup_Iio]
    exact ⟨I_min, hI_min_inf, hsInf_inf_eq ▸ hsInf_min⟩
  · exact absurd rfl ((IsGapOf.bddAbove_iff_ne_Ioi hX_inf_c hX_inf_ne hG).mp hGb)
  · rw [csSup_Ioo hcd]
    by_contra hno_int
    push Not at hno_int
    have hd_triv : connectedComponentIn X_inf d = {d} := by
      by_contra hne
      have hnt : (connectedComponentIn X_inf d).Nontrivial :=
        (Set.nontrivial_iff_ne_singleton (mem_connectedComponentIn hd_inf)).mpr hne
      exact hno_int _ (mem_intervalsOf_iff.mpr ⟨⟨d, hd_inf, rfl⟩, hnt⟩)
        (mem_connectedComponentIn hd_inf)
    obtain ⟨x_star, hx_star, hd_eq⟩ := hd_inf
    have hx_star_triv : connectedComponentIn X₁ x_star = {x_star} := by
      have himg := image_connectedComponentIn_of_homeomorph e_inf he_inf_app hx_star
      rw [hd_eq, hd_triv] at himg
      ext z
      refine ⟨fun hz ↦ ?_, fun hz ↦ (mem_singleton_iff.mp hz).symm ▸
        mem_connectedComponentIn hx_star⟩
      have hhz : h z ∈ ({d} : Set ℝ) := himg ▸ mem_image_of_mem h hz
      exact hh_inj (connectedComponentIn_subset X₁ x_star hz) hx_star
        ((mem_singleton_iff.mp hhz).trans hd_eq.symm)
    have hiSeq_stay : ∀ {m k : ℕ}, act m = true → 0 < k →
        ∀ j : ℕ, m + 1 ≤ j →
          iSeq m k ∈ intervalsOf (g j '' X₁) ∧
          ∀ z ∈ X₁, g (m + 1) z ∈ iSeq m k → g j z = g (m + 1) z := by
      intro m k hm_act hk0 j hij
      induction j with
      | zero => omega
      | succ j ih =>
        rcases eq_or_lt_of_le hij with heq | hlt
        · rw [show j = m by omega]
          exact ⟨((hact_true m hm_act).2.2.2.2.2.1 k hk0).2.1, fun _ _ _ ↦ rfl⟩
        · obtain ⟨hi_int, hz_eq⟩ := ih (Nat.lt_succ_iff.mp hlt)
          by_cases hj_act : act j = true
          · obtain ⟨_, hcorr_j, _⟩ := hact_true j hj_act
            have hk_spec := (hact_true m hm_act).2.2.2.2.2.1 k hk0
            obtain ⟨_, hc_notin⟩ := hbar_step (by omega) hm_act hj_act (aSeq m k)
              (Or.inr ⟨k, hk0, rfl⟩)
            have hpres := hcorr_j.preserve_interval_mem hi_int hk_spec.1 hc_notin
            refine ⟨?_, fun z hzX₁ hz_mem ↦ ?_⟩
            · rw [hg_succ j, image_comp]; exact hpres.2.2.2
            · rw [hg_succ j, comp_apply, hz_eq z hzX₁ hz_mem]
              exact hpres.2.1 (g (m + 1) z) hz_mem
          · have hf_id : f j = id := hact_false j (Bool.eq_false_iff.mpr hj_act)
            rw [hg_succ j, hf_id, id_comp]
            exact ⟨hi_int, hz_eq⟩
    have hiSeq_inf : ∀ {m k : ℕ}, act m = true → 0 < k →
        iSeq m k ∈ intervalsOf X_inf := by
      intro m k hm_act hk0
      have hk_spec := (hact_true m hm_act).2.2.2.2.2.1 k hk0
      obtain ⟨z₀, hz₀X₁, hz₀_eq⟩ := (mem_intervalsOf_iff.mp hk_spec.2.1).subset hk_spec.1
      obtain ⟨e_m1, he_m1⟩ := hg_homeo (m + 1)
      let I_pre := connectedComponentIn X₁ z₀
      have hI_pre_sub : I_pre ⊆ X₁ := connectedComponentIn_subset X₁ z₀
      have hI_pre_img : g (m + 1) '' I_pre = iSeq m k := by
        rw [image_connectedComponentIn_of_homeomorph e_m1 he_m1 hz₀X₁, hz₀_eq]
        obtain ⟨⟨w, _, hweq⟩, _⟩ := isIntervalOf_iff.mp (mem_intervalsOf_iff.mp hk_spec.2.1)
        have ha_w := hweq ▸ hk_spec.1
        exact (connectedComponentIn_eq ha_w).symm.trans hweq.symm
      have hI_pre_int : I_pre ∈ intervalsOf X₁ :=
        (intervalsOf_image_homeomorph_iff e_m1 he_m1 hI_pre_sub).mp (hI_pre_img ▸ hk_spec.2.1)
      have hI_inf_img : h '' I_pre = iSeq m k := by
        have hhz_eq : ∀ z ∈ I_pre, h z = g (m + 1) z := fun z hzI ↦ by
          have hz_mem : g (m + 1) z ∈ iSeq m k :=
            hI_pre_img ▸ mem_image_of_mem _ hzI
          rw [hh_def z]
          refine le_antisymm (ciInf_le (hh_bdd z (hI_pre_sub hzI)) (m + 1)) (le_ciInf fun n ↦ ?_)
          rcases le_or_gt (m + 1) n with hmn | hnm
          · exact ((hiSeq_stay hm_act hk0 n hmn).2 z (hI_pre_sub hzI) hz_mem).ge
          · exact hg_anti z (hI_pre_sub hzI) hnm.le
        rw [← hI_pre_img]
        ext y
        exact ⟨by rintro ⟨z, hzI, rfl⟩; exact ⟨z, hzI, (hhz_eq z hzI).symm⟩,
          by rintro ⟨z, hzI, rfl⟩; exact ⟨z, hzI, hhz_eq z hzI⟩⟩
      rw [← hI_inf_img]
      exact (intervalsOf_image_homeomorph_iff e_inf he_inf_app hI_pre_sub).mpr hI_pre_int
    have hd_ne_q : ∀ m : ℕ, act m = true → d ≠ q m := by
      intro m hm_act heq
      obtain ⟨k, hk0, hck⟩ := (hact_true m hm_act).2.2.2.2.2.2.2 c (heq ▸ hcd)
      have hk_spec := (hact_true m hm_act).2.2.2.2.2.1 k hk0
      have ha_oo : aSeq m k ∈ Ioo c d := ⟨hck, heq ▸ hk_spec.2.2.2.1⟩
      exact hcd_compl ha_oo
        ((mem_intervalsOf_iff.mp (hiSeq_inf hm_act hk0)).subset hk_spec.1)
    by_cases hdrop : ∀ N : ℕ, ∃ m ≥ N, g (m + 1) x_star < g m x_star
    · obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hcd) (by norm_num : (1 / 2 : ℝ) < 1)
      obtain ⟨m, hmN, hm_drop⟩ := hdrop N
      have hm_act : act m = true := by
        by_contra hnot
        have hf_id := hact_false m (Bool.eq_false_iff.mpr hnot)
        rw [hg_succ m, hf_id, id_comp] at hm_drop
        exact hm_drop.false
      obtain ⟨_, hcorr_m, ⟨η, _, hη_lt, hUm⟩, _, _, hseq_m, _⟩ := hact_true m hm_act
      have hm_in_U : g m x_star ∈ ⋃ k > 0, V m k := by
        by_contra hnotin
        have hf_id : f m (g m x_star) = g m x_star :=
          (isRightGapCorrection_iff.mp hcorr_m).2.2.2.2.2.2.2.2.2.2 (g m x_star)
            ⟨mem_image_of_mem _ hx_star, hnotin⟩
        rw [hg_succ m, comp_apply, hf_id] at hm_drop
        exact hm_drop.false
      simp only [mem_iUnion, exists_prop] at hm_in_U
      obtain ⟨k, hk0, hk_mem⟩ := hm_in_U
      have ha_le_gm1 : aSeq m k ≤ g (m + 1) x_star := by
        have hfV := (isRightGapCorrection_iff.mp hcorr_m).2.2.2.2.2.2.2.2.2.1
        rw [← (hseq_m k hk0).2.2.2.2.1, hg_succ m, comp_apply,
          hfV k hk0 _ hk_mem, hfV k hk0 _ (hcorr_m.bdd_blocks.1 k).2.1]
        exact sub_le_sub_right (csInf_le (hcorr_m.bdd_blocks.1 k).1.bddBelow hk_mem) _
      have ha_le_d : aSeq m k ≤ d := by
        rw [← hd_eq, hh_def x_star]
        refine le_ciInf fun j ↦ ?_
        rcases le_or_gt (m + 1) j with hmj | hjm
        · exact (hbar_stay hmj hm_act (Or.inr ⟨k, hk0, rfl⟩)).2 x_star hx_star ha_le_gm1
        · exact ha_le_gm1.trans (hg_anti x_star hx_star hjm.le)
      have ha_lt_d : aSeq m k < d := lt_of_le_of_ne ha_le_d fun heq ↦
        hno_int _ (hiSeq_inf hm_act hk0) (heq ▸ (hseq_m k hk0).1)
      have hdiff_lt : g (m + 1) x_star - aSeq m k < d - c := by
        have hfV := (isRightGapCorrection_iff.mp hcorr_m).2.2.2.2.2.2.2.2.2.1
        have h1 : g (m + 1) x_star - aSeq m k = g m x_star - sInf (V m k) := by
          rw [← (hseq_m k hk0).2.2.2.2.1, hg_succ m, comp_apply,
            hfV k hk0 _ hk_mem, hfV k hk0 _ (hcorr_m.bdd_blocks.1 k).2.1]
          ring
        have hinf_oo := ((hUm ▸ subset_iUnion _ k) (hcorr_m.bdd_blocks.1 k).2.1).2
        have hsup_oo := ((hUm ▸ subset_iUnion _ k) hk_mem).2
        have hpow_le : (1 / 2 : ℝ) ^ (m + 2) ≤ (1 / 2 : ℝ) ^ N :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have hη_pow : η < (1 / 2 : ℝ) ^ (m + 2) := hη_lt.trans_le (min_le_right _ _)
        linarith [h1, hinf_oo.1, hsup_oo.2, hη_pow, hpow_le, hN]
      have hd_le_gm1 : d ≤ g (m + 1) x_star := by
        rw [← hd_eq, hh_def x_star]
        exact ciInf_le (hh_bdd x_star hx_star) (m + 1)
      have hc_lt_a : c < aSeq m k := by linarith
      exact hcd_compl ⟨hc_lt_a, ha_lt_d⟩
        ((mem_intervalsOf_iff.mp (hiSeq_inf hm_act hk0)).subset (hseq_m k hk0).1)
    · push Not at hdrop
      obtain ⟨N, hN⟩ := hdrop
      have hstab : ∀ m ≥ N, g m x_star = g N x_star := fun m hm ↦ by
        obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
        induction t with
        | zero => rfl
        | succ t ih =>
          exact (le_antisymm (hg_anti x_star hx_star (Nat.le_succ _))
            (hN (N + t) (Nat.le_add_right N t))).trans (ih (Nat.le_add_right N t))
      have hd_eq_gN : d = g N x_star := by
        rw [← hd_eq, hh_def x_star]
        refine le_antisymm (ciInf_le (hh_bdd x_star hx_star) N) (le_ciInf fun m ↦ ?_)
        rcases le_or_gt N m with hNm | hmN
        · rw [hstab m hNm]
        · exact (hstab N le_rfl).symm ▸ hg_anti x_star hx_star hmN.le
      obtain ⟨e_N, he_N⟩ := hg_homeo N
      let φ_N : ↥(g N '' X₁) ≃ₜ ↥X_inf := e_N.symm.trans e_inf
      have hφ_N_app : ∀ z (hz : z ∈ X₁), (φ_N ⟨g N z, mem_image_of_mem _ hz⟩ : ℝ) = h z :=
        fun z hz ↦ by
          have hpt : e_N.symm ⟨g N z, mem_image_of_mem _ hz⟩ = ⟨z, hz⟩ :=
            e_N.symm_apply_eq.mpr (Subtype.ext (he_N ⟨z, hz⟩).symm)
          simp [φ_N, hpt, he_inf_app]
      have hd_gN : d ∈ g N '' X₁ := hd_eq_gN ▸ mem_image_of_mem _ hx_star
      have hφ_cont := (continuous_subtype_val.comp φ_N.continuous).continuousAt
        (x := (⟨d, hd_gN⟩ : ↥(g N '' X₁)))
      have hφ_d : (φ_N ⟨d, hd_gN⟩ : ℝ) = d := by
        have : (⟨d, hd_gN⟩ : ↥(g N '' X₁)) = ⟨g N x_star, mem_image_of_mem _ hx_star⟩ :=
          Subtype.ext hd_eq_gN
        rw [this, hφ_N_app x_star hx_star, hd_eq]
      obtain ⟨U, hUo, hU_sub⟩ :=
        Metric.mem_nhds_iff.mp (hφ_cont.preimage_mem_nhds
          (isOpen_Ioo.mem_nhds
            (show (φ_N ⟨d, hd_gN⟩ : ℝ) ∈ Ioo c (d + 1) from by
              rw [hφ_d]; exact ⟨hcd, by linarith⟩)))
      have hsInf_eq : sInf (g N '' X₁) = sInf X₁ := hsInf_g N
      have hgNc : IsCompact (g N '' X₁) :=
        hX₁c.image_of_continuousOn (continuousOn_of_homeomorph e_N he_N)
      have hsInf_lt_d : sInf (g N '' X₁) < d := by
        have hle := csInf_le hgNc.bddBelow hd_gN
        refine lt_of_le_of_ne hle fun heq ↦ ?_
        exact hno_int I_min hI_min_inf (heq ▸ hsInf_eq ▸ hsInf_min)
      let δ := min U (d - sInf (g N '' X₁))
      have hδ0 : 0 < δ := lt_min hUo (sub_pos.mpr hsInf_lt_d)
      have hcompl_left : Ioo (d - δ) d ⊆ (g N '' X₁)ᶜ := by
        intro y hy ⟨z, hzX₁, hzy⟩
        have hdist : dist (⟨y, ⟨z, hzX₁, hzy⟩⟩ : ↥(g N '' X₁)) ⟨d, hd_gN⟩ < U := by
          change |y - d| < U
          rw [abs_lt]
          exact ⟨by linarith [hy.1, min_le_left U (d - sInf (g N '' X₁))],
            by linarith [hy.2, hUo]⟩
        have hhz_oo : (φ_N ⟨y, ⟨z, hzX₁, hzy⟩⟩ : ℝ) ∈ Ioo c (d + 1) :=
          hU_sub (Metric.mem_ball.mpr hdist)
        have hhz_eq : (φ_N ⟨y, ⟨z, hzX₁, hzy⟩⟩ : ℝ) = h z := by
          have : (⟨y, ⟨z, hzX₁, hzy⟩⟩ : ↥(g N '' X₁)) =
              ⟨g N z, mem_image_of_mem _ hzX₁⟩ := Subtype.ext hzy.symm
          rw [this, hφ_N_app z hzX₁]
        rw [hhz_eq] at hhz_oo
        have hhz_le : h z ≤ g N z := by linarith [(hh_approx z hzX₁ N).1]
        exact hcd_compl ⟨hhz_oo.1, hhz_le.trans_lt (hzy ▸ hy.2)⟩ (mem_image_of_mem h hzX₁)
      have hgNne : (g N '' X₁).Nonempty := ⟨d, hd_gN⟩
      let y₀ := d - δ / 2
      have hy₀_compl : y₀ ∈ (g N '' X₁)ᶜ :=
        hcompl_left ⟨by dsimp only [y₀]; linarith, by dsimp only [y₀]; linarith⟩
      let G_N := connectedComponentIn (g N '' X₁)ᶜ y₀
      have hGN_gap : G_N ∈ gapsOf (g N '' X₁) :=
        mem_gapsOf_iff.mpr (isGapOf_iff.mpr ⟨y₀, hy₀_compl, rfl⟩)
      have hGN_ex : ∃ p_N < d, Ioo p_N d ∈ gapsOf (g N '' X₁) := by
        rcases IsGapOf.eq_Iio_or_Ioi_or_Ioo hgNc hgNne hGN_gap with
          hbot | htop | ⟨p_N, q_N, hpq_N, _, _, _, hGN_eq⟩
        · have hy₀_mem : y₀ ∈ G_N := mem_connectedComponentIn hy₀_compl
          rw [hbot] at hy₀_mem
          have hy₀_lt : y₀ < sInf (g N '' X₁) := hy₀_mem
          dsimp only [y₀, δ] at hy₀_lt
          linarith [min_le_right U (d - sInf (g N '' X₁))]
        · have hy₀_mem : y₀ ∈ G_N := mem_connectedComponentIn hy₀_compl
          rw [htop] at hy₀_mem
          exact absurd ((show sSup (g N '' X₁) < y₀ from hy₀_mem).trans
            (by dsimp only [y₀]; linarith)) (le_csSup hgNc.bddAbove hd_gN).not_gt
        · have hIoo_sub_GN : Ioo (d - δ) d ⊆ G_N := isPreconnected_Ioo.subset_connectedComponentIn
            ⟨by dsimp only [y₀]; linarith, by dsimp only [y₀]; linarith⟩ hcompl_left
          have hq_ge : d ≤ q_N := by_contra fun hlt ↦ by
            have hqlt : q_N < d := not_le.mp hlt
            have hm_lt : max (d - δ) q_N < d := max_lt (by linarith) hqlt
            have hm_mem : (max (d - δ) q_N + d) / 2 ∈ Ioo (d - δ) d :=
              ⟨by linarith [le_max_left (d - δ) q_N], by linarith⟩
            have hm_in : (max (d - δ) q_N + d) / 2 ∈ Ioo p_N q_N :=
              hGN_eq ▸ hIoo_sub_GN hm_mem
            linarith [hm_in.2, le_max_right (d - δ) q_N]
          have hq_le : q_N ≤ d := by_contra fun hgt ↦ by
            have hy₀_mem : y₀ ∈ Ioo p_N q_N :=
              hGN_eq ▸ (show y₀ ∈ G_N from mem_connectedComponentIn hy₀_compl)
            exact (mem_gapsOf_iff.mp hGN_gap).subset_compl
              (hGN_eq ▸ ⟨hy₀_mem.1.trans (by dsimp only [y₀]; linarith), not_le.mp hgt⟩) hd_gN
          have hq_eq : q_N = d := le_antisymm hq_le hq_ge
          exact ⟨p_N, hq_eq ▸ hpq_N, hq_eq ▸ hGN_eq ▸ hGN_gap⟩
      obtain ⟨p_N, hpN_lt, hgap_N⟩ := hGN_ex
      have htriv_N : connectedComponentIn (g N '' X₁) d = {d} := by
        have himg := image_connectedComponentIn_of_homeomorph e_N he_N hx_star
        rw [hx_star_triv, image_singleton] at himg
        change {g N x_star} = connectedComponentIn (g N '' X₁) (g N x_star) at himg
        rw [← hd_eq_gN] at himg
        exact himg.symm
      have hpull : ∀ k : ℕ, k ≤ N →
          ∃ p_k < g k x_star, Ioo p_k (g k x_star) ∈ gapsOf (g k '' X₁) ∧
            connectedComponentIn (g k '' X₁) (g k x_star) = {g k x_star} := by
        intro k hkN
        obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hkN
        induction t generalizing k with
        | zero =>
          obtain rfl : k = N := by omega
          exact ⟨p_N, hd_eq_gN ▸ hpN_lt, hd_eq_gN ▸ hgap_N, hd_eq_gN ▸ htriv_N⟩
        | succ t ih =>
          have hk1_le : k + 1 ≤ N := by omega
          obtain ⟨p_k1, hp_k1_lt, hgap_k1, htriv_k1⟩ := ih (k + 1) hk1_le (by omega)
          by_cases hk_act : act k = true
          · obtain ⟨_, hcorr_k, _⟩ := hact_true k hk_act
            have hne_qk : g (k + 1) x_star ≠ q k := fun heq ↦ by
              have hfix : ∀ j ≥ k + 1, g j x_star = q k := fun j hj ↦
                le_antisymm ((hg_anti x_star hx_star hj).trans heq.le)
                  ((hbar_stay hj hk_act (Or.inl rfl)).2 x_star hx_star heq.ge)
              have hd_q : d = q k := by
                rw [← hd_eq, hh_def x_star]
                refine le_antisymm (hfix (k + 1) le_rfl ▸
                  ciInf_le (hh_bdd x_star hx_star) (k + 1)) (le_ciInf fun j ↦ ?_)
                rcases le_or_gt (k + 1) j with hkj | hjk
                · exact (hfix j hkj).ge
                · exact (hfix (k + 1) le_rfl).symm ▸ hg_anti x_star hx_star hjk.le
              exact hd_ne_q k hk_act hd_q
            have hgap_k1' : Ioo p_k1 (g (k + 1) x_star) ∈ gapsOf (f k '' (g k '' X₁)) := by
              rwa [← image_comp, ← hg_succ k]
            have htriv_k1' : connectedComponentIn (f k '' (g k '' X₁)) (g (k + 1) x_star) =
                {g (k + 1) x_star} := by
              rwa [← image_comp, ← hg_succ k]
            obtain ⟨p_k, q_k, _, hq_k_mem, hpq_k, _, hfq_k, hgap_k, _⟩ :=
              hcorr_k.gap_pullback hp_k1_lt hgap_k1' htriv_k1' hne_qk
            have hq_k_eq : q_k = g k x_star := by
              refine hcorr_k.injOn hq_k_mem (mem_image_of_mem _ hx_star) ?_
              rw [hfq_k, hg_succ k, comp_apply]
            have htriv_k : connectedComponentIn (g k '' X₁) (g k x_star) = {g k x_star} := by
              obtain ⟨e_k, he_k⟩ := hg_homeo k
              have himg := image_connectedComponentIn_of_homeomorph e_k he_k hx_star
              rw [hx_star_triv, image_singleton] at himg
              exact himg.symm
            exact ⟨p_k, hq_k_eq ▸ hpq_k, hq_k_eq ▸ hgap_k, htriv_k⟩
          · have hf_id : f k = id := hact_false k (Bool.eq_false_iff.mpr hk_act)
            have hg_eq : g (k + 1) = g k := by rw [hg_succ k, hf_id, id_comp]
            rw [hg_eq] at hp_k1_lt hgap_k1 htriv_k1
            exact ⟨p_k1, hp_k1_lt, hgap_k1, htriv_k1⟩
      obtain ⟨p_0, hp0_lt, hgap_0, _⟩ := hpull 0 (Nat.zero_le N)
      have hg0' : g 0 = id := hg0
      rw [hg0', id_eq] at hp0_lt
      rw [hg0', image_id] at hgap_0
      have hG_ex : ∃ n : ℕ, G_enum n = ⟨Ioo p_0 x_star, hgap_0⟩ :=
        hG_surj ⟨Ioo p_0 x_star, hgap_0⟩
      let n := Nat.find hG_ex
      have hn_eq : G_enum n = ⟨Ioo p_0 x_star, hgap_0⟩ := Nat.find_spec hG_ex
      have hn_fresh : ∀ j < n, G_enum j ≠ G_enum n := fun j hj heq ↦
        Nat.find_min hG_ex hj (heq.trans hn_eq)
      have hn_act : act n = true := (hact_iff n).mpr
        ⟨hn_fresh, p_0, x_star, hp0_lt, congrArg Subtype.val hn_eq, hx_star_triv⟩
      obtain ⟨p₁, q₁, hpq₁, hG₁_eq, _, hqn_g, _⟩ := hact_q n hn_act
      have hq₁_eq : q₁ = x_star := by
        have hIoo_eq : Ioo p₁ q₁ = Ioo p_0 x_star :=
          hG₁_eq.symm.trans (congrArg Subtype.val hn_eq)
        have hs1 := congrArg sSup hIoo_eq
        rwa [csSup_Ioo hpq₁, csSup_Ioo hp0_lt] at hs1
      have hqn_eq : g (n + 1) x_star = q n := by rw [hqn_g, hq₁_eq]
      have hfix : ∀ j ≥ n + 1, g j x_star = q n := fun j hj ↦
        le_antisymm ((hg_anti x_star hx_star hj).trans hqn_eq.le)
          ((hbar_stay hj hn_act (Or.inl rfl)).2 x_star hx_star hqn_eq.ge)
      have hd_q : d = q n := by
        rw [← hd_eq, hh_def x_star]
        refine le_antisymm (hfix (n + 1) le_rfl ▸ ciInf_le (hh_bdd x_star hx_star) (n + 1))
          (le_ciInf fun j ↦ ?_)
        rcases le_or_gt (n + 1) j with hnj | hjn
        · exact (hfix j hnj).ge
        · exact (hfix (n + 1) le_rfl).symm ▸ hg_anti x_star hx_star hjn.le
      exact hd_ne_q n hn_act hd_q

/-- Every nonempty compact metric space satisfying condition $(\star)$ whose nonempty clopen
subsets each contain a nontrivial connected component with a unique free endpoint is homeomorphic
to an $L$-Cantorval. -/
theorem exists_homeomorph_isLCantorval_of_hasArcOpenComponents {X : Type*} [MetricSpace X]
    [CompactSpace X] [Nonempty X] (hX : HasArcOpenComponents X)
    (hclopen : ∀ W : Set X, W.Nonempty → IsClopen W →
      ∃ x : X, connectedComponent x ⊆ W ∧ (connectedComponent x).Nontrivial ∧
        ∃! e : X, IsFreeEndpoint (connectedComponent x) e) :
    ∃ Y : Set ℝ, IsLCantorval Y ∧ Nonempty (X ≃ₜ ↥Y) := by
  obtain ⟨X₁, I_min, e₀, hX₁ne, hX₁c, hX₁left, hX₁clopen, hI_min_int, hsInf_min⟩ :=
    exists_leftOriented_intervalMin_of_hasArcOpenComponents hX hclopen
  obtain ⟨G_enum, hG_surj⟩ := (countable_gapsOf hX₁c.isClosed).exists_surjective
    ⟨Iio (sInf X₁), Iio_sInf_mem_gapsOf hX₁c hX₁ne⟩
  obtain ⟨g, act, f, V, p, q, aSeq, iSeq, hg0, hg_succ, hg_homeo, hsInf_g, hg_fix,
    hg_step_bound, hact_iff, hact_false, hact_seq, hbar_step⟩ :=
    exists_gapCorrection_sequence G_enum hX₁ne hX₁c hX₁left hX₁clopen hI_min_int hsInf_min
  have hact_true : ∀ i : ℕ, act i = true →
      p i < q i ∧
      IsRightGapCorrection (g i '' X₁) (p i) (q i) ((1 / 2 : ℝ) ^ (i + 2)) (f i) (V i) ∧
      (∃ η : ℝ, 0 < η ∧ η < min (q i - p i) ((1 / 2 : ℝ) ^ (i + 2)) ∧
        (⋃ k : ℕ, V i k) = (g i '' X₁) ∩ Ioo (q i) (q i + η)) ∧
      q i ∈ g (i + 1) '' X₁ ∧
      connectedComponentIn (g (i + 1) '' X₁) (q i) = {q i} ∧
      (∀ k : ℕ, 0 < k → aSeq i k ∈ iSeq i k ∧ iSeq i k ∈ intervalsOf (g (i + 1) '' X₁) ∧
        sInf (iSeq i k) = aSeq i k ∧ aSeq i k < q i ∧
        f i (sInf (V i k)) = aSeq i k ∧ iSeq i k ⊆ Ioo (p i) (q i)) ∧
      (∀ {j k : ℕ}, 0 < j → j < k → aSeq i j < aSeq i k) ∧
      (∀ r < q i, ∃ k : ℕ, 0 < k ∧ r < aSeq i k) := fun i hi ↦ (hact_seq i hi).2
  obtain ⟨e_inf, he_inf_app, hX_inf_ne, hX_inf_c, hX_inf_left, hX_inf_clopen, hI_min_inf,
    hsInf_inf_eq, hh_inj, hg_anti, hh_bdd, hh_approx, hbar_stay⟩ :=
    exists_uniformLimit_homeomorph_of_correctionSeq hX₁ne hX₁c hX₁left hX₁clopen hI_min_int
      hsInf_min hg0 hg_succ hg_homeo hsInf_g hg_fix hg_step_bound hact_false hact_true hbar_step
  have hadj := gap_sSup_mem_interval_of_limit hX₁c hsInf_min G_enum hg0 hg_succ hg_homeo hsInf_g
    hact_iff hact_false (fun i hi ↦ (hact_seq i hi).1) hact_true hbar_step rfl hX_inf_ne hX_inf_c
    e_inf he_inf_app hI_min_inf hsInf_inf_eq hh_inj hg_anti hh_bdd hh_approx hbar_stay hG_surj
  exact ⟨(fun x ↦ ⨅ n : ℕ, g n x) '' X₁,
    isLCantorval_of_isLeftOriented_of_exists_interval_sSup hX_inf_ne hX_inf_c hX_inf_left
      hX_inf_clopen hadj, ⟨e₀.trans e_inf⟩⟩

/-- Every nonempty compact metric space satisfying condition $(\star)$ in which the union of all
nontrivial connected components is dense and every nontrivial connected component has a unique free
endpoint is homeomorphic to a special $L$-Cantorval. -/
theorem exists_homeomorph_isSpecialLCantorval_of_dense_nontrivial {X : Type*} [MetricSpace X]
    [CompactSpace X] [Nonempty X] (hX : HasArcOpenComponents X)
    (hdense : Dense {x : X | (connectedComponent x).Nontrivial})
    (huniq : ∀ x : X, (connectedComponent x).Nontrivial →
      ∃! e : X, IsFreeEndpoint (connectedComponent x) e) :
    ∃ Y : Set ℝ, IsSpecialLCantorval Y ∧ Nonempty (X ≃ₜ ↥Y) := by
  have hclopen : ∀ W : Set X, W.Nonempty → IsClopen W →
      ∃ x : X, connectedComponent x ⊆ W ∧ (connectedComponent x).Nontrivial ∧
        ∃! e : X, IsFreeEndpoint (connectedComponent x) e := by
    intro W hWne hW
    obtain ⟨x, hxW, hx_nt⟩ := hdense.inter_open_nonempty W hW.isOpen hWne
    exact ⟨x, hW.connectedComponent_subset hxW, hx_nt, huniq x hx_nt⟩
  obtain ⟨Y, hYL, ⟨e⟩⟩ := exists_homeomorph_isLCantorval_of_hasArcOpenComponents hX hclopen
  refine ⟨Y, ⟨hYL, fun I hI ↦ ?_⟩, ⟨e⟩⟩
  have hI' := mem_intervalsOf_iff.mp hI
  obtain ⟨⟨y, hyY, hI_eq⟩, hnt⟩ := isIntervalOf_iff.mp hI'
  let x := e.symm ⟨y, hyY⟩
  have he_pre : e '' connectedComponent x = (Subtype.val ⁻¹' I : Set ↥Y) := by
    rw [e.image_connectedComponent]
    change connectedComponent (e (e.symm ⟨y, hyY⟩)) = _
    rw [e.apply_symm_apply]
    ext z
    simp [hI_eq, connectedComponentIn_eq_image hyY]
  have hx_nt : (connectedComponent x).Nontrivial := by
    obtain ⟨u, hu, v, hv, huv⟩ := hnt
    have hu' : (⟨u, hI'.subset hu⟩ : ↥Y) ∈ e '' connectedComponent x := by
      rw [he_pre]; exact hu
    have hv' : (⟨v, hI'.subset hv⟩ : ↥Y) ∈ e '' connectedComponent x := by
      rw [he_pre]; exact hv
    obtain ⟨u', hu', hu_eq⟩ := hu'
    obtain ⟨v', hv', hv_eq⟩ := hv'
    exact ⟨u', hu', v', hv', fun h ↦ huv (congrArg (fun p : ↥Y ↦ (p : ℝ))
      ((hu_eq.symm.trans (congrArg e h)).trans hv_eq))⟩
  obtain ⟨a, ha_free, _⟩ := huniq x hx_nt
  have hea_free : IsFreeEndpoint (Subtype.val ⁻¹' I : Set ↥Y) (e a) := by
    rw [← he_pre]
    exact (homeomorph_isFreeEndpoint_iff e).mpr ha_free
  have hreal_free : IsRealFreeEndpoint Y I (e a : ℝ) := ⟨(e a).2, hea_free⟩
  rcases (IsIntervalOf.isRealFreeEndpoint_iff_sub_Ioo hYL.2.1 hI (e a : ℝ)).mp hreal_free with
    ⟨heq, _⟩ | ⟨heq, _⟩
  · exact heq ▸ hreal_free
  · exact absurd (heq ▸ hreal_free) (hYL.not_isRealFreeEndpoint_sSup hI)

end Theorem9AndCorollary13

end Papers.arxiv_2312_13047

end
