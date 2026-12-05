module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Mucciconi, Makiko Sasada, Tomohiro
   Sasamoto, Hayate Suda, "Relationships between two linearizations of the box-ball system:
   Kerov–Kirillov–Reshetikhin bijection and slot configuration", arXiv:2301.00132,
   https://arxiv.org/abs/2301.00132. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00132.InterlacingKKR
public import Papers.arxiv_2301_00132.SlotEquivalence
public import Papers.arxiv_2301_00132.SolitonCounts

/-!
# Worked Running Example (`paperExampleConfig`, Figures 3--10)

Verifies explicit seat matching points, seat decompositions, KKR rigged configurations,
Takahashi-Satsuma solitons, and slot decompositions on `paperExampleConfig`.
-/

@[expose] public section

namespace Papers.arxiv_2301_00132

/-! ### 5. Running Example Part A: Seat Matching Points and Seat Linearization -/

/-- Exact leftmost matching points $\tau_2(1) = 4$, $\tau_1(1) = 9$, $\tau_2(2) = 17$, and
$\tau_4(1) = 18$ of `paperExampleConfig`. -/
theorem matchingPoint_paperExampleConfig :
    matchingPoint 2 1 paperExampleConfig = 4 ∧ matchingPoint 1 1 paperExampleConfig = 9 ∧
      matchingPoint 2 2 paperExampleConfig = 17 ∧ matchingPoint 4 1 paperExampleConfig = 18 :=
  ⟨matchingPoint_eq_coe_of_bounds 4 (by omega) (by decide) (by decide),
   matchingPoint_eq_coe_of_bounds 9 (by omega) (by decide) (by decide),
   matchingPoint_eq_coe_of_bounds 17 (by omega) (by decide) (by decide),
   matchingPoint_eq_coe_of_bounds 18 (by omega) (by decide) (by decide)⟩

private lemma seatCount_up_paperExampleConfig_eq_of_ge {x : ℕ} (hx : 15 ≤ x) (l : ℕ) :
    seatCount l .up paperExampleConfig x = seatCount l .up paperExampleConfig 15 := by
  obtain ⟨d, rfl⟩ : ∃ d, x = 15 + d := ⟨x - 15, by omega⟩
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Nat.add_succ, seatCount_succ, ih (by omega)]
    have hf : paperExampleConfig (15 + d + 1) = false := by
      rw [paperExampleConfig_def, decide_eq_false_iff_not]
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    cases hs : isSeat l .up paperExampleConfig (15 + d + 1)
    · simp
    · exact absurd (hf.symm.trans (eta_eq_true_of_isSeat_up hs)) Bool.false_ne_true

private lemma seatMult_up_paperExampleConfig_eq_of_ge {x : ℕ} (hx : 15 ≤ x) (k : ℕ) :
    seatMult k .up paperExampleConfig x = seatMult k .up paperExampleConfig 15 := by
  rw [seatMult_def, seatMult_def, seatCount_up_paperExampleConfig_eq_of_ge hx,
    seatCount_up_paperExampleConfig_eq_of_ge hx]

private lemma not_matchingPoint_paperExampleConfig_eq_coe {k j x : ℕ} (hj : 1 ≤ j)
    (hbad : (k = 1 ∧ 2 ≤ j) ∨ (k = 2 ∧ 3 ≤ j) ∨ k = 3 ∨ (k = 4 ∧ 2 ≤ j) ∨ 5 ≤ k) :
    matchingPoint k j paperExampleConfig ≠ (x : ℕ∞) := by
  intro htau
  have hle : matchingPoint k j paperExampleConfig ≤ (x : ℕ∞) := le_of_eq htau
  rw [matchingPoint_le_coe_iff] at hle
  by_cases hk5 : 5 ≤ k
  · have hsc0 : seatCount k .up paperExampleConfig x = 0 := by
      have h0 : seatCount 5 .up paperExampleConfig 15 = 0 := by decide
      by_cases hx : x ≤ 15
      · have := seatCount_antitone (by omega : 1 ≤ 5) hk5 .up paperExampleConfig x
        have := seatCount_mono_pos 5 .up paperExampleConfig hx; omega
      · rw [seatCount_up_paperExampleConfig_eq_of_ge (by omega)]
        have := seatCount_antitone (by omega : 1 ≤ 5) hk5 .up paperExampleConfig 15; omega
    have hm0 : seatMult k .up paperExampleConfig x = 0 := by
      rw [seatMult_of_pos (by omega), hsc0, Nat.zero_sub]
    omega
  · by_cases hx : x ≤ 15
    · have htab : ∀ y ∈ Finset.range 16,
          ¬ (2 ≤ seatMult 1 .up paperExampleConfig y ∧ 2 ≤ seatMult 1 .down paperExampleConfig y) ∧
          seatMult 2 .up paperExampleConfig y ≤ 2 ∧
          ¬ (1 ≤ seatMult 3 .up paperExampleConfig y ∧ 1 ≤ seatMult 3 .down paperExampleConfig y) ∧
          seatMult 4 .up paperExampleConfig y ≤ 1 := by decide
      obtain ⟨h1, h2, h3, h4⟩ := htab x (Finset.mem_range.mpr (by omega))
      rcases hbad with ⟨rfl, hj2⟩ | ⟨rfl, _⟩ | rfl | ⟨rfl, _⟩ | _
      · exact h1 ⟨le_trans hj2 hle.1, le_trans hj2 hle.2⟩
      · omega
      · exact h3 ⟨le_trans hj hle.1, le_trans hj hle.2⟩
      · omega
      · omega
    · have hm := seatMult_up_paperExampleConfig_eq_of_ge (by omega : 15 ≤ x) k
      have h15 : seatMult 1 .up paperExampleConfig 15 = 1 ∧
          seatMult 2 .up paperExampleConfig 15 = 2 ∧ seatMult 3 .up paperExampleConfig 15 = 0 ∧
          seatMult 4 .up paperExampleConfig 15 = 1 := by decide
      rcases hbad with ⟨rfl, _⟩ | ⟨rfl, _⟩ | rfl | ⟨rfl, _⟩ | _ <;> omega

private lemma mem_seatDecomp_set_paperExampleConfig_iff (k i j : ℕ) :
    (1 ≤ j ∧ ∃ x : ℕ, matchingPoint k j paperExampleConfig = (x : ℕ∞) ∧
      effectivePos k paperExampleConfig x = i) ↔
      (k = 4 ∧ i = 0 ∧ j = 1) ∨ (k = 2 ∧ i = 0 ∧ j = 1) ∨
        (k = 2 ∧ i = 3 ∧ j = 2) ∨ (k = 1 ∧ i = 4 ∧ j = 1) := by
  obtain ⟨ht21, ht11, ht22, ht41⟩ := matchingPoint_paperExampleConfig
  have hξ21 : effectivePos 2 paperExampleConfig 4 = 0 := by decide
  have hξ11 : effectivePos 1 paperExampleConfig 9 = 4 := by decide
  have hξ22 : effectivePos 2 paperExampleConfig 17 = 3 := by decide
  have hξ41 : effectivePos 4 paperExampleConfig 18 = 0 := by decide
  refine ⟨?_, ?_⟩
  · rintro ⟨hj, x, hx, hξ⟩
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [matchingPoint_zero_left hj] at hx; exact absurd hx.symm (ENat.natCast_ne_top x)
    · have hgood : (k = 1 ∧ j = 1) ∨ (k = 2 ∧ j = 1) ∨ (k = 2 ∧ j = 2) ∨ (k = 4 ∧ j = 1) := by
        by_contra hng; exact not_matchingPoint_paperExampleConfig_eq_coe hj (by omega) hx
      rcases hgood with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain rfl : x = 9 := ENat.natCast_inj.mp (hx.symm.trans ht11 : (x : ℕ∞) = ((9 : ℕ) : ℕ∞))
        exact .inr (.inr (.inr ⟨rfl, hξ.symm.trans hξ11, rfl⟩))
      · obtain rfl : x = 4 := ENat.natCast_inj.mp (hx.symm.trans ht21 : (x : ℕ∞) = ((4 : ℕ) : ℕ∞))
        exact .inr (.inl ⟨rfl, hξ.symm.trans hξ21, rfl⟩)
      · obtain rfl : x = 17 :=
          ENat.natCast_inj.mp (hx.symm.trans ht22 : (x : ℕ∞) = ((17 : ℕ) : ℕ∞))
        exact .inr (.inr (.inl ⟨rfl, hξ.symm.trans hξ22, rfl⟩))
      · obtain rfl : x = 18 :=
          ENat.natCast_inj.mp (hx.symm.trans ht41 : (x : ℕ∞) = ((18 : ℕ) : ℕ∞))
        exact .inl ⟨rfl, hξ.symm.trans hξ41, rfl⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact ⟨le_rfl, 18, ht41, hξ41⟩
    · exact ⟨le_rfl, 4, ht21, hξ21⟩
    · exact ⟨by omega, 17, ht22, hξ22⟩
    · exact ⟨le_rfl, 9, ht11, hξ11⟩

/-- Complete closed-form evaluation of `seatDecomp` on `paperExampleConfig` for all
$(k, i) \in \mathbb{N}^2$: $\zeta_k(i) = 1$ for $(k, i) \in \{(4, 0), (2, 0), (2, 3), (1, 4)\}$
and $\zeta_k(i) = 0$ otherwise. -/
theorem seatDecomp_paperExampleConfig (k i : ℕ) :
    seatDecomp k paperExampleConfig i =
      if (k = 4 ∧ i = 0) ∨ (k = 2 ∧ i = 0) ∨ (k = 2 ∧ i = 3) ∨ (k = 1 ∧ i = 4) then 1 else 0 := by
  have hset_eq :
      {j : ℕ | 1 ≤ j ∧ ∃ x : ℕ, matchingPoint k j paperExampleConfig = (x : ℕ∞) ∧
        effectivePos k paperExampleConfig x = i} =
      {j : ℕ | (k = 4 ∧ i = 0 ∧ j = 1) ∨ (k = 2 ∧ i = 0 ∧ j = 1) ∨
        (k = 2 ∧ i = 3 ∧ j = 2) ∨ (k = 1 ∧ i = 4 ∧ j = 1)} :=
    Set.ext (mem_seatDecomp_set_paperExampleConfig_iff k i)
  rw [seatDecomp_def, hset_eq]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      [rw [show {j : ℕ | _} = ({1} : Set ℕ) by ext j; simp, Set.ncard_singleton];
       rw [show {j : ℕ | _} = ({1} : Set ℕ) by ext j; simp, Set.ncard_singleton];
       rw [show {j : ℕ | _} = ({2} : Set ℕ) by ext j; simp, Set.ncard_singleton];
       rw [show {j : ℕ | _} = ({1} : Set ℕ) by ext j; simp, Set.ncard_singleton]]
  · rw [show {j : ℕ | _} = (∅ : Set ℕ) by ext j; simp; omega, Set.ncard_empty]

/-- Nonzero values of `seatDecomp` on `paperExampleConfig` at $(4, 0), (2, 0), (2, 3), (1, 4)$. -/
theorem seatDecomp_paperExampleConfig_values :
    seatDecomp 4 paperExampleConfig 0 = 1 ∧ seatDecomp 2 paperExampleConfig 0 = 1 ∧
      seatDecomp 2 paperExampleConfig 3 = 1 ∧ seatDecomp 1 paperExampleConfig 4 = 1 := by
  simp [seatDecomp_paperExampleConfig]

/-- Complete closed-form evaluation of `seatDecomp` after one BBS time step
`bbsStep ⊤ paperExampleConfig` for all $(k, i) \in \mathbb{N}^2$. -/
theorem seatDecomp_bbsStep_top_paperExampleConfig (k i : ℕ) :
    seatDecomp k (bbsStep ⊤ paperExampleConfig) i =
      if (k = 4 ∧ i = 4) ∨ (k = 2 ∧ i = 2) ∨ (k = 2 ∧ i = 5) ∨ (k = 1 ∧ i = 5) then 1 else 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [seatDecomp_bbsStep_top hk
      (hasFiniteBalls_paperExampleConfig.nonempty_and_finite_effectivePos k i)]
    split_ifs with hki h1 h2
    · rw [seatDecomp_paperExampleConfig, ite_eq_left (by omega)]
    · rw [seatDecomp_paperExampleConfig, ite_eq_right (by omega)]
    · omega
    · rfl

/-- Shifted nonzero values of `seatDecomp` on `bbsStep ⊤ paperExampleConfig`. -/
theorem seatDecomp_bbsStep_top_paperExampleConfig_values :
    seatDecomp 4 (bbsStep ⊤ paperExampleConfig) 4 = 1 ∧
      seatDecomp 2 (bbsStep ⊤ paperExampleConfig) 2 = 1 ∧
      seatDecomp 2 (bbsStep ⊤ paperExampleConfig) 5 = 1 ∧
      seatDecomp 1 (bbsStep ⊤ paperExampleConfig) 5 = 1 := by
  simp [seatDecomp_bbsStep_top_paperExampleConfig]

/-! ### 6. Running Example Part B: KKR Rigged Configuration -/

/-- Stabilization of the KKR rigged configuration of `paperExampleConfig` at cutoff $X = 18$. -/
theorem kkr_paperExampleConfig_eq_kkrSeq :
    kkr paperExampleConfig hasFiniteBalls_paperExampleConfig = kkrSeq paperExampleConfig 18 :=
  kkr_eq_kkrSeq_of_forall_gt_eq_false hasFiniteBalls_paperExampleConfig fun y hy ↦ by
    rw [paperExampleConfig_def, decide_eq_false_iff_not]
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega

/-- Complete KKR rigged configuration $(\mu, \mathbf{J}) = ((4, 2, 2, 1), (-4, 1, -2, 3))$ of
`paperExampleConfig`: row lengths `[4, 2, 2, 1, 0]` and rigging arrays
`J_1 = [3]`, `J_2 = [-2, 1]`, `J_3 = []`, `J_4 = [-4]`. -/
theorem kkr_paperExampleConfig :
    let rc := kkr paperExampleConfig hasFiniteBalls_paperExampleConfig
    [rc.shape.rowLen 0, rc.shape.rowLen 1, rc.shape.rowLen 2,
      rc.shape.rowLen 3, rc.shape.rowLen 4] = [4, 2, 2, 1, 0] ∧
      rc.riggings 1 = [3] ∧ rc.riggings 2 = [-2, 1] ∧
      rc.riggings 3 = [] ∧ rc.riggings 4 = [-4] := by
  dsimp only; rw [kkr_paperExampleConfig_eq_kkrSeq]
  have hcol (k : ℕ) (hk : 1 ≤ k) : (kkrSeq paperExampleConfig 18).shape.colLen (k - 1) =
      seatCount k .up paperExampleConfig 18 := colLen_shape_kkrSeq paperExampleConfig 18 hk
  have hr (i r : ℕ) (hlo : r = 0 ∨ i < seatCount r .up paperExampleConfig 18)
      (hhi : seatCount (r + 1) .up paperExampleConfig 18 ≤ i) :
      (kkrSeq paperExampleConfig 18).shape.rowLen i = r :=
    rowLen_eq_of_colLen (hlo.imp id fun h ↦ by rwa [hcol r (by rcases r <;> [simp at h; omega])])
      (by rw [show r = (r + 1) - 1 from rfl, hcol (r + 1) (by omega)]; exact hhi)
  refine ⟨by rw [hr 0 4 (.inr (by decide)) (by decide), hr 1 2 (.inr (by decide)) (by decide),
    hr 2 2 (.inr (by decide)) (by decide), hr 3 1 (.inr (by decide)) (by decide),
    hr 4 0 (.inl rfl) (by decide)], ?_, ?_, ?_, ?_⟩
  · rw [riggings_kkrSeq_eq paperExampleConfig 18 le_rfl]; decide
  · rw [riggings_kkrSeq_eq paperExampleConfig 18 (by omega)]; decide
  · rw [riggings_kkrSeq_eq paperExampleConfig 18 (by omega)]; decide
  · rw [riggings_kkrSeq_eq paperExampleConfig 18 (by omega)]; decide

/-! ### 7. Running Example Part C: Takahashi-Satsuma Solitons and Slot Configuration -/

/-- The non-contiguous $4$-soliton $\{5, 6, 7, 10, 11, 12, 13, 18\}$ extracted in the fourth
iteration of the Takahashi-Satsuma algorithm on `paperExampleConfig`. -/
def paperExampleBrownSoliton : Soliton :=
  ⟨4, {5, 6, 7, 10, 11, 12, 13, 18}, by omega, by decide, by decide⟩

theorem paperExampleBrownSoliton_def : paperExampleBrownSoliton =
    ⟨4, {5, 6, 7, 10, 11, 12, 13, 18}, by omega, by decide, by decide⟩ := rfl

@[simp, grind =] theorem paperExampleBrownSoliton_size : paperExampleBrownSoliton.size = 4 := rfl
@[simp, grind =] theorem paperExampleBrownSoliton_sites :
    paperExampleBrownSoliton.sites = {5, 6, 7, 10, 11, 12, 13, 18} := rfl

private lemma paperExampleBrownSoliton_eq_lift : paperExampleBrownSoliton =
    (((Soliton.ofIcc 1 4 le_rfl (by omega)).lift 8 4).lift 4 2).lift 1 4 := by
  apply Soliton.ext
  rw [paperExampleBrownSoliton_sites, Soliton.lift_sites, Soliton.lift_sites, Soliton.lift_sites,
    Soliton.ofIcc_sites]; decide

@[simp, grind =] theorem paperExampleBrownSoliton_coords :
    paperExampleBrownSoliton.coords = [5, 6, 7, 10, 11, 12, 13, 18] := by
  rw [paperExampleBrownSoliton_eq_lift, Soliton.coords_lift, Soliton.coords_lift,
    Soliton.coords_lift, Soliton.coords_ofIcc]; decide

/-- Complete 4-step Takahashi-Satsuma soliton decomposition of `paperExampleConfig`:
`{1, 2, 3, 4}` ($2$-soliton), `{8, 9}` ($1$-soliton), `{14, 15, 16, 17}` ($2$-soliton), and
`{5, 6, 7, 10, 11, 12, 13, 18}` ($4$-soliton). -/
theorem tsSolitons_paperExampleConfig :
    tsSolitons paperExampleConfig hasFiniteBalls_paperExampleConfig =
      [Soliton.ofIcc 1 2 le_rfl (by omega), Soliton.ofIcc 8 1 (by omega) le_rfl,
       Soliton.ofIcc 14 2 (by omega) (by omega), paperExampleBrownSoliton] := by
  let h0 := hasFiniteBalls_paperExampleConfig
  have htot0 : paperExampleConfig.totalBalls h0 = 9 := by
    rw [BBSConfig.totalBalls_eq_sum_Icc h0 (X := 15) fun x hx ↦ by
      rw [paperExampleConfig_def, decide_eq_false_iff_not]
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega]; decide
  have hrun0 : IsConnectedSolitonRun paperExampleConfig 1 2 :=
    isConnectedSolitonRun_iff.mpr ⟨le_rfl, by omega, by decide, .inl rfl, by decide, by decide⟩
  obtain ⟨ha0, hk0⟩ := firstSoliton_eq_of_run h0 htot0 hrun0 fun b hb ↦ by simp at hb
  have hpos0 : 0 < paperExampleConfig.totalBalls h0 := by omega
  let η1 := spliceOut paperExampleConfig 1 4; let h1 : η1.HasFiniteBalls := h0.spliceOut 1 4
  have htot1 : η1.totalBalls h1 = 7 := by
    have hr := totalBalls_spliceOut_firstSoliton h0 hpos0; rw [ha0, hk0] at hr
    change η1.totalBalls h1 + 2 = paperExampleConfig.totalBalls h0 at hr; omega
  have hrun1 : IsConnectedSolitonRun η1 4 1 :=
    isConnectedSolitonRun_iff.mpr ⟨by omega, le_rfl, by decide, .inr (by decide),
      by decide, by decide⟩
  obtain ⟨ha1, hk1⟩ := firstSoliton_eq_of_run h1 htot1 hrun1
    (not_isConnectedSolitonRun_of_decide (by decide))
  have hpos1 : 0 < η1.totalBalls h1 := by omega
  let η2 := spliceOut η1 4 2; let h2 : η2.HasFiniteBalls := h1.spliceOut 4 2
  have htot2 : η2.totalBalls h2 = 6 := by
    have hr := totalBalls_spliceOut_firstSoliton h1 hpos1; rw [ha1, hk1] at hr
    change η2.totalBalls h2 + 1 = η1.totalBalls h1 at hr; omega
  have hrun2 : IsConnectedSolitonRun η2 8 2 :=
    isConnectedSolitonRun_iff.mpr ⟨by omega, by omega, by decide, .inr (by decide),
      by decide, by decide⟩
  obtain ⟨ha2, hk2⟩ := firstSoliton_eq_of_run h2 htot2 hrun2
    (not_isConnectedSolitonRun_of_decide (by decide))
  have hpos2 : 0 < η2.totalBalls h2 := by omega
  let η3 := spliceOut η2 8 4; let h3 : η3.HasFiniteBalls := h2.spliceOut 8 4
  have htot3 : η3.totalBalls h3 = 4 := by
    have hr := totalBalls_spliceOut_firstSoliton h2 hpos2; rw [ha2, hk2] at hr
    change η3.totalBalls h3 + 2 = η2.totalBalls h2 at hr; omega
  have hrun3 : IsConnectedSolitonRun η3 1 4 :=
    isConnectedSolitonRun_iff.mpr ⟨le_rfl, by omega, by decide, .inl rfl, by decide, by decide⟩
  obtain ⟨ha3, hk3⟩ := firstSoliton_eq_of_run h3 htot3 hrun3 fun b hb ↦ by simp at hb
  have hpos3 : 0 < η3.totalBalls h3 := by omega
  have htot4 : (spliceOut η3 1 8).totalBalls (h3.spliceOut 1 8) = 0 := by
    have hr := totalBalls_spliceOut_firstSoliton h3 hpos3; rw [ha3, hk3] at hr
    change (spliceOut η3 1 8).totalBalls (h3.spliceOut 1 8) + 4 = η3.totalBalls h3 at hr; omega
  have hts3 : tsSolitons η3 h3 = [Soliton.ofIcc 1 4 le_rfl (by omega)] := by
    rw [tsSolitons_step_eq h3 le_rfl (by omega) hpos3 ha3 hk3 rfl,
      tsSolitons_of_totalBalls_eq_zero _ htot4, List.map_nil]
  have hts2 : tsSolitons η2 h2 = [Soliton.ofIcc 8 2 (by omega) (by omega),
      (Soliton.ofIcc 1 4 le_rfl (by omega)).lift 8 4] := by
    rw [tsSolitons_step_eq h2 (by omega) (by omega) hpos2 ha2 hk2 rfl, hts3, List.map_singleton]
  have hts1 : tsSolitons η1 h1 = [Soliton.ofIcc 4 1 (by omega) le_rfl,
      (Soliton.ofIcc 8 2 (by omega) (by omega)).lift 4 2,
      ((Soliton.ofIcc 1 4 le_rfl (by omega)).lift 8 4).lift 4 2] := by
    rw [tsSolitons_step_eq h1 (by omega) le_rfl hpos1 ha1 hk1 rfl, hts2, List.map_cons,
      List.map_singleton]
  rw [tsSolitons_step_eq h0 le_rfl (by omega) hpos0 ha0 hk0 rfl, hts1, List.map_cons,
    List.map_cons, List.map_singleton]
  refine congrArg₂ List.cons rfl (congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_
    (congrArg₂ List.cons paperExampleBrownSoliton_eq_lift.symm rfl)))
  · apply Soliton.ext; simp only [Soliton.lift_sites, Soliton.ofIcc_sites]; decide
  · apply Soliton.ext; simp only [Soliton.lift_sites, Soliton.ofIcc_sites]; decide

private def paperExampleSeatLevel : ℕ → ℕ
  | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 2 | 5 => 1 | 6 => 2 | 7 => 3 | 8 => 1 | 9 => 1
  | 10 => 4 | 11 => 1 | 12 => 2 | 13 => 3 | 14 => 1 | 15 => 2 | 16 => 1 | 17 => 2 | 18 => 4
  | _ => 0

private def paperExampleSlotValExplicit (x : ℕ) : ℕ∞ :=
  if 1 ≤ x ∧ x ≤ 18 then ((paperExampleSeatLevel x - 1 : ℕ) : ℕ∞) else ⊤

private lemma slotVal_paperExampleConfig_eq_explicit (x : ℕ) :
    slotVal paperExampleConfig hasFiniteBalls_paperExampleConfig x =
      paperExampleSlotValExplicit x := by
  let h := hasFiniteBalls_paperExampleConfig
  rcases eq_or_ne x 0 with rfl | hx0
  · exact slotVal_zero paperExampleConfig h
  · by_cases hx18 : x ≤ 18
    · have hx1 : 1 ≤ x := Nat.pos_of_ne_zero hx0
      have hall : ∀ y ∈ Finset.Icc 1 18, 1 ≤ paperExampleSeatLevel y ∧
          (isSeat (paperExampleSeatLevel y) .up paperExampleConfig y ||
            isSeat (paperExampleSeatLevel y) .down paperExampleConfig y) = true := by decide
      obtain ⟨hk1, hs⟩ := hall x (Finset.mem_Icc.mpr ⟨hx1, hx18⟩)
      rw [paperExampleSlotValExplicit, ite_eq_left ⟨hx1, hx18⟩]
      exact (isSeat_or_iff_slotVal_eq h hk1 hx1).mp (Bool.or_eq_true_iff.mp hs)
    · have hrec : isRecord paperExampleConfig x = true := by
        rw [isRecord_eq_true_iff_forall_notMem_tsSolitons h (by omega),
          tsSolitons_paperExampleConfig]
        intro γ hγ hxγ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ
        rcases hγ with rfl | rfl | rfl | rfl <;>
          [ (rw [Soliton.ofIcc_sites, Finset.mem_Icc] at hxγ; omega);
            (rw [Soliton.ofIcc_sites, Finset.mem_Icc] at hxγ; omega);
            (rw [Soliton.ofIcc_sites, Finset.mem_Icc] at hxγ; omega);
            (rw [paperExampleBrownSoliton_sites] at hxγ;
              simp only [Finset.mem_insert, Finset.mem_singleton] at hxγ; omega) ]
      rw [paperExampleSlotValExplicit, ite_eq_right (by omega)]
      exact (isRecord_iff_slotVal_eq_top h (by omega)).mp hrec

/-- Exact slot-value table $\nu(1), \dots, \nu(19) =
[0, 1, 0, 1, 0, 1, 2, 0, 0, 3, 0, 1, 2, 0, 1, 0, 1, 3, \top]$ of `paperExampleConfig`. -/
theorem slotVal_paperExampleConfig_table :
    (List.range' 1 19).map (slotVal paperExampleConfig hasFiniteBalls_paperExampleConfig) =
      [0, 1, 0, 1, 0, 1, 2, 0, 0, 3, 0, 1, 2, 0, 1, 0, 1, 3, ⊤] := by
  rw [funext slotVal_paperExampleConfig_eq_explicit]; decide

private lemma slotPos_paperExampleConfig_of_decide {k i x : ℕ} (hx1 : 1 ≤ x)
    (hprev : (∑ y ∈ Finset.Icc 1 (x - 1),
        if (k : ℕ∞) ≤ paperExampleSlotValExplicit y then 1 else 0) < i)
    (hcur : (∑ y ∈ Finset.Icc 1 x,
        if (k : ℕ∞) ≤ paperExampleSlotValExplicit y then 1 else 0) = i) :
    slotPos k i paperExampleConfig hasFiniteBalls_paperExampleConfig = x := by
  have hsc : ∀ z, slotCount k paperExampleConfig hasFiniteBalls_paperExampleConfig z =
      ∑ y ∈ Finset.Icc 1 z, if (k : ℕ∞) ≤ paperExampleSlotValExplicit y then 1 else 0 :=
    fun z ↦ by
      rw [slotCount_def]
      exact Finset.sum_congr rfl fun y _ ↦ by rw [slotVal_paperExampleConfig_eq_explicit]
  exact slotPos_eq_of_slotCount hasFiniteBalls_paperExampleConfig hx1
    (by rwa [hsc]) (by rwa [hsc])

/-- Complete closed-form evaluation of `slotDecomp` on `paperExampleConfig` for all
$(k, i) \in \mathbb{N}^2$: $\tilde{\zeta}_k(i) = 1$ for
$(k, i) \in \{(1, 4), (2, 0), (2, 3), (4, 0)\}$ and $\tilde{\zeta}_k(i) = 0$ otherwise. -/
theorem slotDecomp_paperExampleConfig (k i : ℕ) :
    slotDecomp k paperExampleConfig hasFiniteBalls_paperExampleConfig i =
      if (k = 1 ∧ i = 4) ∨ (k = 2 ∧ i = 0) ∨ (k = 2 ∧ i = 3) ∨ (k = 4 ∧ i = 0) then 1 else 0 := by
  let h := hasFiniteBalls_paperExampleConfig
  have hsp (k i x : ℕ) (hx1 : 1 ≤ x)
      (hp : (∑ y ∈ Finset.Icc 1 (x - 1),
        if (k : ℕ∞) ≤ paperExampleSlotValExplicit y then 1 else 0) < i)
      (hc : (∑ y ∈ Finset.Icc 1 x,
        if (k : ℕ∞) ≤ paperExampleSlotValExplicit y then 1 else 0) = i) :
      slotPos k i paperExampleConfig h = x := slotPos_paperExampleConfig_of_decide hx1 hp hc
  have hf1 := soliton_slot_filter_eq h (γ := Soliton.ofIcc 1 2 le_rfl (by omega))
    (a := 1) (b := 4) (i₀ := 0) (lo := 0) (hi := 7) (by decide) (by decide)
    (slotPos_zero 2 _ h) (hsp 2 1 7 (by omega) (by decide) (by decide)) (by decide) k i
  have hf2 := soliton_slot_filter_eq h (γ := Soliton.ofIcc 8 1 (by omega) le_rfl)
    (a := 8) (b := 9) (i₀ := 4) (lo := 7) (hi := 10) (by decide) (by decide)
    (hsp 1 4 7 (by omega) (by decide) (by decide))
    (hsp 1 5 10 (by omega) (by decide) (by decide)) (by decide) k i
  have hf3 := soliton_slot_filter_eq h (γ := Soliton.ofIcc 14 2 (by omega) (by omega))
    (a := 14) (b := 17) (i₀ := 3) (lo := 13) (hi := 18) (by decide) (by decide)
    (hsp 2 3 13 (by omega) (by decide) (by decide))
    (hsp 2 4 18 (by omega) (by decide) (by decide)) (by decide) k i
  have hf4 := soliton_slot_filter_eq h (γ := paperExampleBrownSoliton)
    (a := 5) (b := 18) (i₀ := 0) (lo := 0) (hi := 19) (by decide) (by decide)
    (slotPos_zero 4 _ h) (hsp 4 1 19 (by omega) (by decide) (by decide)) (by decide) k i
  rw [slotDecomp_def, tsSolitons_paperExampleConfig, List.filter_cons, List.filter_cons,
    List.filter_cons, List.filter_cons, List.filter_nil, hf1, hf2, hf3, hf4]
  simp only [Soliton.ofIcc_size, paperExampleBrownSoliton_size]
  rcases eq_or_ne k 1 with rfl | hk1
  · by_cases hi4 : i = 4 <;> simp [hi4]
  · rcases eq_or_ne k 2 with rfl | hk2
    · by_cases hi0 : i = 0 <;> [simp [hi0]; (by_cases hi3 : i = 3 <;> simp [hi0, hi3])]
    · rcases eq_or_ne k 4 with rfl | hk4
      · by_cases hi0 : i = 0 <;> simp [hi0]
      · simp [hk1, hk2, hk4, hk1.symm, hk2.symm, hk4.symm]

/-- Nonzero values of `slotDecomp` on `paperExampleConfig` at $(1, 4), (2, 0), (2, 3), (4, 0)$. -/
theorem slotDecomp_paperExampleConfig_values :
    let h := hasFiniteBalls_paperExampleConfig
    slotDecomp 1 paperExampleConfig h 4 = 1 ∧ slotDecomp 2 paperExampleConfig h 0 = 1 ∧
      slotDecomp 2 paperExampleConfig h 3 = 1 ∧ slotDecomp 4 paperExampleConfig h 0 = 1 := by
  simp [slotDecomp_paperExampleConfig]

/-- Direct verification of $\tilde{\zeta}_k(i) = \zeta_k(i)$ across all $(k, i) \in \mathbb{N}^2$
on `paperExampleConfig`. -/
theorem slotDecomp_eq_seatDecomp_paperExampleConfig (k i : ℕ) :
    slotDecomp k paperExampleConfig hasFiniteBalls_paperExampleConfig i =
      seatDecomp k paperExampleConfig i := by
  rw [slotDecomp_paperExampleConfig, seatDecomp_paperExampleConfig]; split_ifs <;> tauto


end Papers.arxiv_2301_00132
