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

public import Papers.arxiv_2301_00132.InverseKKR
public import Papers.arxiv_2301_00132.InterlacingKKR
public import Papers.arxiv_2301_00132.SolitonCounts
public import Papers.arxiv_2301_00132.StripLinearization

/-!
# KKR-Slot Correspondence, Finite-Capacity Slot Linearization, and KOSTY Linearization

Establishes crystal energy sums, Theorem 2.2,
Theorem 2.3, and a proof of KOSTY Theorem 4.1
under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2301_00132

/-! ### 1. Crystal Local Energy Sum -/

/-- The $k$-column prefix energy $E_k(x)$ of the sequential KKR Young diagram `(kkrSeq η x).shape`
equals the spatial sum of crystal local energies $\sum_{y=1}^x \tilde{H}(\eta(y), (k, W_k(y - 1)))$.
-/
theorem colPrefixSum_kkrSeq_eq_sum_crystalLocalEnergy (η : BBSConfig) (k x : ℕ) :
    (kkrSeq η x).shape.colPrefixSum k =
      ∑ y ∈ Finset.Icc 1 x, crystalLocalEnergy (η y).toNat k (carrierLoad (k : ℕ∞) η (y - 1)) := by
  rw [colPrefixSum_shape_kkrSeq]
  calc ∑ l ∈ Finset.Icc 1 k, seatCount l .up η x
      = ∑ l ∈ Finset.Icc 1 k, ∑ y ∈ Finset.Icc 1 x, (isSeat l .up η y).toNat :=
        Finset.sum_congr rfl fun l _ ↦ seatCount_def l .up η x
    _ = ∑ y ∈ Finset.Icc 1 x, ∑ l ∈ Finset.Icc 1 k, (isSeat l .up η y).toNat := Finset.sum_comm
    _ = ∑ y ∈ Finset.Icc 1 x,
          crystalLocalEnergy (η y).toNat k (carrierLoad (k : ℕ∞) η (y - 1)) :=
        Finset.sum_congr rfl fun y hy ↦
          (crystalLocalEnergy_eq_sum_isSeat_up η k (Finset.mem_Icc.mp hy).1).symm

/-- Asymptotic crystal local energy identity on $\Omega_{<\infty}$: if $\eta(y) = 0$ for all
$y > X$, then `(kkr η h).shape.colPrefixSum k` equals the crystal local energy sum on $[1, X]$. -/
theorem colPrefixSum_kkr_eq_sum_crystalLocalEnergy {η : BBSConfig} (h : η.HasFiniteBalls) {X : ℕ}
    (hX : ∀ y, X < y → η y = false) (k : ℕ) :
    (kkr η h).shape.colPrefixSum k =
      ∑ y ∈ Finset.Icc 1 X, crystalLocalEnergy (η y).toNat k (carrierLoad (k : ℕ∞) η (y - 1)) := by
  rw [kkr_eq_kkrSeq_of_forall_gt_eq_false h hX, colPrefixSum_kkrSeq_eq_sum_crystalLocalEnergy]

/-! ### 2. KKR–Slot Correspondence -/

private lemma isSeat_eq_false_of_seatSlotPos_eq {k m s l : ℕ} {η : BBSConfig} (σ : SeatPolarity)
    (hs : seatSlotPos k m η = (s : ℕ∞)) (hl : l ≤ k) :
    isSeat l σ η s = false := by
  rcases Nat.eq_zero_or_pos l with rfl | hl1
  · simp
  · cases s with
    | zero => simp
    | succ z =>
      have hne : effectivePos k η (z + 1) ≠ effectivePos k η z := fun heq ↦ by
        have hz_eq : effectivePos k η z = m := heq.symm.trans (effectivePos_seatSlotPos hs)
        have hle := (effectivePos_eq_iff_seatSlotPos.mp hz_eq).1
        rw [hs, ENat.natCast_le_natCast] at hle; omega
      rw [Ne, effectivePos_succ_eq_self_iff] at hne; push Not at hne
      obtain ⟨hu, hd⟩ := hne l (Finset.mem_Icc.mpr ⟨hl1, hl⟩)
      cases σ <;> [exact Bool.eq_false_iff.mpr hu; exact Bool.eq_false_iff.mpr hd]

private lemma exists_gt_seatMult_eq_and_isSeat_up {k s z j : ℕ} {η : BBSConfig}
    (hk : 1 ≤ k) (hsz : s ≤ z) (hlo : seatMult k .up η s < j) (hhi : j ≤ seatMult k .up η z) :
    ∃ y, s < y ∧ y ≤ z ∧ seatMult k .up η y = j ∧ isSeat k .up η y = true := by
  induction z, hsz using Nat.le_induction with
  | base => omega
  | succ w _ ih =>
    by_cases hw : j ≤ seatMult k .up η w
    · obtain ⟨y, hsy, hyw, hmy, hseat⟩ := ih hw
      exact ⟨y, hsy, Nat.le_succ_of_le hyw, hmy, hseat⟩
    · have hstep := seatMult_succ_sub_eq hk .up η w
      have hku : isSeat k .up η (w + 1) = true := by
        cases hs : isSeat k .up η (w + 1) <;> [(rw [hs] at hstep; simp at hstep; omega); rfl]
      have hkp1 : isSeat (k + 1) .up η (w + 1) = false := by
        cases hs : isSeat (k + 1) .up η (w + 1) <;> [rfl; (have := (isSeat_unique hku hs).1; omega)]
      rw [hku, hkp1, Bool.toNat_true, Bool.toNat_false] at hstep
      exact ⟨w + 1, by omega, le_rfl, by omega, hku⟩

private lemma seatSlotPos_le_lastSeatTime_iff {k m s X j : ℕ} {η : BBSConfig}
    (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hj2 : j ≤ seatMult k .up η X) (hsX : s ≤ X)
    (hs : seatSlotPos k m η = (s : ℕ∞)) :
    s ≤ lastSeatTime k .up η X j ↔ seatMult k .up η s < j := by
  constructor
  · intro hst
    obtain ⟨ht1, _, hmt, hseat⟩ := lastSeatTime_mem hk hj1 hj2
    set t := lastSeatTime k .up η X j
    have hne : t ≠ s := fun heq ↦ Bool.false_ne_true
      ((isSeat_eq_false_of_seatSlotPos_eq .up hs le_rfl).symm.trans (heq ▸ hseat))
    have hst_lt : s < t := lt_of_le_of_ne hst hne.symm
    have hbal := seatMult_up_eq_down_of_seatSlotPos hk hs
    have hmp_pred : matchingPoint k (seatMult k .up η s) η ≤ ((t - 1 : ℕ) : ℕ∞) :=
      le_trans (matchingPoint_le_coe_iff.mpr ⟨le_rfl, le_of_eq hbal⟩)
        (ENat.natCast_le_natCast.mpr (by omega))
    have hle_pred := (matchingPoint_le_coe_iff.mp hmp_pred).1
    have hkp1 : isSeat (k + 1) .up η t = false := by
      cases h2 : isSeat (k + 1) .up η t <;> [rfl; (have := (isSeat_unique hseat h2).1; omega)]
    have hstep := seatMult_succ_sub_eq hk .up η (t - 1)
    rw [show t - 1 + 1 = t by omega, hseat, hkp1, Bool.toNat_true, Bool.toNat_false] at hstep
    omega
  · intro hlt
    obtain ⟨y, hsy, hyX, hmy, hseat⟩ := exists_gt_seatMult_eq_and_isSeat_up hk hsX hlt hj2
    exact le_trans (le_of_lt hsy) (le_lastSeatTime hyX hmy hseat)

/-- Element count in a mapped `List.range` via filtered length. -/
theorem count_map_eq_length_filter {α β : Type*} [DecidableEq β] (l : List α) (f : α → β)
    (b : β) : (l.map f).count b = (l.filter fun a ↦ decide (f a = b)).length := by
  induction l with
  | nil => rfl
  | cons a tl ih => rw [List.map_cons, List.filter_cons]; by_cases h : f a = b <;> simp [h, ih]

/-- Finite-prefix KKR–seat correspondence on all of $\Omega$: for any configuration
$\eta \in \Omega$, $k \ge 1$, slot index $i \in \mathbb{N}$, and prefix $X \in \mathbb{N}$
satisfying $s_k(i + 1) \le X$, the multiplicity of $i - k$ in `(kkrSeq η X).riggings k` equals
$\zeta_k(i)$. -/
theorem count_riggings_kkrSeq_eq_seatDecomp (η : BBSConfig) {k : ℕ} (hk : 1 ≤ k) (i X : ℕ)
    (hX : seatSlotPos k (i + 1) η ≤ (X : ℕ∞)) :
    ((kkrSeq η X).riggings k).count ((i : ℤ) - (k : ℤ)) = seatDecomp k η i := by
  have hs₁_le : seatSlotPos k i η ≤ (X : ℕ∞) :=
    le_trans (seatSlotPos_mono k (Nat.le_succ i) η) hX
  obtain ⟨s₁, hs₁_eq⟩ :=
    ENat.ne_top_iff_exists.mp (lt_of_le_of_lt hs₁_le (ENat.natCast_lt_top X)).ne
  obtain ⟨s₂, hs₂_eq⟩ := ENat.ne_top_iff_exists.mp (lt_of_le_of_lt hX (ENat.natCast_lt_top X)).ne
  have hs₁ : seatSlotPos k i η = (s₁ : ℕ∞) := hs₁_eq.symm
  have hs₂ : seatSlotPos k (i + 1) η = (s₂ : ℕ∞) := hs₂_eq.symm
  have hs₁X : s₁ ≤ X := ENat.natCast_le_natCast.mp (hs₁ ▸ hs₁_le)
  have hs₂X : s₂ ≤ X := ENat.natCast_le_natCast.mp (hs₂ ▸ hX)
  set M := seatMult k .up η X
  set m₁ := seatMult k .up η s₁
  set m₂ := seatMult k .up η s₂
  have hm₁₂ : m₁ ≤ m₂ := seatMult_seatSlotPos_mono hk .up hs₁ hs₂
  have hm₂M : m₂ ≤ M := by
    have hbal₂ := seatMult_up_eq_down_of_seatSlotPos hk hs₂
    have hmp : matchingPoint k m₂ η ≤ (X : ℕ∞) :=
      le_trans (matchingPoint_le_coe_iff.mpr ⟨le_rfl, le_of_eq hbal₂⟩)
        (ENat.natCast_le_natCast.mpr hs₂X)
    exact (matchingPoint_le_coe_iff.mp hmp).1
  rw [kkrSeq_eq_polarizedRiggedConfig_up, riggings_polarizedRiggedConfig,
    polarizedRiggings_eq_map_lastSeatTime .up η X hk, count_map_eq_length_filter]
  have hfilt : (List.range M).filter
      (fun j ↦ decide (polarizedVacancy .up k η (lastSeatTime k .up η X (j + 1)) =
        (i : ℤ) - (k : ℤ))) =
      (List.range M).filter (fun j ↦ decide (m₁ ≤ j ∧ j < m₂)) := by
    refine List.filter_congr fun j hj ↦ ?_
    rw [List.mem_range] at hj
    have hseat := (lastSeatTime_mem (σ := .up) (η := η) hk (by omega : 1 ≤ j + 1)
      (by omega : j + 1 ≤ M)).2.2.2
    simp only [decide_eq_decide]
    rw [polarizedVacancy_up_of_isSeat hseat, sub_left_inj, Nat.cast_inj,
      effectivePos_eq_iff_seatSlotPos, hs₁, hs₂, ENat.natCast_le_natCast, ENat.natCast_lt_natCast,
      ← not_le (a := s₂),
      seatSlotPos_le_lastSeatTime_iff hk (by omega) (by omega) hs₁X hs₁,
      seatSlotPos_le_lastSeatTime_iff hk (by omega) (by omega) hs₂X hs₂]
    omega
  have hcard : ((List.range M).filter (fun j ↦ decide (m₁ ≤ j ∧ j < m₂))).length = m₂ - m₁ := by
    have hto : ((List.range M).filter (fun j ↦ decide (m₁ ≤ j ∧ j < m₂))).toFinset =
        Finset.Ico m₁ m₂ := by
      ext j
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
        Finset.mem_Ico]
      omega
    rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _), hto, Nat.card_Ico]
  rw [hfilt, hcard, seatDecomp_eq_seatMult_sub hk .up hs₁ hs₂]

/-- Asymptotic KKR–seat correspondence on $\Omega_{<\infty}$: for $k \ge 1$ and $i \in \mathbb{N}$,
$\zeta_k(i)$ equals the multiplicity of $i - k$ in `(kkr η h).riggings k`. -/
theorem seatDecomp_eq_count_kkr_riggings {η : BBSConfig} (h : η.HasFiniteBalls) {k : ℕ}
    (hk : 1 ≤ k) (i : ℕ) :
    seatDecomp k η i = ((kkr η h).riggings k).count ((i : ℤ) - (k : ℤ)) := by
  obtain ⟨X₀, hX₀⟩ := BBSConfig.HasFiniteBalls.exists_forall_gt_eq_false.mp h
  obtain ⟨s₂, hs₂⟩ := ENat.ne_top_iff_exists.mp (h.seatSlotPos_lt_top k (i + 1)).ne
  let X := max X₀ s₂
  rw [kkr_eq_kkrSeq_of_forall_gt_eq_false h (X := X) (fun y hy ↦ hX₀ y (by omega))]
  exact (count_riggings_kkrSeq_eq_seatDecomp η hk i X
    (hs₂.symm ▸ ENat.natCast_le_natCast.mpr (le_max_right X₀ s₂))).symm

/-- Computable effective-position formula for `(kkrSeq η x).riggings k` (`k ≥ 1`):
$J_{k, j}(x) = \xi_k(t_k^\uparrow(x, j)) - k$. -/
theorem riggings_kkrSeq_eq_map_effectivePos (η : BBSConfig) (x : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (kkrSeq η x).riggings k =
      (List.range (seatMult k .up η x)).map fun j ↦
        (effectivePos k η (lastSeatTime k .up η x (j + 1)) : ℤ) - (k : ℤ) := by
  rw [kkrSeq_eq_polarizedRiggedConfig_up, riggings_polarizedRiggedConfig,
    polarizedRiggings_eq_map_lastSeatTime .up η x hk]
  refine List.map_congr_left fun j hj ↦ ?_
  rw [List.mem_range] at hj
  exact polarizedVacancy_up_of_isSeat (lastSeatTime_mem hk (by omega) (by omega)).2.2.2

/-- KKR–Slot correspondence: for $\eta \in \Omega_{<\infty}$, $k \ge 1$, and $i \in \mathbb{N}$,
the Takahashi–Satsuma slot decomposition $\tilde{\zeta}_k(i)$ equals the multiplicity of $i - k$ in
`(kkr η h).riggings k`. -/
theorem slotDecomp_eq_count_kkr_riggings {η : BBSConfig} (h : η.HasFiniteBalls) {k : ℕ}
    (hk : 1 ≤ k) (i : ℕ) :
    slotDecomp k η h i = ((kkr η h).riggings k).count ((i : ℤ) - (k : ℤ)) := by
  rw [slotDecomp_eq_seatDecomp, seatDecomp_eq_count_kkr_riggings h hk]

/-! ### 3. Finite-Capacity Slot Linearization and KOSTY Rigging
Linearization -/

/-- General-capacity slot linearization: on $\Omega_{<\infty}$, for every carrier capacity
$\ell \in \mathbb{N} \cup \{\infty\}$, $k \ge 1$, and $i \in \mathbb{N}$,
$(T_\ell \tilde{\zeta})_k(i) = \tilde{\zeta}_k(i - (k \wedge \ell))$ (vanishing for
$i < k \wedge \ell$). -/
theorem slotDecomp_bbsStep {η : BBSConfig} (h : η.HasFiniteBalls) (ℓ : ℕ∞) {k : ℕ} (hk : 1 ≤ k)
    (i : ℕ) :
    slotDecomp k (bbsStep ℓ η) (h.bbsStep ℓ) i =
      if capShift k ℓ ≤ i then slotDecomp k η h (i - capShift k ℓ) else 0 := by
  rw [slotDecomp_eq_seatDecomp (h.bbsStep ℓ), h.seatDecomp_bbsStep ℓ hk i]
  split_ifs with hcs
  · exact (slotDecomp_eq_seatDecomp h k (i - capShift k ℓ)).symm
  · rfl

/-- Integer-indexed general-capacity slot linearization: on $\Omega_{<\infty}$,
$(T_\ell \tilde{\zeta})_k(i) = \tilde{\zeta}_k(i - (k \wedge \ell))$ for all
$\ell \in \mathbb{N} \cup \{\infty\}$, $k \ge 1$, and $i \in \mathbb{Z}$. -/
theorem slotDecompInt_bbsStep {η : BBSConfig} (h : η.HasFiniteBalls) (ℓ : ℕ∞) {k : ℕ} (hk : 1 ≤ k)
    (i : ℤ) :
    slotDecompInt k (bbsStep ℓ η) (h.bbsStep ℓ) i =
      slotDecompInt k η h (i - (capShift k ℓ : ℤ)) := by
  rw [slotDecompInt_eq_seatDecompInt (h.bbsStep ℓ), slotDecompInt_eq_seatDecompInt h]
  exact h.seatDecompInt_bbsStep ℓ hk i

private lemma count_map_add_right (l : List ℤ) (c z : ℤ) :
    (l.map (· + c)).count z = l.count (z - c) := by
  rw [count_map_eq_length_filter]
  have hid := count_map_eq_length_filter l id (z - c)
  rw [List.map_id] at hid; rw [hid]; congr 1
  refine List.filter_congr fun x _ ↦ ?_
  simp only [decide_eq_decide, id_eq]; omega

/-- Weakly increasing integer lists with identical entry counts are equal. -/
theorem eq_of_pairwise_le_of_forall_count_eq {l₁ l₂ : List ℤ} (h₁ : l₁.Pairwise (· ≤ ·))
    (h₂ : l₂.Pairwise (· ≤ ·)) (hcnt : ∀ z : ℤ, l₁.count z = l₂.count z) : l₁ = l₂ :=
  (List.perm_iff_count.mpr hcnt).eq_of_pairwise (fun _ _ _ _ ↦ le_antisymm) h₁ h₂

private lemma count_riggings_eq_zero_of_lt {rc : RiggedConfig} {k : ℕ} (hk : 1 ≤ k) {z : ℤ}
    (hz : z < -(k : ℤ)) : (rc.riggings k).count z = 0 :=
  List.count_eq_zero.mpr fun hmem ↦ not_le_of_gt hz (rc.lower_bound k hk z hmem)

/-- Rigging linearization under the KKR bijection on $\Omega_{<\infty}$: one step of capacity-$\ell$
BBS shifts every entry of the $k$-th rigging list by $k \wedge \ell = \mathrm{capShift}(k, \ell)$.
-/
theorem riggings_kkr_bbsStep {η : BBSConfig} (h : η.HasFiniteBalls) (ℓ : ℕ∞) (k : ℕ) :
    (kkr (bbsStep ℓ η) (h.bbsStep ℓ)).riggings k =
      ((kkr η h).riggings k).map (· + (capShift k ℓ : ℤ)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · refine eq_of_pairwise_le_of_forall_count_eq
      ((kkr (bbsStep ℓ η) (h.bbsStep ℓ)).pairwise_le k)
      (List.pairwise_map.mpr <| ((kkr η h).pairwise_le k).imp fun hab ↦ by omega)
      fun z ↦ ?_
    rw [count_map_add_right]
    by_cases hz : z < -(k : ℤ)
    · rw [count_riggings_eq_zero_of_lt hk hz,
        count_riggings_eq_zero_of_lt hk (by omega : z - (capShift k ℓ : ℤ) < -(k : ℤ))]
    · set i : ℕ := (z + (k : ℤ)).toNat
      have hzi : z = (i : ℤ) - (k : ℤ) := by omega
      rw [hzi, ← seatDecomp_eq_count_kkr_riggings (h.bbsStep ℓ) hk i, h.seatDecomp_bbsStep ℓ hk i]
      split_ifs with hcs
      · have hsub : (i : ℤ) - (k : ℤ) - (capShift k ℓ : ℤ) =
            ((i - capShift k ℓ : ℕ) : ℤ) - (k : ℤ) := by omega
        rw [hsub, ← seatDecomp_eq_count_kkr_riggings h hk (i - capShift k ℓ)]
      · exact (count_riggings_eq_zero_of_lt hk (by omega)).symm

private lemma eq_of_forall_rowMult_eq {μ₁ μ₂ : YoungDiagram}
    (hrm : ∀ k, 1 ≤ k → μ₁.rowMult k = μ₂.rowMult k) : μ₁ = μ₂ := by
  let K := max (μ₁.rowLen 0) (μ₂.rowLen 0)
  have hcolK₁ : μ₁.colLen K = 0 := by
    by_contra hne
    have hlt := YoungDiagram.mem_iff_lt_rowLen.mp
      (YoungDiagram.mem_iff_lt_colLen.mpr (by omega : 0 < μ₁.colLen K))
    omega
  have hcolK₂ : μ₂.colLen K = 0 := by
    by_contra hne
    have hlt := YoungDiagram.mem_iff_lt_rowLen.mp
      (YoungDiagram.mem_iff_lt_colLen.mpr (by omega : 0 < μ₂.colLen K))
    omega
  have hcol : ∀ c : ℕ, μ₁.colLen c = μ₂.colLen c := fun c ↦ by
    by_cases hcK : c < K
    · have h₁ := μ₁.colLen_sub_colLen_add_eq_sum_rowMult c (K - c)
      have h₂ := μ₂.colLen_sub_colLen_add_eq_sum_rowMult c (K - c)
      rw [show c + (K - c) = K by omega, hcolK₁, Nat.sub_zero] at h₁
      rw [show c + (K - c) = K by omega, hcolK₂, Nat.sub_zero] at h₂
      rw [h₁, h₂]
      exact Finset.sum_congr rfl fun m hm ↦ hrm (c + m)
        (by have := (Finset.mem_Icc.mp hm).1; omega)
    · have hle₁ := μ₁.colLen_anti K c (by omega); have hle₂ := μ₂.colLen_anti K c (by omega); omega
  ext ⟨r, c⟩; simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen, hcol c]

/-- Conservation of the KKR Young diagram $\mu$ under capacity-$\ell$ BBS: for every
$\eta \in \Omega_{<\infty}$ and $\ell \in \mathbb{N} \cup \{\infty\}$,
`(kkr (bbsStep ℓ η) (h.bbsStep ℓ)).shape = (kkr η h).shape`. -/
theorem shape_kkr_bbsStep {η : BBSConfig} (h : η.HasFiniteBalls) (ℓ : ℕ∞) :
    (kkr (bbsStep ℓ η) (h.bbsStep ℓ)).shape = (kkr η h).shape := by
  refine eq_of_forall_rowMult_eq fun k hk ↦ ?_
  rw [← (kkr (bbsStep ℓ η) (h.bbsStep ℓ)).length_riggings_all k,
    ← (kkr η h).length_riggings_all k, riggings_kkr_bbsStep h ℓ k, List.length_map]


/-! ### 5. Concrete Non-Vacuity Witnesses -/

/-- Concrete witnesses on `singleSolitonConfig 2` ($\eta = 11000\dots$) for KKR–slot rigging counts,
rigging shift under `bbsStep 1` and `bbsStep ⊤`, and finite-capacity slot linearization. -/
theorem kosty_and_slot_singleSoliton_witnesses :
    (kkr (singleSolitonConfig 2) (hasFiniteBalls_singleSolitonConfig 2)).riggings 2 = [-2] ∧
      (kkr (bbsStep 1 (singleSolitonConfig 2))
        ((hasFiniteBalls_singleSolitonConfig 2).bbsStep 1)).riggings 2 = [-1] ∧
      (kkr (bbsStep ⊤ (singleSolitonConfig 2))
        ((hasFiniteBalls_singleSolitonConfig 2).bbsStep ⊤)).riggings 2 = [0] ∧
      slotDecomp 2 (bbsStep 1 (singleSolitonConfig 2))
        ((hasFiniteBalls_singleSolitonConfig 2).bbsStep 1) 0 = 0 ∧
      slotDecomp 2 (bbsStep 1 (singleSolitonConfig 2))
        ((hasFiniteBalls_singleSolitonConfig 2).bbsStep 1) 1 = 1 := by
  let h2 := hasFiniteBalls_singleSolitonConfig 2
  have hkkr_eq : kkr (singleSolitonConfig 2) h2 = kkrSeq (singleSolitonConfig 2) 2 :=
    kkr_eq_kkrSeq_of_forall_gt_eq_false h2 fun y hy ↦ by
      rw [singleSolitonConfig_def, decide_eq_false_iff_not]; omega
  have hrig0 : (kkr (singleSolitonConfig 2) h2).riggings 2 = [-2] := by
    rw [hkkr_eq, riggings_kkrSeq_eq_map_effectivePos _ 2 (by omega)]; decide
  have hcs1 : capShift 2 1 = 1 := by
    rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, capShift_coe]; decide
  have hrig1 : (kkr (bbsStep 1 (singleSolitonConfig 2)) (h2.bbsStep 1)).riggings 2 = [-1] := by
    rw [riggings_kkr_bbsStep h2 1 2, hrig0, hcs1]; decide
  have hrig_top : (kkr (bbsStep ⊤ (singleSolitonConfig 2)) (h2.bbsStep ⊤)).riggings 2 = [0] := by
    rw [riggings_kkr_bbsStep h2 ⊤ 2, hrig0, capShift_top]; decide
  have hsd0 := slot_empty_vs_singleSoliton_witnesses.2.2.2.2.2
  have hsl_1_0 : slotDecomp 2 (bbsStep 1 (singleSolitonConfig 2)) (h2.bbsStep 1) 0 = 0 := by
    rw [slotDecomp_bbsStep h2 1 (by omega) 0, hcs1]; simp
  have hsl_1_1 : slotDecomp 2 (bbsStep 1 (singleSolitonConfig 2)) (h2.bbsStep 1) 1 = 1 := by
    rw [slotDecomp_bbsStep h2 1 (by omega) 1, hcs1]; simpa using hsd0
  exact ⟨hrig0, hrig1, hrig_top, hsl_1_0, hsl_1_1⟩

/-- Concrete witnesses on `paperExampleConfig` ($\eta = 110011101100011000\dots$): verifies the full
KKR riggings `J_1 = [3]`, `J_2 = [-2, 1]`, `J_4 = [-4]`, rigging shifts under `bbsStep 2` and
`bbsStep ⊤`, and finite-capacity slot linearization `slotDecomp 4 (bbsStep 2 η) _ 2 = 1`. -/
theorem kosty_and_slot_paperExample_witnesses :
    (kkr paperExampleConfig hasFiniteBalls_paperExampleConfig).riggings 1 = [3] ∧
      (kkr paperExampleConfig hasFiniteBalls_paperExampleConfig).riggings 2 = [-2, 1] ∧
      (kkr paperExampleConfig hasFiniteBalls_paperExampleConfig).riggings 4 = [-4] ∧
      (kkr (bbsStep 2 paperExampleConfig)
        (hasFiniteBalls_paperExampleConfig.bbsStep 2)).riggings 4 = [-2] ∧
      (kkr (bbsStep ⊤ paperExampleConfig)
        (hasFiniteBalls_paperExampleConfig.bbsStep ⊤)).riggings 4 = [0] ∧
      slotDecomp 4 (bbsStep 2 paperExampleConfig)
        (hasFiniteBalls_paperExampleConfig.bbsStep 2) 0 = 0 ∧
      slotDecomp 4 (bbsStep 2 paperExampleConfig)
        (hasFiniteBalls_paperExampleConfig.bbsStep 2) 2 = 1 ∧
      slotDecomp 4 (bbsStep 2 paperExampleConfig)
        (hasFiniteBalls_paperExampleConfig.bbsStep 2) 4 = 0 := by
  let hp := hasFiniteBalls_paperExampleConfig
  have hkkr_eq : kkr paperExampleConfig hp = kkrSeq paperExampleConfig 15 :=
    kkr_eq_kkrSeq_of_forall_gt_eq_false hp fun x hx ↦ by
      rw [paperExampleConfig_def, decide_eq_false_iff_not]
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hrig1 : (kkr paperExampleConfig hp).riggings 1 = [3] := by
    rw [hkkr_eq, riggings_kkrSeq_eq_map_effectivePos _ 15 (by omega)]; decide
  have hrig2 : (kkr paperExampleConfig hp).riggings 2 = [-2, 1] := by
    rw [hkkr_eq, riggings_kkrSeq_eq_map_effectivePos _ 15 (by omega)]; decide
  have hrig4 : (kkr paperExampleConfig hp).riggings 4 = [-4] := by
    rw [hkkr_eq, riggings_kkrSeq_eq_map_effectivePos _ 15 (by omega)]; decide
  have hcs2 : capShift 4 2 = 2 := by
    rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, capShift_coe]; decide
  have hrig4_2 : (kkr (bbsStep 2 paperExampleConfig) (hp.bbsStep 2)).riggings 4 = [-2] := by
    rw [riggings_kkr_bbsStep hp 2 4, hrig4, hcs2]; decide
  have hrig4_top : (kkr (bbsStep ⊤ paperExampleConfig) (hp.bbsStep ⊤)).riggings 4 = [0] := by
    rw [riggings_kkr_bbsStep hp ⊤ 4, hrig4, capShift_top]; decide
  obtain ⟨_, hs0, hs2, hs4⟩ := seatDecomp_four_bbsStep_two_paperExampleConfig
  exact ⟨hrig1, hrig2, hrig4, hrig4_2, hrig4_top,
    (slotDecomp_eq_seatDecomp (hp.bbsStep 2) 4 0).trans hs0,
    (slotDecomp_eq_seatDecomp (hp.bbsStep 2) 4 2).trans hs2,
    (slotDecomp_eq_seatDecomp (hp.bbsStep 2) 4 4).trans hs4⟩


end Papers.arxiv_2301_00132
