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

public import Papers.arxiv_2301_00132.SolitonLaminarity

/-!
# Seat-Slot Equivalence, FNRW Theorem 1.4, and Carrier Characterization

Proves Proposition 2.3, FNRW Theorem 1.4 infinite-capacity slot
linearization (`slotDecomp_bbsStep_top`), and Proposition 5.2.
-/

@[expose] public section

namespace Papers.arxiv_2301_00132

/-! ### 2. Seat-Slot Equivalence -/

private lemma slotVal_lt_iff_exists_isSeat_Icc {η : BBSConfig} (h : η.HasFiniteBalls) {k y : ℕ}
    (hy : 1 ≤ y) :
    slotVal η h y < (k : ℕ∞) ↔
      ∃ l ∈ Finset.Icc 1 k, isSeat l .up η y = true ∨ isSeat l .down η y = true := by
  constructor
  · intro hlt
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (lt_of_lt_of_le hlt le_top).ne
    rw [← hm, ENat.natCast_lt_natCast] at hlt
    refine ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    exact (isSeat_or_iff_slotVal_eq h (by omega) hy).mpr (by simpa using hm.symm)
  · rintro ⟨l, hl, hseat⟩; rw [Finset.mem_Icc] at hl
    rw [(isSeat_or_iff_slotVal_eq h hl.1 hy).mp hseat, ENat.natCast_lt_natCast]; omega

/-- Equality $\tilde{\xi}_k(x) = \xi_k(x)$ between slot counts and effective positions on
$\Omega_{<\infty}$. -/
theorem slotCount_eq_effectivePos {η : BBSConfig} (h : η.HasFiniteBalls) (k x : ℕ) :
    slotCount k η h x = effectivePos k η x := by
  induction x with
  | zero => rw [slotCount_zero, effectivePos_zero_pos]
  | succ x ih =>
    rw [slotCount_succ, ih]; have hstep := effectivePos_succ k η x
    by_cases hs : (k : ℕ∞) ≤ slotVal η h (x + 1)
    · simp only [hs, ↓reduceIte]
      have hnot : ¬ effectivePos k η (x + 1) = effectivePos k η x := by
        rw [effectivePos_succ_eq_self_iff, ← slotVal_lt_iff_exists_isSeat_Icc h (by omega)]
        exact not_lt_of_ge hs
      omega
    · simp only [hs, ↓reduceIte, add_zero]
      exact ((effectivePos_succ_eq_self_iff k η x).mpr
        ((slotVal_lt_iff_exists_isSeat_Icc h (by omega)).mp (not_le.mp hs))).symm

/-- Equality $\tilde{s}_k(i) = s_k(i)$ on $\Omega_{<\infty}$. -/
theorem slotPos_coe_eq_seatSlotPos {η : BBSConfig} (h : η.HasFiniteBalls) (k i : ℕ) :
    (slotPos k i η h : ℕ∞) = seatSlotPos k i η := by
  have heff : effectivePos k η (slotPos k i η h) = i := by
    rw [← slotCount_eq_effectivePos h, slotCount_slotPos]
  refine le_antisymm ?_ (effectivePos_eq_iff_seatSlotPos.mp heff).1
  rw [seatSlotPos_def]; refine le_sInf ?_; rintro _ ⟨y, hy, rfl⟩
  rw [ENat.natCast_le_natCast]
  exact slotPos_le_of_slotCount_eq h (by rwa [slotCount_eq_effectivePos h])

private lemma slotVal_eq_pred_ind_eq_isSeat_add {η : BBSConfig} (h : η.HasFiniteBalls) {m y : ℕ}
    (hm : 1 ≤ m) (hy : 1 ≤ y) :
    (if slotVal η h y = ((m - 1 : ℕ) : ℕ∞) then (1 : ℤ) else 0) =
      ((isSeat m .up η y).toNat : ℤ) + ((isSeat m .down η y).toNat : ℤ) := by
  have hiff := isSeat_or_iff_slotVal_eq h hm hy
  cases hu : isSeat m .up η y <;> cases hd : isSeat m .down η y
  · have hne : slotVal η h y ≠ ((m - 1 : ℕ) : ℕ∞) := fun hs ↦ by
      rcases hiff.mpr hs with h1 | h2 <;> [exact Bool.false_ne_true (hu.symm.trans h1);
        exact Bool.false_ne_true (hd.symm.trans h2)]
    simp only [hne, ↓reduceIte]; rfl
  · simp [hiff.mp (Or.inr hd)]
  · simp [hiff.mp (Or.inl hu)]
  · exact absurd (isSeat_unique hu hd).2 SeatPolarity.noConfusion

/-- Equality $\tilde{\zeta}_k(i) = \zeta_k(i)$ between slot and seat decompositions on
$\Omega_{<\infty}$. -/
theorem slotDecomp_eq_seatDecomp {η : BBSConfig} (h : η.HasFiniteBalls) (k i : ℕ) :
    slotDecomp k η h i = seatDecomp k η i := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [seatDecomp_zero_seat, slotDecomp_def, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro γ _; simp only [decide_eq_true_eq, not_and]; intro hsz; have := γ.one_le_size; omega
  · let L := slotPos k i η h; let R := slotPos k (i + 1) η h
    have h₁ : seatSlotPos k i η = (L : ℕ∞) := (slotPos_coe_eq_seatSlotPos h k i).symm
    have h₂ : seatSlotPos k (i + 1) η = (R : ℕ∞) := (slotPos_coe_eq_seatSlotPos h k (i + 1)).symm
    have hLR : L ≤ R := le_of_lt (slotPos_strictMono k h (Nat.lt_succ_self i))
    have hpol : ∀ σ : SeatPolarity, (seatDecomp k η i : ℤ) =
        ∑ y ∈ Finset.Icc (L + 1) R,
          (((isSeat k σ η y).toNat : ℤ) - ((isSeat (k + 1) σ η y).toNat : ℤ)) := fun σ ↦ by
      have hm := seatMult_seatSlotPos_mono hk σ h₁ h₂
      have hunion : Finset.Icc 1 R = Finset.Icc 1 L ∪ Finset.Icc (L + 1) R := by
        ext y; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 L) (Finset.Icc (L + 1) R) := by
        rw [Finset.disjoint_left]; intro y hy1 hy2; simp only [Finset.mem_Icc] at hy1 hy2; omega
      rw [seatDecomp_eq_seatMult_sub hk σ h₁ h₂, Nat.cast_sub hm,
        seatMult_cast_eq_sum_sub hk σ η R, seatMult_cast_eq_sum_sub hk σ η L,
        hunion, Finset.sum_union hdisj, add_sub_cancel_left]
    have htwo := two_mul_slotDecomp_eq_sum h hk i
    have hsum_eq : ∑ y ∈ Finset.Icc (L + 1) R,
          ((if slotVal η h y = ((k - 1 : ℕ) : ℕ∞) then (1 : ℤ) else 0) -
            (if slotVal η h y = (k : ℕ∞) then (1 : ℤ) else 0)) =
        (∑ y ∈ Finset.Icc (L + 1) R,
            (((isSeat k .up η y).toNat : ℤ) - ((isSeat (k + 1) .up η y).toNat : ℤ))) +
          ∑ y ∈ Finset.Icc (L + 1) R,
            (((isSeat k .down η y).toNat : ℤ) - ((isSeat (k + 1) .down η y).toNat : ℤ)) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hy1 : 1 ≤ y := by have := (Finset.mem_Icc.mp hy).1; omega
      have hk_ind := slotVal_eq_pred_ind_eq_isSeat_add h hk hy1
      have hkp1_ind := slotVal_eq_pred_ind_eq_isSeat_add h (m := k + 1) (by omega) hy1
      simp only [Nat.add_sub_cancel] at hkp1_ind; omega
    have hup := hpol .up; have hdn := hpol .down
    change 2 * (slotDecomp k η h i : ℤ) = ∑ y ∈ Finset.Icc (L + 1) R, _ at htwo; omega

/-- Integer-indexed seat-slot equivalence $\tilde{\zeta}_k(i) = \zeta_k(i)$. -/
theorem slotDecompInt_eq_seatDecompInt {η : BBSConfig} (h : η.HasFiniteBalls) (k : ℕ) (i : ℤ) :
    slotDecompInt k η h i = seatDecompInt k η i := by
  rw [slotDecompInt_def, seatDecompInt_def]; split_ifs with hi
  · rfl
  · exact slotDecomp_eq_seatDecomp h k i.toNat

/-! ### 3. FNRW Infinite-Capacity Slot Linearization (`Theorem 1.4 in [FNRW]`) -/

/-- Infinite-capacity BBS linearization of the slot decomposition in $\mathbb{N}$-indexed form: for
$\eta \in \Omega_{<\infty}$ and $k \ge 1$, $(T\tilde{\zeta})_k(i) = \tilde{\zeta}_k(i - k)$ for
$k \le i$ and $0$ for $i < k$. -/
theorem slotDecomp_bbsStep_top {η : BBSConfig} (h : η.HasFiniteBalls) {k : ℕ} (hk : 1 ≤ k)
    (i : ℕ) :
    slotDecomp k (bbsStep ⊤ η) (h.bbsStep ⊤) i =
      if k ≤ i then slotDecomp k η h (i - k) else 0 := by
  rw [slotDecomp_eq_seatDecomp (h.bbsStep ⊤),
    seatDecomp_bbsStep_top hk (h.nonempty_and_finite_effectivePos k i)]
  split_ifs with hki
  · exact (slotDecomp_eq_seatDecomp h k (i - k)).symm
  · rfl

/-- Infinite-capacity BBS linearization of the $\mathbb{Z}$-indexed slot decomposition: for
$\eta \in \Omega_{<\infty}$, $k \ge 1$, and $i \in \mathbb{Z}$,
$(T\tilde{\zeta})_k(i) = \tilde{\zeta}_k(i - k)$. -/
theorem slotDecompInt_bbsStep_top {η : BBSConfig} (h : η.HasFiniteBalls) {k : ℕ} (hk : 1 ≤ k)
    (i : ℤ) :
    slotDecompInt k (bbsStep ⊤ η) (h.bbsStep ⊤) i = slotDecompInt k η h (i - (k : ℤ)) := by
  rw [slotDecompInt_eq_seatDecompInt (h.bbsStep ⊤), slotDecompInt_eq_seatDecompInt h]
  exact h.seatDecompInt_bbsStep_top hk i


/-! ### 5. Carrier Characterization of Slots -/

private lemma carrierLoad_coe_eq_self_iff_all_seatLoad (m : ℕ) (η : BBSConfig) (y : ℕ) :
    carrierLoad (m : ℕ∞) η y = m ↔ ∀ j ∈ Finset.Icc 1 m, seatLoad j η y = 1 := by
  rw [carrierLoad_coe_eq_sum_seatLoad]
  refine ⟨fun hsum j hj ↦ ?_, fun hall ↦ ?_⟩
  · by_contra hne
    have h0 := (seatLoad_eq_zero_or_one j η y).resolve_right hne
    have hlt : ∑ i ∈ Finset.Icc 1 m, seatLoad i η y < ∑ _i ∈ Finset.Icc 1 m, 1 :=
      Finset.sum_lt_sum (fun i _ ↦ seatLoad_le_one i η y) ⟨j, hj, by omega⟩
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul, mul_one] at hlt
    omega
  · calc ∑ j ∈ Finset.Icc 1 m, seatLoad j η y
        = ∑ _j ∈ Finset.Icc 1 m, 1 := Finset.sum_congr rfl hall
      _ = m := by simp

/-- Bounded carrier characterization of $k$-slots: for $\eta \in \Omega_{<\infty}$ and $x \ge 1$,
site `x` is a $k$-slot if and only if either `η x = true` and `W_l(x - 1) = l` for all
$1 \le l \le k$, or `η x = false` and `W_l(x - 1) = 0` for all $1 \le l \le k$. -/
theorem isSlot_iff_carrierLoad_eq {η : BBSConfig} (h : η.HasFiniteBalls) (k : ℕ) {x : ℕ}
    (hx : 1 ≤ x) :
    isSlot k η h x ↔
      (η x = true ∧ ∀ l ∈ Finset.Icc 1 k, carrierLoad (l : ℕ∞) η (x - 1) = l) ∨
      (η x = false ∧ ∀ l ∈ Finset.Icc 1 k, carrierLoad (l : ℕ∞) η (x - 1) = 0) := by
  have hrec_eta : isRecord η x = true → η x = false := fun hrec ↦ by
    obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le' hx
    rw [isRecord_succ] at hrec; cases hη : η (y + 1) <;> simp [hη] at hrec; rfl
  rcases existsUnique_isSeat_or_isRecord η hx with ⟨hrec, _⟩ | ⟨_, ⟨m, σ⟩, hseat, _⟩
  · have hη0 := hrec_eta hrec
    have hsl : isSlot k η h x := isSlot_of_isRecord k h hrec
    simp only [hsl, hη0, Bool.false_eq_true, false_and, true_and, false_or, true_iff]
    intro l _; rw [carrierLoad_coe_eq_sum_seatLoad, Finset.sum_eq_zero_iff]
    intro j _; exact seatLoad_pred_eq_zero_of_isRecord hx hrec
  · dsimp only at hseat
    have hm1 : 1 ≤ m := by
      cases σ <;>
        [exact (isSeat_up_eq_true_iff.mp hseat).1; exact (isSeat_down_eq_true_iff.mp hseat).1]
    have hsl_eq : slotVal η h x = ((m - 1 : ℕ) : ℕ∞) :=
      (isSeat_or_iff_slotVal_eq h hm1 hx).mp
        (by cases σ <;> [exact Or.inl hseat; exact Or.inr hseat])
    rw [isSlot_iff, hsl_eq, ENat.natCast_le_natCast]
    cases σ with
    | up =>
      have hη1 := eta_eq_true_of_isSeat_up hseat
      simp only [hη1, true_and, Bool.true_eq_false, false_and, or_false]
      refine ⟨fun hkm l hl ↦ ?_, fun hall ↦ ?_⟩
      · rw [Finset.mem_Icc] at hl
        rw [carrierLoad_coe_eq_self_iff_all_seatLoad]
        intro j hj; rw [Finset.mem_Icc] at hj
        exact seatLoad_pred_eq_one_of_isSeat_up hseat hj.1 (by omega)
      · by_contra hgt
        have hm_full := hall m (Finset.mem_Icc.mpr ⟨hm1, by omega⟩)
        have hm1' := (carrierLoad_coe_eq_self_iff_all_seatLoad m η (x - 1)).mp hm_full
          m (Finset.mem_Icc.mpr ⟨hm1, le_rfl⟩)
        have hm0 := (isSeat_up_eq_true_iff.mp hseat).2.2.1
        omega
    | down =>
      have hη0 := eta_eq_false_of_isSeat_down hseat
      simp only [hη0, Bool.false_eq_true, false_and, true_and, false_or]
      refine ⟨fun hkm l hl ↦ ?_, fun hall ↦ ?_⟩
      · rw [Finset.mem_Icc] at hl
        rw [carrierLoad_coe_eq_sum_seatLoad, Finset.sum_eq_zero_iff]
        intro j hj; rw [Finset.mem_Icc] at hj
        exact seatLoad_pred_eq_zero_of_isSeat_down hseat hj.1 (by omega)
      · by_contra hgt
        have hm_zero := hall m (Finset.mem_Icc.mpr ⟨hm1, by omega⟩)
        rw [carrierLoad_coe_eq_sum_seatLoad, Finset.sum_eq_zero_iff] at hm_zero
        have hm0 := hm_zero m (Finset.mem_Icc.mpr ⟨hm1, le_rfl⟩)
        have hm1' := (isSeat_down_eq_true_iff.mp hseat).2.2.1
        omega

/-- Carrier `sInf` characterization of $k$-slots on $\Omega_{<\infty}$ (`1 ≤ x`). -/
theorem isSlot_iff_carrierLoad_sInf {η : BBSConfig} (h : η.HasFiniteBalls) (k : ℕ) {x : ℕ}
    (hx : 1 ≤ x) :
    isSlot k η h x ↔
      (η x = true ∧ ((k + 1 : ℕ) : ℕ∞) ≤
        sInf ((↑) '' {l : ℕ | 1 ≤ l ∧ 1 ≤ l - carrierLoad (l : ℕ∞) η (x - 1)})) ∨
      (η x = false ∧ ((k + 1 : ℕ) : ℕ∞) ≤
        sInf ((↑) '' {l : ℕ | 1 ≤ l ∧ 1 ≤ carrierLoad (l : ℕ∞) η (x - 1)})) := by
  rw [isSlot_iff_carrierLoad_eq h k hx]
  have hiff1 : (∀ l ∈ Finset.Icc 1 k, carrierLoad (l : ℕ∞) η (x - 1) = l) ↔
      ((k + 1 : ℕ) : ℕ∞) ≤
        sInf ((↑) '' {l : ℕ | 1 ≤ l ∧ 1 ≤ l - carrierLoad (l : ℕ∞) η (x - 1)}) := by
    refine ⟨fun hall ↦ le_sInf ?_, fun hle l hl ↦ ?_⟩
    · rintro _ ⟨l, ⟨hl1, _⟩, rfl⟩; rw [ENat.natCast_le_natCast]; by_contra hlt
      have := hall l (Finset.mem_Icc.mpr ⟨hl1, by omega⟩); omega
    · rw [Finset.mem_Icc] at hl; have := carrierLoad_coe_le l η (x - 1); by_contra hne
      have hge := le_trans hle (sInf_le ⟨l, ⟨hl.1, by omega⟩, rfl⟩)
      rw [ENat.natCast_le_natCast] at hge; omega
  have hiff2 : (∀ l ∈ Finset.Icc 1 k, carrierLoad (l : ℕ∞) η (x - 1) = 0) ↔
      ((k + 1 : ℕ) : ℕ∞) ≤
        sInf ((↑) '' {l : ℕ | 1 ≤ l ∧ 1 ≤ carrierLoad (l : ℕ∞) η (x - 1)}) := by
    refine ⟨fun hall ↦ le_sInf ?_, fun hle l hl ↦ ?_⟩
    · rintro _ ⟨l, ⟨hl1, _⟩, rfl⟩; rw [ENat.natCast_le_natCast]; by_contra hlt
      have := hall l (Finset.mem_Icc.mpr ⟨hl1, by omega⟩); omega
    · rw [Finset.mem_Icc] at hl; by_contra hne
      have hge := le_trans hle (sInf_le ⟨l, ⟨hl.1, by omega⟩, rfl⟩)
      rw [ENat.natCast_le_natCast] at hge; omega
  rw [hiff1, hiff2]


/-- Non-vacuity witness on `paperExampleConfig` for $4$-soliton slot linearization. -/
theorem slotEquivalence_paperExample_witnesses :
    slotDecomp 4 paperExampleConfig hasFiniteBalls_paperExampleConfig 0 = 1 ∧
      slotDecomp 4 (bbsStep ⊤ paperExampleConfig)
        (hasFiniteBalls_paperExampleConfig.bbsStep ⊤) 0 = 0 ∧
      slotDecomp 4 (bbsStep ⊤ paperExampleConfig)
        (hasFiniteBalls_paperExampleConfig.bbsStep ⊤) 4 = 1 := by
  obtain ⟨h0, hT0, hT4⟩ := seatDecomp_four_paperExampleConfig
  exact ⟨(slotDecomp_eq_seatDecomp hasFiniteBalls_paperExampleConfig 4 0).trans h0,
    (slotDecomp_eq_seatDecomp (hasFiniteBalls_paperExampleConfig.bbsStep ⊤) 4 0).trans hT0,
    (slotDecomp_eq_seatDecomp (hasFiniteBalls_paperExampleConfig.bbsStep ⊤) 4 4).trans hT4⟩


end Papers.arxiv_2301_00132
