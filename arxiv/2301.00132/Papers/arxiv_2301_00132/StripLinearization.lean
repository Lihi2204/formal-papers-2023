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

public import Papers.arxiv_2301_00132.StripThreshold

/-!
# General Capacity-`ℓ` Seat Linearization

Constructs the inductive `10`-elimination proof of `seatDecomp_bbsStep` and
`seatDecompInt_bbsStep` across all capacities `ℓ : ℕ∞` under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2301_00132

/-! ### 4. Unified Capacity-`ℓ` Seat Linearization and Concrete Witnesses -/

/-- Prefix agreement of $\pi(T_{l+1}\eta)$ and $R(T_l(\pi(\eta)))$ up to $\xi_1(\eta, X) + 1$ for
every $l \ge 1$ and $X \ge 0$. -/
theorem piStrip_bbsStep_succ_congr {l X z : ℕ} {η : BBSConfig} (hl : 1 ≤ l) (hz1 : 1 ≤ z)
    (hz : z ≤ effectivePos 1 η X + 1) :
    piStrip (bbsStep ((l + 1 : ℕ) : ℕ∞) η) z =
      (bbsStep (l : ℕ∞) (piStrip η)).rightShift z := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' hz1; cases u with
  | zero => exact piStrip_bbsStep_succ_one hl η
  | succ m =>
    obtain ⟨y, _, hy⟩ := effectivePos_surj_on_Iic (by omega : m + 1 ≤ effectivePos 1 η X)
    have hlt : seatSlotPos 1 (m + 1) η < ⊤ :=
      lt_of_le_of_lt (by rw [seatSlotPos_def]; exact sInf_le ⟨y, hy, rfl⟩) (ENat.natCast_lt_top y)
    obtain ⟨x, hx⟩ := ENat.ne_top_iff_exists.mp hlt.ne
    exact piStrip_bbsStep_succ_eq_rightShift hl hx.symm

/-- Pointwise dominance $(T_\ell \xi)_k(x) \ge \xi_k(x)$ across all finite and infinite capacities
$\ell \in \mathbb{N} \cup \{\infty\}$. -/
theorem effectivePos_le_bbsStep (k : ℕ) (ℓ : ℕ∞) (η : BBSConfig) (x : ℕ) :
    effectivePos k η x ≤ effectivePos k (bbsStep ℓ η) x := by
  induction k generalizing ℓ η x with
  | zero => simp
  | succ k ih =>
    cases ℓ with
    | top => exact effectivePos_le_bbsStep_top (k + 1) η x
    | coe n =>
      match n with
      | 0 => rw [ENat.natCast_zero, effectivePos_bbsStep_zero]
      | 1 =>
        rw [ENat.natCast_one, bbsStep_one_eq_rightShift]; exact effectivePos_le_rightShift _ η x
      | m + 2 =>
        set l := m + 1; have hl : 1 ≤ l := by omega
        change effectivePos (k + 1) η x ≤ effectivePos (k + 1) (bbsStep ((l + 1 : ℕ) : ℕ∞) η) x
        set z := effectivePos 1 η x; set z' := effectivePos 1 (bbsStep ((l + 1 : ℕ) : ℕ∞) η) x
        have hz' : z ≤ z' ∧ z' ≤ z + 1 := by
          have hT := effectivePos_one_bbsStep_succ hl η x
          change z' = z + _ at hT; split_ifs at hT <;> omega
        calc effectivePos (k + 1) η x
            = effectivePos k (piStrip η) z := (effectivePos_piStrip_effectivePos k η x).symm
          _ ≤ effectivePos k (bbsStep (l : ℕ∞) (piStrip η)) z := ih (l : ℕ∞) (piStrip η) z
          _ ≤ effectivePos k ((bbsStep (l : ℕ∞) (piStrip η)).rightShift) z :=
              effectivePos_le_rightShift k _ z
          _ ≤ effectivePos k ((bbsStep (l : ℕ∞) (piStrip η)).rightShift) z' :=
              effectivePos_mono_pos k _ hz'.1
          _ = effectivePos k (piStrip (bbsStep ((l + 1 : ℕ) : ℕ∞) η)) z' :=
              (effectivePos_congr (fun w hw1 hwl ↦
                piStrip_bbsStep_succ_congr hl hw1 (le_trans hwl hz'.2)) k).symm
          _ = effectivePos (k + 1) (bbsStep ((l + 1 : ℕ) : ℕ∞) η) x :=
              effectivePos_piStrip_effectivePos k _ x

/-- Slot positions never move right under capacity-`ℓ` BBS evolution:
$(T_\ell s)_k(i) \le s_k(i)$ for all $k, i \in \mathbb{N}$ and
$\ell \in \mathbb{N} \cup \{\infty\}$. -/
theorem seatSlotPos_bbsStep_le (k i : ℕ) (ℓ : ℕ∞) (η : BBSConfig) :
    seatSlotPos k i (bbsStep ℓ η) ≤ seatSlotPos k i η := by
  by_cases hlt : seatSlotPos k i η < ⊤
  · obtain ⟨x, hx⟩ := ENat.ne_top_iff_exists.mp hlt.ne; rw [← hx]
    obtain ⟨y, hyx, hy_eq⟩ := effectivePos_surj_on_Iic
      (effectivePos_seatSlotPos hx.symm ▸ effectivePos_le_bbsStep k ℓ η x)
    rw [seatSlotPos_def]; exact le_trans (sInf_le ⟨y, hy_eq, rfl⟩) (ENat.natCast_le_natCast.mpr hyx)
  · rw [top_unique (le_of_not_gt hlt)]; exact le_top

/-- Preservation of nonempty finite effective-position level sets under `bbsStep ℓ` for all
capacities $\ell \in \mathbb{N} \cup \{\infty\}$. -/
theorem nonempty_and_finite_effectivePos_bbsStep {k i : ℕ} (ℓ : ℕ∞) {η : BBSConfig}
    (h : {x : ℕ | effectivePos k η x = i}.Nonempty ∧ {x : ℕ | effectivePos k η x = i}.Finite) :
    {x : ℕ | effectivePos k (bbsStep ℓ η) x = i}.Nonempty ∧
      {x : ℕ | effectivePos k (bbsStep ℓ η) x = i}.Finite := by
  rw [nonempty_and_finite_effectivePos_iff_seatSlotPos_succ_lt_top] at h ⊢
  exact lt_of_le_of_lt (seatSlotPos_bbsStep_le k (i + 1) ℓ η) h

private lemma seatDecomp_congr_of_seatSlotPos_le {k m w₁ w₂ N : ℕ} {η₁ η₂ : BBSConfig}
    (hk : 1 ≤ k) (hcongr : ∀ z, 1 ≤ z → z ≤ N → η₁ z = η₂ z)
    (hs₁ : seatSlotPos k m η₁ = (w₁ : ℕ∞)) (hs₂ : seatSlotPos k (m + 1) η₁ = (w₂ : ℕ∞))
    (hw₂ : w₂ ≤ N) : seatDecomp k η₂ m = seatDecomp k η₁ m := by
  have hw₁ : w₁ ≤ N := by
    have hle := seatSlotPos_mono k (Nat.le_succ m) η₁
    rw [hs₁, hs₂, ENat.natCast_le_natCast] at hle; omega
  have hslot_eq : ∀ r w, w ≤ N → seatSlotPos k r η₁ = (w : ℕ∞) →
      seatSlotPos k r η₂ = (w : ℕ∞) := fun r w hw hs ↦ by
    obtain ⟨hw_mem, hmin⟩ := sInf_image_natCast_eq_coe_iff.mp (seatSlotPos_def k r η₁ ▸ hs)
    rw [seatSlotPos_def, sInf_image_natCast_eq_coe_iff]; refine ⟨?_, fun y hy ↦ ?_⟩
    · simp only [Set.mem_ofPred_eq] at hw_mem ⊢
      rwa [← effectivePos_congr (fun z hz1 hzw ↦ hcongr z hz1 (by omega)) k]
    · simp only [Set.mem_ofPred_eq]
      rw [← effectivePos_congr (fun z hz1 hzy ↦ hcongr z hz1 (by omega)) k]; exact hmin y hy
  rw [seatDecomp_eq_seatMult_sub hk .up (hslot_eq m w₁ hw₁ hs₁) (hslot_eq (m + 1) w₂ hw₂ hs₂),
    seatDecomp_eq_seatMult_sub hk .up hs₁ hs₂,
    seatMult_congr (fun z hz1 hzw ↦ hcongr z hz1 (by omega)) k .up,
    seatMult_congr (fun z hz1 hzw ↦ hcongr z hz1 (by omega)) k .up]

/-- Unified seat-number linearization theorem: for every $k \ge 1$,
$\ell \in \mathbb{N} \cup \{\infty\}$, and $i \in \mathbb{N}$ such that
$\{x \in \mathbb{N} : \xi_k(\eta, x) = i\}$ is nonempty and finite,
$(T_\ell \zeta)_k(i) = \zeta_k(i - (k \wedge \ell))$ when $k \wedge \ell \le i$ and $0$
otherwise. -/
theorem seatDecomp_bbsStep {k i : ℕ} (ℓ : ℕ∞) {η : BBSConfig} (hk : 1 ≤ k)
    (h : {x : ℕ | effectivePos k η x = i}.Nonempty ∧ {x : ℕ | effectivePos k η x = i}.Finite) :
    seatDecomp k (bbsStep ℓ η) i =
      if capShift k ℓ ≤ i then seatDecomp k η (i - capShift k ℓ) else 0 := by
  induction k, hk using Nat.le_induction generalizing i ℓ η with
  | base =>
    cases ℓ with
    | top => rw [capShift_top]; exact seatDecomp_bbsStep_top le_rfl h
    | coe n =>
      match n with
      | 0 => rw [capShift_coe, min_zero, ENat.natCast_zero, seatDecomp_bbsStep_zero]; simp
      | 1 =>
        rw [capShift_coe, min_self, ENat.natCast_one, bbsStep_one_eq_rightShift]; cases i <;> simp
      | m + 2 =>
        set l := m + 1; have hcs : capShift 1 ((l + 1 : ℕ) : ℕ∞) = 1 := by rw [capShift_coe]; omega
        change seatDecomp 1 (bbsStep ((l + 1 : ℕ) : ℕ∞) η) i = if capShift 1 ((l + 1 : ℕ) : ℕ∞) ≤ i
          then seatDecomp 1 η (i - capShift 1 ((l + 1 : ℕ) : ℕ∞)) else 0
        rw [hcs]; exact seatDecomp_one_bbsStep_succ (by omega) h
  | succ k hk ih =>
    cases ℓ with
    | top => rw [capShift_top]; exact seatDecomp_bbsStep_top (by omega) h
    | coe n =>
      match n with
      | 0 => rw [capShift_coe, min_zero, ENat.natCast_zero, seatDecomp_bbsStep_zero]; simp
      | 1 =>
        rw [show capShift (k + 1) ((1 : ℕ) : ℕ∞) = 1 by rw [capShift_coe]; omega,
          ENat.natCast_one, bbsStep_one_eq_rightShift]; cases i <;> simp
      | m + 2 =>
        set l := m + 1; have hl : 1 ≤ l := by omega
        have hcs : capShift (k + 1) ((l + 1 : ℕ) : ℕ∞) = capShift k (l : ℕ∞) + 1 := by
          rw [capShift_coe, capShift_coe]; omega
        change seatDecomp (k + 1) (bbsStep ((l + 1 : ℕ) : ℕ∞) η) i =
          if capShift (k + 1) ((l + 1 : ℕ) : ℕ∞) ≤ i then
            seatDecomp (k + 1) η (i - capShift (k + 1) ((l + 1 : ℕ) : ℕ∞)) else 0
        rw [(seatDecomp_succ_eq_piStrip hk
          (nonempty_and_finite_effectivePos_bbsStep ((l + 1 : ℕ) : ℕ∞) h)).2, hcs]
        cases i with
        | zero =>
          simp only [show ¬ (capShift k (l : ℕ∞) + 1 ≤ 0) by omega, ↓reduceIte]
          have hs₁ : seatSlotPos k 1 ((bbsStep (l : ℕ∞) (piStrip η)).rightShift) =
              ((1 : ℕ) : ℕ∞) := by
            rw [seatSlotPos_rightShift_succ, seatSlotPos_zero_right, zero_add, ENat.natCast_one]
          rw [(seatDecomp_congr_of_seatSlotPos_le hk
            (fun z hz1 hzw ↦ (piStrip_bbsStep_succ_congr (X := 0) hl hz1 (by simp; omega)).symm)
            (seatSlotPos_zero_right k _) hs₁ le_rfl), seatDecomp_rightShift_zero]
        | succ j =>
          have hlt_j2 := nonempty_and_finite_effectivePos_iff_seatSlotPos_succ_lt_top.mp h
          obtain ⟨X, hX⟩ := ENat.ne_top_iff_exists.mp hlt_j2.ne
          have hs_pi₂ := seatSlotPos_piStrip_eq_effectivePos hX.symm; set Z := effectivePos 1 η X
          have hlt_pi₁ : seatSlotPos k (j + 1) (piStrip η) < (Z : ℕ∞) :=
            hs_pi₂ ▸ seatSlotPos_strictMono_of_lt_top (Nat.lt_succ_self (j + 1))
              (hs_pi₂ ▸ ENat.natCast_lt_top Z)
          have hlt_T₁ :=
            lt_of_le_of_lt (seatSlotPos_bbsStep_le k (j + 1) (l : ℕ∞) (piStrip η)) hlt_pi₁
          have hlt_T₀ := lt_of_le_of_lt (seatSlotPos_mono k (Nat.le_succ j) _) hlt_T₁
          obtain ⟨w₁, hw₁⟩ := ENat.ne_top_iff_exists.mp (lt_trans hlt_T₀ (ENat.natCast_lt_top Z)).ne
          obtain ⟨w₂, hw₂⟩ := ENat.ne_top_iff_exists.mp (lt_trans hlt_T₁ (ENat.natCast_lt_top Z)).ne
          have hw₂Z : w₂ < Z := by rwa [← hw₂, ENat.natCast_lt_natCast] at hlt_T₁
          have hs_R₁ : seatSlotPos k (j + 1) ((bbsStep (l : ℕ∞) (piStrip η)).rightShift) =
              ((w₁ + 1 : ℕ) : ℕ∞) := by
            rw [seatSlotPos_rightShift_succ, ← hw₁, ← ENat.natCast_one, ← Nat.cast_add]
          have hs_R₂ : seatSlotPos k (j + 2) ((bbsStep (l : ℕ∞) (piStrip η)).rightShift) =
              ((w₂ + 1 : ℕ) : ℕ∞) := by
            rw [seatSlotPos_rightShift_succ, ← hw₂, ← ENat.natCast_one, ← Nat.cast_add]
          rw [seatDecomp_congr_of_seatSlotPos_le (N := Z + 1) hk
              (fun z hz1 hzw ↦ (piStrip_bbsStep_succ_congr hl hz1 hzw).symm) hs_R₁ hs_R₂ (by omega),
            seatDecomp_rightShift_succ, ih (l : ℕ∞)
              (nonempty_and_finite_effectivePos_iff_seatSlotPos_succ_lt_top.mpr
                (lt_trans hlt_pi₁ (ENat.natCast_lt_top Z)))]
          by_cases hle_cs : capShift k (l : ℕ∞) ≤ j
          · have hle_r : j - capShift k (l : ℕ∞) + 1 ≤ j + 2 := by omega
            have hfin_r := nonempty_and_finite_effectivePos_iff_seatSlotPos_succ_lt_top.mpr
              (lt_of_le_of_lt (seatSlotPos_mono (k + 1) hle_r η) hlt_j2)
            simp only [hle_cs, show capShift k (l : ℕ∞) + 1 ≤ j + 1 by omega, ↓reduceIte]
            rw [show j + 1 - (capShift k (l : ℕ∞) + 1) = j - capShift k (l : ℕ∞) by omega,
              (seatDecomp_succ_eq_piStrip hk hfin_r).2]
          · simp only [hle_cs, show ¬ (capShift k (l : ℕ∞) + 1 ≤ j + 1) by omega, ↓reduceIte]

/-- Unified $\mathbb{Z}$-indexed seat-number linearization across all capacities
$\ell \in \mathbb{N} \cup \{\infty\}$: under $k \ge 1$ and nonempty finiteness of
$\{x \in \mathbb{N} : \xi_k(\eta, x) = i\}$,
$(T_\ell \zeta)_k(i) = \zeta_k(i - (k \wedge \ell))$. -/
theorem seatDecompInt_bbsStep {k i : ℕ} (ℓ : ℕ∞) {η : BBSConfig} (hk : 1 ≤ k)
    (h : {x : ℕ | effectivePos k η x = i}.Nonempty ∧ {x : ℕ | effectivePos k η x = i}.Finite) :
    seatDecompInt k (bbsStep ℓ η) (i : ℤ) =
      seatDecompInt k η ((i : ℤ) - (capShift k ℓ : ℤ)) := by
  rw [seatDecompInt_natCast, seatDecomp_bbsStep ℓ hk h, seatDecompInt_def]
  split_ifs with hcs hneg <;>
    [omega; rw [show ((i : ℤ) - (capShift k ℓ : ℤ)).toNat = i - capShift k ℓ by omega]; rfl; omega]

/-- Unconditional $\mathbb{N}$-indexed seat linearization for $\eta \in \Omega_r$ across all
$\ell \in \mathbb{N} \cup \{\infty\}$. -/
theorem BBSConfig.HasInfinitelyManyRecords.seatDecomp_bbsStep {η : BBSConfig}
    (h : η.HasInfinitelyManyRecords) (ℓ : ℕ∞) {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    seatDecomp k (Papers.arxiv_2301_00132.bbsStep ℓ η) i =
      if capShift k ℓ ≤ i then seatDecomp k η (i - capShift k ℓ) else 0 :=
  Papers.arxiv_2301_00132.seatDecomp_bbsStep ℓ hk (h.nonempty_and_finite_effectivePos k i)

/-- Unconditional $\mathbb{Z}$-indexed seat linearization $(T_\ell \zeta)_k(i) =
\zeta_k(i - (k \wedge \ell))$ for all $\eta \in \Omega_r$, $\ell \in \mathbb{N} \cup \{\infty\}$,
$k \ge 1$, and $i \in \mathbb{Z}$. -/
theorem BBSConfig.HasInfinitelyManyRecords.seatDecompInt_bbsStep {η : BBSConfig}
    (h : η.HasInfinitelyManyRecords) (ℓ : ℕ∞) {k : ℕ} (hk : 1 ≤ k) (i : ℤ) :
    seatDecompInt k (Papers.arxiv_2301_00132.bbsStep ℓ η) i = seatDecompInt k η (i - (capShift k
      ℓ : ℤ)) := by
  by_cases hi : i < 0
  · rw [seatDecompInt_of_neg k _ hi, seatDecompInt_of_neg k η (by omega)]
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hi)
    exact Papers.arxiv_2301_00132.seatDecompInt_bbsStep ℓ hk (h.nonempty_and_finite_effectivePos
      k n)

/-- Unconditional $\mathbb{N}$-indexed seat linearization for $\eta \in \Omega_{<\infty}$ across all
$\ell \in \mathbb{N} \cup \{\infty\}$. -/
theorem BBSConfig.HasFiniteBalls.seatDecomp_bbsStep {η : BBSConfig}
    (h : η.HasFiniteBalls) (ℓ : ℕ∞) {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    seatDecomp k (Papers.arxiv_2301_00132.bbsStep ℓ η) i =
      if capShift k ℓ ≤ i then seatDecomp k η (i - capShift k ℓ) else 0 :=
  h.hasInfinitelyManyRecords.seatDecomp_bbsStep ℓ hk i

/-- Unconditional $\mathbb{Z}$-indexed seat linearization $(T_\ell \zeta)_k(i) =
\zeta_k(i - (k \wedge \ell))$ for all $\eta \in \Omega_{<\infty}$,
$\ell \in \mathbb{N} \cup \{\infty\}$, $k \ge 1$, and $i \in \mathbb{Z}$. -/
theorem BBSConfig.HasFiniteBalls.seatDecompInt_bbsStep {η : BBSConfig}
    (h : η.HasFiniteBalls) (ℓ : ℕ∞) {k : ℕ} (hk : 1 ≤ k) (i : ℤ) :
    seatDecompInt k (Papers.arxiv_2301_00132.bbsStep ℓ η) i = seatDecompInt k η (i - (capShift k
      ℓ : ℤ)) :=
  h.hasInfinitelyManyRecords.seatDecompInt_bbsStep ℓ hk i

/-- Active finite-capacity truncation witness on `paperExampleConfig`: under `bbsStep 2`, the unique
$4$-soliton at effective position `0` shifts by $\min(4, 2) = 2$ to position `2` (leaving `0` and
`4` empty), contrasting with the shift to `4` under `bbsStep ⊤`. -/
theorem seatDecomp_four_bbsStep_two_paperExampleConfig :
    seatDecomp 4 paperExampleConfig 0 = 1 ∧ seatDecomp 4 (bbsStep 2 paperExampleConfig) 0 = 0 ∧
      seatDecomp 4 (bbsStep 2 paperExampleConfig) 2 = 1 ∧
      seatDecomp 4 (bbsStep 2 paperExampleConfig) 4 = 0 := by
  have hd0 := seatDecomp_four_paperExampleConfig.1
  have hs2 : seatSlotPos 4 2 paperExampleConfig = ((20 : ℕ) : ℕ∞) := by
    rw [seatSlotPos_def, sInf_image_natCast_eq_coe_iff]; refine ⟨by decide, fun y hy ↦ ?_⟩
    simp only [Set.mem_ofPred_eq]
    have h19 : effectivePos 4 paperExampleConfig 19 = 1 := by decide
    have := effectivePos_mono_pos 4 paperExampleConfig (by omega : y ≤ 19); omega
  have hs3 : seatSlotPos 4 3 paperExampleConfig = ((21 : ℕ) : ℕ∞) := by
    rw [seatSlotPos_def, sInf_image_natCast_eq_coe_iff]; refine ⟨by decide, fun y hy ↦ ?_⟩
    simp only [Set.mem_ofPred_eq]
    have h20 : effectivePos 4 paperExampleConfig 20 = 2 := by decide
    have := effectivePos_mono_pos 4 paperExampleConfig (by omega : y ≤ 20); omega
  have hd2 : seatDecomp 4 paperExampleConfig 2 = 0 := by
    rw [seatDecomp_eq_seatMult_sub (by omega) .up hs2 hs3]; decide
  have hstep := fun i ↦ hasFiniteBalls_paperExampleConfig.seatDecomp_bbsStep 2 (k := 4) (by omega) i
  have hcs : capShift 4 2 = 2 := by
    rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, capShift_coe]; decide
  exact ⟨hd0, by have h0 := hstep 0; rw [hcs] at h0; simpa using h0,
    by have h2 := hstep 2; rw [hcs] at h2; simpa [hd0] using h2,
    by have h4 := hstep 4; rw [hcs] at h4; simpa [hd2] using h4⟩

/-- Positive and negative kept-site and `piStrip` witnesses on `paperExampleConfig`: site `1` is
dropped (`isKeptSite = false`), site `2` is kept (`piStrip paperExampleConfig 1 = true`), and site
`4` is the `2`-nd kept site with value `false` (`piStrip paperExampleConfig 2 = false`). -/
theorem piStrip_paperExampleConfig_witness :
    isKeptSite paperExampleConfig 1 = false ∧ isKeptSite paperExampleConfig 2 = true ∧
      piStrip paperExampleConfig 1 = true ∧ piStrip paperExampleConfig 2 = false := by
  have hk2 : isKeptSite paperExampleConfig 2 = true := by decide
  have hk4 : isKeptSite paperExampleConfig 4 = true := by decide
  have hξ1 : effectivePos 1 paperExampleConfig 1 = 0 := by decide
  have hξ3 : effectivePos 1 paperExampleConfig 3 = 1 := by decide
  have hp1 := (seatSlotPos_one_of_isKeptSite hk2).2
  have hp2 := (seatSlotPos_one_of_isKeptSite hk4).2
  rw [hξ1] at hp1; rw [hξ3] at hp2
  exact ⟨by decide, hk2, hp1.trans (by decide), hp2.trans (by decide)⟩


end Papers.arxiv_2301_00132
