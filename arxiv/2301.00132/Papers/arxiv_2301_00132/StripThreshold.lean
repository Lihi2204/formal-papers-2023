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

public import Papers.arxiv_2301_00132.StripCompression

/-!
# Threshold `k = 1` Linearization and `piStrip` Intertwining

Proves threshold `k = 1` slot-gap formulas, `piStrip` intertwining under `bbsStep (l + 1)`, and
base-case `k = 1` finite-capacity linearization.
-/

@[expose] public section

namespace Papers.arxiv_2301_00132

/-! ### 3. Threshold `k = 1` Linearization and `piStrip` Intertwining under `bbsStep (l + 1)` -/

/-- Carrier-load decomposition across `piStrip`: for every finite capacity `l : ℕ` and site `x`,
$W_{l+1}(\eta, x) = W_l(\pi(\eta), \xi_1(\eta, x)) + \eta_0(x)$. -/
theorem carrierLoad_succ_cap_eq_piStrip (l : ℕ) (η : BBSConfig) (x : ℕ) :
    carrierLoad ((l + 1 : ℕ) : ℕ∞) η x =
      carrierLoad (l : ℕ∞) (piStrip η) (effectivePos 1 η x) + (normEta η x).toNat := by
  have hbij : ∑ k ∈ Finset.Icc 1 l, seatLoad k (piStrip η) (effectivePos 1 η x) =
      ∑ j ∈ Finset.Icc 2 (l + 1), seatLoad j η x := by
    rw [← sum_Icc_succ_shift l (fun j ↦ seatLoad j η x)]
    exact Finset.sum_congr rfl fun k hk ↦ seatLoad_piStrip_effectivePos (Finset.mem_Icc.mp hk).1 η x
  have hunion : Finset.Icc 1 (l + 1) = insert 1 (Finset.Icc 2 (l + 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [carrierLoad_coe_eq_sum_seatLoad, carrierLoad_coe_eq_sum_seatLoad, hbij, hunion,
    Finset.sum_insert (by simp), seatLoad_one_eq_normEta]; omega

private lemma carrierLoad_succ_cap_bounds (l : ℕ) (η : BBSConfig) (x : ℕ) :
    (normEta η x = false → carrierLoad ((l + 1 : ℕ) : ℕ∞) η x ≤ l) ∧
      (normEta η x = true → 1 ≤ carrierLoad ((l + 1 : ℕ) : ℕ∞) η x) := by
  have hdecomp := carrierLoad_succ_cap_eq_piStrip l η x
  have hbd := carrierLoad_coe_le l (piStrip η) (effectivePos 1 η x)
  exact ⟨fun h0 ↦ by rw [h0, Bool.toNat_false, add_zero] at hdecomp; omega,
    fun h1 ↦ by rw [h1, Bool.toNat_true] at hdecomp; omega⟩

private lemma carrierLoad_of_normEta_eq_bbsStep {l : ℕ} (η : BBSConfig) (x : ℕ)
    (heq : normEta η x = bbsStep ((l + 1 : ℕ) : ℕ∞) η x) :
    (normEta η x = false → carrierLoad ((l + 1 : ℕ) : ℕ∞) η x = 0) ∧
      (normEta η x = true → carrierLoad ((l + 1 : ℕ) : ℕ∞) η x = l + 1) := by
  cases x with
  | zero => simp
  | succ y =>
    simp only [normEta_succ] at heq ⊢; rw [bbsStep_succ] at heq
    have hbd := carrierLoad_coe_le (l + 1) η y
    refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
    · rw [h0] at heq; simp only [Bool.false_eq_true, ↓reduceIte] at heq
      have := decide_eq_false_iff_not.mp heq.symm
      rw [carrierLoad_succ, h0, show carrierLoad ((l + 1 : ℕ) : ℕ∞) η y = 0 by omega]; simp
    · rw [h1] at heq; simp only [↓reduceIte] at heq
      have := ENat.natCast_le_natCast.mp (of_decide_eq_true heq.symm)
      rw [carrierLoad_succ, h1, show carrierLoad ((l + 1 : ℕ) : ℕ∞) η y = l + 1 by omega]; simp

private lemma bbsStep_succ_cap_eq_false_of_load_zero {l : ℕ} (hl : 1 ≤ l) (η : BBSConfig) {x : ℕ}
    (hw : carrierLoad ((l + 1 : ℕ) : ℕ∞) η x = 0) :
    bbsStep ((l + 1 : ℕ) : ℕ∞) η (x + 1) = false := by
  rw [bbsStep_succ, hw]
  have hnotle : ¬ (((l + 1 : ℕ) : ℕ∞) ≤ ((0 : ℕ) : ℕ∞)) := by rw [ENat.natCast_le_natCast]; omega
  cases η (x + 1) <;> simp only [↓reduceIte, Bool.false_eq_true, lt_self_iff_false, decide_false,
    decide_eq_false hnotle]

private lemma bbsStep_succ_cap_eq_true_of_load_full (l : ℕ) (η : BBSConfig) {x : ℕ}
    (hw : carrierLoad ((l + 1 : ℕ) : ℕ∞) η x = l + 1) :
    bbsStep ((l + 1 : ℕ) : ℕ∞) η (x + 1) = true := by
  rw [bbsStep_succ, hw]; have hpos : 0 < l + 1 := by omega
  cases η (x + 1) <;> simp only [↓reduceIte, Bool.false_eq_true, le_refl, decide_true,
    decide_eq_true hpos]

private lemma bbsStep_succ_cap_true_of_le {l x : ℕ} {η : BBSConfig}
    (hle : carrierLoad ((l + 1 : ℕ) : ℕ∞) η x ≤ l) (h1 : η (x + 1) = true) :
    bbsStep ((l + 1 : ℕ) : ℕ∞) η (x + 1) = false := by
  have hnotle : ¬ (((l + 1 : ℕ) : ℕ∞) ≤ (carrierLoad ((l + 1 : ℕ) : ℕ∞) η x : ℕ∞)) := by
    rw [ENat.natCast_le_natCast]; omega
  rw [bbsStep_succ, h1]; simp only [↓reduceIte, decide_eq_false hnotle]

private lemma bbsStep_succ_cap_false_of_pos {l x : ℕ} {η : BBSConfig}
    (hpos : 0 < carrierLoad ((l + 1 : ℕ) : ℕ∞) η x) (h1 : η (x + 1) = false) :
    bbsStep ((l + 1 : ℕ) : ℕ∞) η (x + 1) = true := by
  rw [bbsStep_succ, h1]; simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true hpos]

private lemma carrierLoad_succ_cap_true_of_le {l x : ℕ} {η : BBSConfig}
    (hle : carrierLoad ((l + 1 : ℕ) : ℕ∞) η x ≤ l) (h1 : η (x + 1) = true) :
    carrierLoad ((l + 1 : ℕ) : ℕ∞) η (x + 1) = carrierLoad ((l + 1 : ℕ) : ℕ∞) η x + 1 := by
  have hlt : (carrierLoad ((l + 1 : ℕ) : ℕ∞) η x : ℕ∞) < ((l + 1 : ℕ) : ℕ∞) := by
    rw [ENat.natCast_lt_natCast]; omega
  rw [carrierLoad_succ, h1]; simp only [↓reduceIte, hlt]

private lemma carrierLoad_succ_cap_false {l x : ℕ} {η : BBSConfig} (h1 : η (x + 1) = false) :
    carrierLoad ((l + 1 : ℕ) : ℕ∞) η (x + 1) =
      carrierLoad ((l + 1 : ℕ) : ℕ∞) η x - min 1 (carrierLoad ((l + 1 : ℕ) : ℕ∞) η x) := by
  rw [carrierLoad_succ, h1]; simp only [Bool.false_eq_true, ↓reduceIte]

/-- Exact spatial transducer identity at threshold `k = 1` for capacity `l + 1 ≥ 2`:
$(T_{l+1}\xi)_1(x) = \xi_1(x) + \mathbf{1}_{\eta_0(x) \ne (T_{l+1}\eta)(x)}$. -/
theorem effectivePos_one_bbsStep_succ {l : ℕ} (hl : 1 ≤ l) (η : BBSConfig) (x : ℕ) :
    effectivePos 1 (bbsStep ((l + 1 : ℕ) : ℕ∞) η) x =
      effectivePos 1 η x + if normEta η x = bbsStep ((l + 1 : ℕ) : ℕ∞) η x then 0 else 1 := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [effectivePos_one_succ _ x, effectivePos_one_succ η x, isKeptSite_succ_eq_decide,
      isKeptSite_succ_eq_decide, normEta_bbsStep, normEta_succ, ih]
    have hbounds := carrierLoad_succ_cap_bounds l η x
    cases h0 : normEta η x <;> cases h1 : η (x + 1)
    · by_cases ht0 : bbsStep ((l + 1 : ℕ) : ℕ∞) η x = false
      · rw [bbsStep_succ_cap_eq_false_of_load_zero hl η
          ((carrierLoad_of_normEta_eq_bbsStep η x (h0.trans ht0.symm)).1 h0), ht0]; simp
      · rw [Bool.eq_true_of_not_eq_false ht0]; cases bbsStep ((l + 1 : ℕ) : ℕ∞) η (x + 1) <;> simp
    · rw [bbsStep_succ_cap_true_of_le (hbounds.1 h0) h1]
      cases bbsStep ((l + 1 : ℕ) : ℕ∞) η x <;> simp
    · have := hbounds.2 h0; rw [bbsStep_succ_cap_false_of_pos (by omega) h1]
      cases bbsStep ((l + 1 : ℕ) : ℕ∞) η x <;> simp
    · by_cases ht0 : bbsStep ((l + 1 : ℕ) : ℕ∞) η x = true
      · rw [bbsStep_succ_cap_eq_true_of_load_full l η
          ((carrierLoad_of_normEta_eq_bbsStep η x (h0.trans ht0.symm)).2 h0), ht0]; simp
      · rw [Bool.eq_false_iff.mpr ht0]; cases bbsStep ((l + 1 : ℕ) : ℕ∞) η (x + 1) <;> simp

/-- Exact slot-position transition at threshold `k = 1` under `bbsStep (l + 1)` ($l \ge 1$):
if $s_1(\eta, m) = x < \infty$, then
$s_1(T_{l+1}\eta, m + 1) = x + \mathbf{1}_{\eta_0(x) = (T_{l+1}\eta)(x)}$. -/
theorem seatSlotPos_one_succ_bbsStep_succ {l m x : ℕ} {η : BBSConfig} (hl : 1 ≤ l)
    (hslot : seatSlotPos 1 m η = (x : ℕ∞)) :
    seatSlotPos 1 (m + 1) (bbsStep ((l + 1 : ℕ) : ℕ∞) η) =
      ((x + if normEta η x = bbsStep ((l + 1 : ℕ) : ℕ∞) η x then 1 else 0 : ℕ) : ℕ∞) := by
  obtain ⟨hx_eq, hmin⟩ := sInf_image_natCast_eq_coe_iff.mp (seatSlotPos_def 1 m η ▸ hslot)
  change effectivePos 1 η x = m at hx_eq
  have hlt_x : ∀ y < x, effectivePos 1 (bbsStep ((l + 1 : ℕ) : ℕ∞) η) y < m + 1 := fun y hy ↦ by
    have hy_ne : effectivePos 1 η y ≠ m := hmin y hy
    have := hx_eq ▸ effectivePos_mono_pos 1 η (le_of_lt hy)
    have hT := effectivePos_one_bbsStep_succ hl η y; split_ifs at hT <;> omega
  rw [seatSlotPos_def, sInf_image_natCast_eq_coe_iff]
  by_cases heq : normEta η x = bbsStep ((l + 1 : ℕ) : ℕ∞) η x
  · simp only [heq, ↓reduceIte]; refine ⟨?_, fun y hy ↦ ?_⟩
    · simp only [Set.mem_ofPred_eq]
      rw [effectivePos_one_bbsStep_succ hl η (x + 1), effectivePos_one_succ,
        isKeptSite_succ_eq_decide, normEta_succ]
      cases h0 : normEta η x
      · rw [bbsStep_succ_cap_eq_false_of_load_zero hl η
          ((carrierLoad_of_normEta_eq_bbsStep η x heq).1 h0), hx_eq]; cases η (x + 1) <;> simp
      · rw [bbsStep_succ_cap_eq_true_of_load_full l η
          ((carrierLoad_of_normEta_eq_bbsStep η x heq).2 h0), hx_eq]; cases η (x + 1) <;> simp
    · simp only [Set.mem_ofPred_eq]; rcases lt_or_eq_of_le (by omega : y ≤ x) with hlt | rfl
      · have := hlt_x y hlt; omega
      · rw [effectivePos_one_bbsStep_succ hl η y, hx_eq, heq]; simp
  · simp only [heq, ↓reduceIte, add_zero]; refine ⟨?_, fun y hy ↦ ?_⟩
    · simp only [Set.mem_ofPred_eq]; rw [effectivePos_one_bbsStep_succ hl η x, hx_eq]
      simp only [heq, ↓reduceIte]
    · simp only [Set.mem_ofPred_eq]; have := hlt_x y hy; omega

/-- Kept-site intertwining between `piStrip` and capacity-`l + 1` BBS evolution at site `1`:
for $l \ge 1$, $\pi(T_{l+1}\eta)(1) = \mathrm{false} = R(T_l(\pi(\eta)))(1)$. -/
theorem piStrip_bbsStep_succ_one {l : ℕ} (hl : 1 ≤ l) (η : BBSConfig) :
    piStrip (bbsStep ((l + 1 : ℕ) : ℕ∞) η) 1 =
      (bbsStep (l : ℕ∞) (piStrip η)).rightShift 1 := by
  have hs1 := seatSlotPos_one_succ_bbsStep_succ (m := 0) (x := 0) hl (seatSlotPos_zero_right 1 η)
  simp only [normEta_zero, bbsStep_zero, ↓reduceIte, zero_add] at hs1
  rw [(piStrip_of_seatSlotPos le_rfl hs1).1,
    bbsStep_succ_cap_eq_false_of_load_zero hl η (carrierLoad_zero _ η), BBSConfig.rightShift_one]

/-- Kept-site intertwining between `piStrip` and capacity-`l + 1` BBS evolution ($l \ge 1$):
whenever $s_1(\eta, m + 1) < \infty$,
$\pi(T_{l+1}\eta)(m + 2) = R(T_l(\pi(\eta)))(m + 2) = (T_l(\pi(\eta)))(m + 1)$. -/
theorem piStrip_bbsStep_succ_eq_rightShift {l m x : ℕ} {η : BBSConfig} (hl : 1 ≤ l)
    (hslot : seatSlotPos 1 (m + 1) η = (x : ℕ∞)) :
    piStrip (bbsStep ((l + 1 : ℕ) : ℕ∞) η) (m + 2) =
      (bbsStep (l : ℕ∞) (piStrip η)).rightShift (m + 2) := by
  obtain ⟨hpi_η, hx1, hkept_x, hξ_prev⟩ := piStrip_of_seatSlotPos (by omega) hslot
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le' hx1; simp only [Nat.add_sub_cancel] at hξ_prev
  have hrep := of_decide_eq_true ((isKeptSite_succ_eq_decide η y).symm.trans hkept_x)
  have hW := carrierLoad_succ_cap_eq_piStrip l η y; rw [hξ_prev, ← hrep] at hW
  have hsT := seatSlotPos_one_succ_bbsStep_succ hl hslot
  rw [(piStrip_of_seatSlotPos (by omega : 1 ≤ m + 2) hsT).1, normEta_succ,
    BBSConfig.rightShift_add_two, bbsStep_succ (l : ℕ∞), hpi_η]
  set W' := carrierLoad (l : ℕ∞) (piStrip η) m
  cases hx_val : η (y + 1)
  · simp only [hx_val, Bool.toNat_false, add_zero] at hW ⊢
    have hTy : bbsStep ((l + 1 : ℕ) : ℕ∞) η (y + 1) = decide (0 < W') := by
      rw [bbsStep_succ, hx_val, hW]; rfl
    by_cases hpos : 0 < W'
    · have hTy1 : bbsStep ((l + 1 : ℕ) : ℕ∞) η (y + 1) = true := by rw [hTy, decide_eq_true hpos]
      rw [hTy1]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero, hTy1, decide_eq_true hpos]
    · have hW'0 : W' = 0 := by omega
      have hTy0 : bbsStep ((l + 1 : ℕ) : ℕ∞) η (y + 1) = false := by rw [hTy, hW'0]; rfl
      have hw_next : carrierLoad ((l + 1 : ℕ) : ℕ∞) η (y + 1) = 0 := by
        rw [carrierLoad_succ_cap_false hx_val, hW, hW'0]; simp
      have ht_next := bbsStep_succ_cap_eq_false_of_load_zero hl η hw_next
      rw [hTy0]
      simp only [↓reduceIte, Bool.false_eq_true, ht_next, hW'0, lt_self_iff_false, decide_false]
  · simp only [hx_val, Bool.toNat_true] at hW ⊢
    have hTy : bbsStep ((l + 1 : ℕ) : ℕ∞) η (y + 1) = decide ((l : ℕ∞) ≤ (W' : ℕ∞)) := by
      rw [bbsStep_succ, hx_val, hW]; simp only [↓reduceIte, ENat.natCast_le_natCast]
      exact decide_eq_decide.mpr (by omega)
    by_cases hle : (l : ℕ∞) ≤ (W' : ℕ∞)
    · have hW'l : W' = l := by
        rw [ENat.natCast_le_natCast] at hle; have := carrierLoad_coe_le l (piStrip η) m; omega
      have hTy1 : bbsStep ((l + 1 : ℕ) : ℕ∞) η (y + 1) = true := by rw [hTy, decide_eq_true hle]
      have hw_next : carrierLoad ((l + 1 : ℕ) : ℕ∞) η (y + 1) = l + 1 := by
        rw [carrierLoad_succ, hx_val, hW, hW'l]; simp
      rw [hTy1]; simp only [↓reduceIte, bbsStep_succ_cap_eq_true_of_load_full l η hw_next,
        decide_eq_true hle]
    · have hTy0 : bbsStep ((l + 1 : ℕ) : ℕ∞) η (y + 1) = false := by rw [hTy, decide_eq_false hle]
      rw [hTy0]; simp only [Bool.true_eq_false, ↓reduceIte, add_zero, hTy0, decide_eq_false hle]

private lemma normEta_add_of_between_slots {j x₁ x₂ : ℕ} {g : BBSConfig}
    (h₁ : seatSlotPos 1 j g = (x₁ : ℕ∞)) (h₂ : seatSlotPos 1 (j + 1) g = (x₂ : ℕ∞)) :
    ∀ t ≤ x₂ - x₁ - 1,
      normEta g (x₁ + t) = if t % 2 = 0 then normEta g x₁ else !normEta g x₁ := by
  have hx12 : x₁ < x₂ := by
    have hlt := seatSlotPos_strictMono_of_lt_top (Nat.lt_succ_self j) (h₂ ▸ ENat.natCast_lt_top x₂)
    rwa [h₁, h₂, ENat.natCast_lt_natCast] at hlt
  intro t; induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    have hξ : ∀ d ≤ 1, effectivePos 1 g (x₁ + t + d) = j := fun d hd ↦ by
      rw [effectivePos_eq_iff_seatSlotPos, h₁, h₂, ENat.natCast_le_natCast,
        ENat.natCast_lt_natCast]; omega
    have hstep := effectivePos_one_succ g (x₁ + t)
    rw [show x₁ + t = x₁ + t + 0 by omega, hξ 0 (by omega),
      show x₁ + t + 0 + 1 = x₁ + t + 1 by omega, hξ 1 le_rfl] at hstep
    have hnotkept : isKeptSite g (x₁ + t + 1) = false := by
      cases hk : isKeptSite g (x₁ + t + 1) <;> [rfl; (rw [hk, Bool.toNat_true] at hstep; omega)]
    rw [isKeptSite_succ_eq_decide, decide_eq_false_iff_not] at hnotkept
    have hflip : g (x₁ + t + 1) = !normEta g (x₁ + t) := by
      cases hg : g (x₁ + t + 1) <;> cases hn : normEta g (x₁ + t) <;>
        [exact absurd (hg.trans hn.symm) hnotkept; rfl; rfl;
          exact absurd (hg.trans hn.symm) hnotkept]
    rw [Nat.add_succ, normEta_succ, hflip, ih (by omega)]
    by_cases heven : t % 2 = 0 <;>
      [simp [heven, show (t + 1) % 2 ≠ 0 by omega]; simp [heven, show (t + 1) % 2 = 0 by omega]]

/-- Explicit slot-gap formula at threshold `k = 1`: whenever $s_1(\eta, j) = x_1$ and
$s_1(\eta, j + 1) = x_2$, $\zeta_1(\eta, j) = (x_2 - x_1 - 1) / 2$. -/
theorem seatDecomp_one_eq_div {j x₁ x₂ : ℕ} {g : BBSConfig}
    (h₁ : seatSlotPos 1 j g = (x₁ : ℕ∞)) (h₂ : seatSlotPos 1 (j + 1) g = (x₂ : ℕ∞)) :
    seatDecomp 1 g j = (x₂ - x₁ - 1) / 2 := by
  have hx12 : x₁ < x₂ := by
    have hlt := seatSlotPos_strictMono_of_lt_top (Nat.lt_succ_self j) (h₂ ▸ ENat.natCast_lt_top x₂)
    rwa [h₁, h₂, ENat.natCast_lt_natCast] at hlt
  have hrep_up := seatDecomp_eq_card_sub_card le_rfl .up h₁ h₂
  have hrep_dn := seatDecomp_eq_card_sub_card le_rfl .down h₁ h₂
  have hcard1 : ∀ σ : SeatPolarity,
      ({y : ℕ | isSeat 1 σ g y = true ∧ effectivePos 1 g y = j}.ncard : ℤ) =
        ∑ y ∈ Finset.Icc (x₁ + 1) (x₂ - 1), ((isSeat 1 σ g y).toNat : ℤ) := fun σ ↦ by
    have hset : {y : ℕ | isSeat 1 σ g y = true ∧ effectivePos 1 g y = j} =
        ↑((Finset.Icc (x₁ + 1) (x₂ - 1)).filter (fun y ↦ isSeat 1 σ g y = true)) := by
      ext y; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨fun ⟨hs, hξ⟩ ↦ ?_, fun ⟨⟨hy1, hy2⟩, hs⟩ ↦ ⟨hs, ?_⟩⟩
      · obtain ⟨hy_ge, hy_lt⟩ := effectivePos_eq_iff_seatSlotPos.mp hξ
        rw [h₁, ENat.natCast_le_natCast] at hy_ge; rw [h₂, ENat.natCast_lt_natCast] at hy_lt
        have hy_ne : y ≠ x₁ := by
          rintro rfl; rcases Nat.eq_zero_or_pos j with rfl | hj1
          · obtain rfl : y = 0 := ENat.natCast_inj.mp (h₁.symm.trans (seatSlotPos_zero_right 1 g))
            simp at hs
          · have hkept := (piStrip_of_seatSlotPos hj1 h₁).2.2.1; rw [isKeptSite_def] at hkept
            cases y with | zero => simp at hs | succ _ => cases σ <;> simp [hs] at hkept
        exact ⟨⟨by omega, by omega⟩, hs⟩
      · rw [effectivePos_eq_iff_seatSlotPos, h₁, h₂, ENat.natCast_le_natCast,
          ENat.natCast_lt_natCast]; omega
    rw [hset, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by cases isSeat 1 σ g y <;> simp
  have hsum1 : (∑ y ∈ Finset.Icc (x₁ + 1) (x₂ - 1), ((isSeat 1 .up g y).toNat : ℤ)) +
      (∑ y ∈ Finset.Icc (x₁ + 1) (x₂ - 1), ((isSeat 1 .down g y).toNat : ℤ)) =
        ((x₂ - x₁ - 1 : ℕ) : ℤ) := by
    rw [← Finset.sum_add_distrib]
    trans ∑ _y ∈ Finset.Icc (x₁ + 1) (x₂ - 1), (1 : ℤ)
    · refine Finset.sum_congr rfl fun y hy ↦ ?_
      rw [Finset.mem_Icc] at hy; obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ y)
      have hξ : ∀ d ≤ 1, effectivePos 1 g (z + d) = j := fun d hd ↦ by
        rw [effectivePos_eq_iff_seatSlotPos, h₁, h₂, ENat.natCast_le_natCast,
          ENat.natCast_lt_natCast]; omega
      have hstep := effectivePos_one_succ g z
      rw [show z = z + 0 by omega, hξ 0 (by omega), show z + 0 + 1 = z + 1 by omega,
        hξ 1 le_rfl] at hstep
      have := isSeat_one_add_toNat_eq_sub_isKeptSite g z; omega
    · simp; omega
  obtain ⟨hpi₂, hx₂1, hkept₂, hξ_x₂m1⟩ := piStrip_of_seatSlotPos (by omega : 1 ≤ j + 1) h₂
  have hcard2 : ∀ σ : SeatPolarity,
      ({y : ℕ | isSeat 2 σ g y = true ∧ effectivePos 1 g y = j + 1}.ncard : ℤ) =
        ((isSeat 2 σ g x₂).toNat : ℤ) := fun σ ↦ by
    have hsub : {y : ℕ | isSeat 2 σ g y = true ∧ effectivePos 1 g y = j + 1} =
        if isSeat 2 σ g x₂ = true then {x₂} else ∅ := by
      ext y; simp only [Set.mem_ofPred_eq]; refine ⟨fun ⟨hs, hξ⟩ ↦ ?_, ?_⟩
      · have hy1 : 1 ≤ y := by cases y with | zero => simp at hs | succ _ => omega
        obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le' hy1
        have hk : isKeptSite g (z + 1) = true := by
          cases hkz : isKeptSite g (z + 1)
          · exact absurd ((isSeat_succ_eq_false_of_not_isKeptSite le_rfl σ hkz).symm.trans hs)
              Bool.false_ne_true
          · rfl
        have hstep := effectivePos_one_succ g z; rw [hk, Bool.toNat_true, hξ] at hstep
        have hz_lt := (effectivePos_eq_iff_seatSlotPos.mp (by omega : effectivePos 1 g z = j)).2
        have hy_ge := (effectivePos_eq_iff_seatSlotPos.mp hξ).1
        rw [h₂, ENat.natCast_lt_natCast] at hz_lt; rw [h₂, ENat.natCast_le_natCast] at hy_ge
        obtain rfl : z + 1 = x₂ := by omega
        simp [hs]
      · split_ifs with hs₂
        · intro hy; rw [Set.mem_singleton_iff] at hy; subst hy
          exact ⟨hs₂, effectivePos_seatSlotPos h₂⟩
        · simp
    rw [hsub]; split_ifs with hs₂ <;> simp [hs₂]
  obtain ⟨z₂, rfl⟩ := Nat.exists_eq_add_of_le' hx₂1; simp only [Nat.add_sub_cancel] at hξ_x₂m1
  have hs2_eq : ∀ σ, isSeat 2 σ g (z₂ + 1) = isSeat 1 σ (piStrip g) (j + 1) := fun σ ↦
    hξ_x₂m1 ▸ (isSeat_piStrip_of_isKeptSite (k := 1) le_rfl σ hkept₂).symm
  have hpi₁ : normEta (piStrip g) j = normEta g x₁ := by
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · obtain rfl : x₁ = 0 := ENat.natCast_inj.mp (h₁.symm.trans (seatSlotPos_zero_right 1 g)); simp
    · obtain ⟨hp, hx₁_pos, _, _⟩ := piStrip_of_seatSlotPos hj1 h₁
      rw [normEta_of_pos _ hj1, hp, normEta_of_pos _ hx₁_pos]
  have hsum2 : ((isSeat 2 .up g (z₂ + 1)).toNat : ℤ) + ((isSeat 2 .down g (z₂ + 1)).toNat : ℤ) =
      (((z₂ + 1 - x₁ - 1) % 2 : ℕ) : ℤ) := by
    rw [hs2_eq .up, hs2_eq .down]
    have hkept_pi := isKeptSite_succ_eq_decide (piStrip g) j; rw [hpi₂, hpi₁] at hkept_pi
    have halt := normEta_add_of_between_slots h₁ h₂ (z₂ + 1 - x₁ - 1) le_rfl
    rw [show x₁ + (z₂ + 1 - x₁ - 1) = z₂ by omega] at halt
    rw [of_decide_eq_true ((isKeptSite_succ_eq_decide g z₂).symm.trans hkept₂), halt] at hkept_pi
    have hsum_nat := isSeat_one_add_toNat_eq_sub_isKeptSite (piStrip g) j
    have hcast : ((isSeat 1 .up (piStrip g) (j + 1)).toNat : ℤ) +
        ((isSeat 1 .down (piStrip g) (j + 1)).toNat : ℤ) =
        (((isSeat 1 .up (piStrip g) (j + 1)).toNat +
          (isSeat 1 .down (piStrip g) (j + 1)).toNat : ℕ) : ℤ) := by push_cast; rfl
    rw [hcast, hsum_nat, hkept_pi]
    by_cases heven : (z₂ + 1 - x₁ - 1) % 2 = 0
    · simp [heven]
    · cases normEta g x₁ <;> simp [show (z₂ + 1 - x₁ - 1) % 2 = 1 by omega]
  rw [hcard1 .up, hcard2 .up] at hrep_up; rw [hcard1 .down, hcard2 .down] at hrep_dn; omega

private lemma carrierLoad_alternating_between_slots {l j x₁ x₂ : ℕ} {η : BBSConfig}
    (hl : 1 ≤ l) (h₁ : seatSlotPos 1 j η = (x₁ : ℕ∞)) (h₂ : seatSlotPos 1 (j + 1) η = (x₂ : ℕ∞)) :
    (normEta η x₁ = false → carrierLoad ((l + 1 : ℕ) : ℕ∞) η x₁ < l ∧
        ∀ m, 2 * m ≤ x₂ - x₁ - 1 →
          carrierLoad ((l + 1 : ℕ) : ℕ∞) η (x₁ + 2 * m) = carrierLoad ((l + 1 : ℕ) : ℕ∞) η x₁ ∧
          (2 * m + 1 ≤ x₂ - x₁ - 1 → carrierLoad ((l + 1 : ℕ) : ℕ∞) η (x₁ + (2 * m + 1)) =
            carrierLoad ((l + 1 : ℕ) : ℕ∞) η x₁ + 1)) ∧
      (normEta η x₁ = true → 2 ≤ carrierLoad ((l + 1 : ℕ) : ℕ∞) η x₁ ∧
        ∀ m, 2 * m ≤ x₂ - x₁ - 1 →
          carrierLoad ((l + 1 : ℕ) : ℕ∞) η (x₁ + 2 * m) = carrierLoad ((l + 1 : ℕ) : ℕ∞) η x₁ ∧
          (2 * m + 1 ≤ x₂ - x₁ - 1 → carrierLoad ((l + 1 : ℕ) : ℕ∞) η (x₁ + (2 * m + 1)) =
            carrierLoad ((l + 1 : ℕ) : ℕ∞) η x₁ - 1)) := by
  have halt := normEta_add_of_between_slots h₁ h₂
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
  · have hw₀_lt : carrierLoad ((l + 1 : ℕ) : ℕ∞) η x₁ < l := by
      rcases Nat.eq_zero_or_pos j with rfl | hj1
      · obtain rfl : x₁ = 0 := ENat.natCast_inj.mp (h₁.symm.trans (seatSlotPos_zero_right 1 η))
        rw [carrierLoad_zero]; omega
      · obtain ⟨_, hx₁1, hkept₁, _⟩ := piStrip_of_seatSlotPos hj1 h₁
        obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le' hx₁1
        have hrep := of_decide_eq_true ((isKeptSite_succ_eq_decide η z).symm.trans hkept₁)
        simp only [normEta_succ] at h0; rw [h0] at hrep
        cases z with
        | zero => rw [carrierLoad_succ_cap_false h0, carrierLoad_zero]; omega
        | succ u =>
          simp only [normEta_succ] at hrep; have := carrierLoad_coe_le (l + 1) η u
          rw [carrierLoad_succ_cap_false h0, carrierLoad_succ_cap_false hrep.symm]; omega
    refine ⟨hw₀_lt, fun m ↦ ?_⟩; induction m with
    | zero =>
      intro _; refine ⟨by rw [Nat.mul_zero, add_zero], fun hodd ↦ ?_⟩
      have heta1 := halt 1 hodd
      simp only [Nat.one_mod, one_ne_zero, ↓reduceIte, h0, Bool.not_false, normEta_succ] at heta1
      rw [Nat.add_succ, Nat.add_zero, carrierLoad_succ_cap_true_of_le (by omega) heta1]
    | succ m ih =>
      intro hm; have hw_odd := (ih (by omega)).2 (by omega); have heta_even := halt (2 * m + 2) hm
      rw [show x₁ + (2 * m + 2) = (x₁ + (2 * m + 1)) + 1 by omega, normEta_succ,
        show (2 * m + 2) % 2 = 0 by omega] at heta_even; simp only [↓reduceIte, h0] at heta_even
      have hw_even : carrierLoad ((l + 1 : ℕ) : ℕ∞) η (x₁ + 2 * (m + 1)) =
          carrierLoad ((l + 1 : ℕ) : ℕ∞) η x₁ := by
        rw [show x₁ + 2 * (m + 1) = (x₁ + (2 * m + 1)) + 1 by omega,
          carrierLoad_succ_cap_false heta_even, hw_odd]; omega
      refine ⟨hw_even, fun hodd' ↦ ?_⟩; have heta_odd := halt (2 * (m + 1) + 1) hodd'
      have hidx_odd : x₁ + (2 * (m + 1) + 1) = (x₁ + 2 * (m + 1)) + 1 := by omega
      have hmod_odd : (2 * (m + 1) + 1) % 2 ≠ 0 := by omega
      rw [hidx_odd, normEta_succ] at heta_odd
      simp only [hmod_odd, ↓reduceIte, h0, Bool.not_false] at heta_odd
      rw [hidx_odd, carrierLoad_succ_cap_true_of_le (by omega) heta_odd, hw_even]
  · have hw₀_ge : 2 ≤ carrierLoad ((l + 1 : ℕ) : ℕ∞) η x₁ := by
      rcases Nat.eq_zero_or_pos j with rfl | hj1
      · obtain rfl : x₁ = 0 := ENat.natCast_inj.mp (h₁.symm.trans (seatSlotPos_zero_right 1 η))
        simp at h1
      · obtain ⟨_, hx₁1, hkept₁, _⟩ := piStrip_of_seatSlotPos hj1 h₁
        obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le' hx₁1
        have hrep := of_decide_eq_true ((isKeptSite_succ_eq_decide η z).symm.trans hkept₁)
        simp only [normEta_succ] at h1; rw [h1] at hrep; cases z with
        | zero => simp at hrep
        | succ u =>
          simp only [normEta_succ] at hrep
          have := (carrierLoad_succ_cap_bounds l η (u + 1)).2 (by simpa using hrep.symm)
          rw [carrierLoad_succ, h1]; simp only [↓reduceIte, ENat.natCast_lt_natCast]
          split_ifs <;> omega
    have hw₀_le : carrierLoad ((l + 1 : ℕ) : ℕ∞) η x₁ ≤ l + 1 := carrierLoad_coe_le (l + 1) η x₁
    refine ⟨hw₀_ge, fun m ↦ ?_⟩; induction m with
    | zero =>
      intro _; refine ⟨by rw [Nat.mul_zero, add_zero], fun hodd ↦ ?_⟩
      have heta1 := halt 1 hodd
      simp only [Nat.one_mod, one_ne_zero, ↓reduceIte, h1, Bool.not_true, normEta_succ] at heta1
      rw [show x₁ + (2 * 0 + 1) = x₁ + 1 by omega, carrierLoad_succ_cap_false (l := l) heta1]; omega
    | succ m ih =>
      intro hm; have hw_odd := (ih (by omega)).2 (by omega); have heta_even := halt (2 * m + 2) hm
      rw [show x₁ + (2 * m + 2) = (x₁ + (2 * m + 1)) + 1 by omega, normEta_succ,
        show (2 * m + 2) % 2 = 0 by omega] at heta_even; simp only [↓reduceIte, h1] at heta_even
      have hw_even : carrierLoad ((l + 1 : ℕ) : ℕ∞) η (x₁ + 2 * (m + 1)) =
          carrierLoad ((l + 1 : ℕ) : ℕ∞) η x₁ := by
        have hle_odd : carrierLoad ((l + 1 : ℕ) : ℕ∞) η (x₁ + (2 * m + 1)) ≤ l := by
          rw [hw_odd]; omega
        rw [show x₁ + 2 * (m + 1) = (x₁ + (2 * m + 1)) + 1 by omega,
          carrierLoad_succ_cap_true_of_le hle_odd heta_even, hw_odd]; omega
      refine ⟨hw_even, fun hodd' ↦ ?_⟩; have heta_odd := halt (2 * (m + 1) + 1) hodd'
      have hidx_odd : x₁ + (2 * (m + 1) + 1) = (x₁ + 2 * (m + 1)) + 1 := by omega
      have hmod_odd : (2 * (m + 1) + 1) % 2 ≠ 0 := by omega
      rw [hidx_odd, normEta_succ] at heta_odd
      simp only [hmod_odd, ↓reduceIte, h1, Bool.not_true] at heta_odd
      rw [hidx_odd, carrierLoad_succ_cap_false (l := l) heta_odd, hw_even]; omega

/-- Threshold `k = 1` seat linearization under `bbsStep (l + 1)` ($l \ge 1$):
if $\{x : \xi_1(\eta, x) = i\}$ is nonempty and finite, then
$(T_{l+1}\zeta)_1(0) = 0$ (for $i = 0$) and $(T_{l+1}\zeta)_1(j + 1) = \zeta_1(\eta, j)$
(for $i = j + 1$). -/
theorem seatDecomp_one_bbsStep_succ {l i : ℕ} {η : BBSConfig} (hl : 1 ≤ l)
    (h : {x : ℕ | effectivePos 1 η x = i}.Nonempty ∧ {x : ℕ | effectivePos 1 η x = i}.Finite) :
    seatDecomp 1 (bbsStep ((l + 1 : ℕ) : ℕ∞) η) i =
      if 1 ≤ i then seatDecomp 1 η (i - 1) else 0 := by
  cases i with
  | zero =>
    have hs1 := seatSlotPos_one_succ_bbsStep_succ (m := 0) (x := 0) hl (seatSlotPos_zero_right 1 η)
    simp only [normEta_zero, bbsStep_zero, ↓reduceIte, zero_add] at hs1
    rw [seatDecomp_one_eq_div (seatSlotPos_zero_right 1 _) hs1]; simp
  | succ j =>
    simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
    have hlt_j2 := nonempty_and_finite_effectivePos_iff_seatSlotPos_succ_lt_top.mp h
    have hlt_j1 := lt_of_le_of_lt (seatSlotPos_mono 1 (Nat.le_succ (j + 1)) η) hlt_j2
    have hlt_j := lt_of_le_of_lt (seatSlotPos_mono 1 (Nat.le_succ j) η) hlt_j1
    obtain ⟨x₁, hx₁⟩ := ENat.ne_top_iff_exists.mp hlt_j.ne
    obtain ⟨x₂, hx₂⟩ := ENat.ne_top_iff_exists.mp hlt_j1.ne
    rw [seatDecomp_one_eq_div (seatSlotPos_one_succ_bbsStep_succ hl hx₁.symm)
      (seatSlotPos_one_succ_bbsStep_succ hl hx₂.symm), seatDecomp_one_eq_div hx₁.symm hx₂.symm]
    have hx12 : x₁ < x₂ := by
      have hlt := seatSlotPos_strictMono_of_lt_top (Nat.lt_succ_self j)
        (hx₂.symm ▸ ENat.natCast_lt_top x₂)
      rwa [← hx₁, ← hx₂, ENat.natCast_lt_natCast] at hlt
    obtain ⟨_, hx₂1, hkept₂, _⟩ := piStrip_of_seatSlotPos (by omega : 1 ≤ j + 1) hx₂.symm
    obtain ⟨z₂, rfl⟩ := Nat.exists_eq_add_of_le' hx₂1
    have hrep₂ := of_decide_eq_true ((isKeptSite_succ_eq_decide η z₂).symm.trans hkept₂)
    have halt_end := normEta_add_of_between_slots hx₁.symm hx₂.symm (z₂ + 1 - x₁ - 1) le_rfl
    have hidx_end : x₁ + (z₂ + 1 - x₁ - 1) = z₂ := by omega
    rw [hidx_end] at halt_end
    have hosc := carrierLoad_alternating_between_slots hl hx₁.symm hx₂.symm
    set L := z₂ + 1 - x₁ - 1; cases h0 : normEta η x₁
    · obtain ⟨hw₀_lt, hstep_osc⟩ := hosc.1 h0; by_cases heven : L % 2 = 0
      · obtain ⟨q, hLq⟩ : ∃ q, L = 2 * q := ⟨L / 2, by omega⟩
        have hw_z₂ : carrierLoad ((l + 1 : ℕ) : ℕ∞) η z₂ = carrierLoad ((l + 1 : ℕ) : ℕ∞) η x₁ := by
          have := (hstep_osc q (by omega)).1; rwa [← hLq, hidx_end] at this
        have heta_x₂ : η (z₂ + 1) = false := by rw [hrep₂, halt_end]; simp [heven, h0]
        rw [normEta_succ, heta_x₂]; by_cases hd1 : false = bbsStep ((l + 1 : ℕ) : ℕ∞) η x₁
        · rw [bbsStep_succ_cap_eq_false_of_load_zero hl η
            (hw_z₂.trans ((carrierLoad_of_normEta_eq_bbsStep η x₁ (h0.trans hd1)).1 h0))]
          simp only [← hd1, ↓reduceIte]; omega
        · cases bbsStep ((l + 1 : ℕ) : ℕ∞) η (z₂ + 1) <;>
            simp only [hd1, ↓reduceIte, Bool.false_eq_true] <;> omega
      · obtain ⟨q, hLq⟩ : ∃ q, L = 2 * q + 1 := ⟨L / 2, by omega⟩
        have hw_z₂ : carrierLoad ((l + 1 : ℕ) : ℕ∞) η z₂ =
            carrierLoad ((l + 1 : ℕ) : ℕ∞) η x₁ + 1 := by
          have := (hstep_osc q (by omega)).2 (by omega); rwa [← hLq, hidx_end] at this
        have heta_x₂ : η (z₂ + 1) = true := by rw [hrep₂, halt_end]; simp [heven, h0]
        rw [normEta_succ, heta_x₂, bbsStep_succ_cap_true_of_le (l := l) (by omega) heta_x₂]
        simp only [Bool.true_eq_false, ↓reduceIte, add_zero]; split_ifs <;> omega
    · obtain ⟨hw₀_ge, hstep_osc⟩ := hosc.2 h0; by_cases heven : L % 2 = 0
      · obtain ⟨q, hLq⟩ : ∃ q, L = 2 * q := ⟨L / 2, by omega⟩
        have hw_z₂ : carrierLoad ((l + 1 : ℕ) : ℕ∞) η z₂ = carrierLoad ((l + 1 : ℕ) : ℕ∞) η x₁ := by
          have := (hstep_osc q (by omega)).1; rwa [← hLq, hidx_end] at this
        have heta_x₂ : η (z₂ + 1) = true := by rw [hrep₂, halt_end]; simp [heven, h0]
        rw [normEta_succ, heta_x₂]; by_cases hd1 : true = bbsStep ((l + 1 : ℕ) : ℕ∞) η x₁
        · rw [bbsStep_succ_cap_eq_true_of_load_full l η
            (hw_z₂.trans ((carrierLoad_of_normEta_eq_bbsStep η x₁ (h0.trans hd1)).2 h0))]
          simp only [← hd1, ↓reduceIte]; omega
        · cases bbsStep ((l + 1 : ℕ) : ℕ∞) η (z₂ + 1) <;>
            simp only [hd1, ↓reduceIte, Bool.true_eq_false] <;> omega
      · obtain ⟨q, hLq⟩ : ∃ q, L = 2 * q + 1 := ⟨L / 2, by omega⟩
        have hw_z₂ : carrierLoad ((l + 1 : ℕ) : ℕ∞) η z₂ =
            carrierLoad ((l + 1 : ℕ) : ℕ∞) η x₁ - 1 := by
          have := (hstep_osc q (by omega)).2 (by omega); rwa [← hLq, hidx_end] at this
        have heta_x₂ : η (z₂ + 1) = false := by rw [hrep₂, halt_end]; simp [heven, h0]
        rw [normEta_succ, heta_x₂, bbsStep_succ_cap_false_of_pos (l := l) (by omega) heta_x₂]
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; split_ifs <;> omega


end Papers.arxiv_2301_00132
