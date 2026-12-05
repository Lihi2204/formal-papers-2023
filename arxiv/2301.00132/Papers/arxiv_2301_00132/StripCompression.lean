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

public import Papers.arxiv_2301_00132.SeatLinearization

/-!
# Right-Shift, Capacity-0 Invariance, and `10`-Elimination (`piStrip`)

Establishes positive-site congruence, capacity-`0` invariance, right-shift shift formulas, and
the `10`-elimination map `piStrip` with its seat-index shift invariants.
-/

@[expose] public section

namespace Papers.arxiv_2301_00132

/-! ### 1. Positive-Site Congruence, Capacity-`0` Invariance, and Right-Shift (`ℓ = 1`) -/

private lemma sInf_image_natCast_eq_coe_iff' {S : Set ℕ} {x : ℕ} :
    sInf (Nat.cast '' S : Set ℕ∞) = (x : ℕ∞) ↔ x ∈ S ∧ ∀ y < x, y ∉ S := by
  classical
  refine ⟨fun hs ↦ ?_, fun ⟨hx, hmin⟩ ↦ ?_⟩
  · have hne : S.Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Set.image_empty, sInf_empty] at hs; exact ENat.natCast_ne_top x hs.symm
    have hm_eq : sInf (Nat.cast '' S : Set ℕ∞) = (Nat.find hne : ℕ∞) := by
      refine le_antisymm (sInf_le ⟨_, Nat.find_spec hne, rfl⟩) (le_sInf ?_)
      rintro _ ⟨y, hy, rfl⟩; exact ENat.natCast_le_natCast.mpr (Nat.find_min' hne hy)
    obtain rfl : Nat.find hne = x := ENat.natCast_inj.mp (hm_eq.symm.trans hs)
    exact ⟨Nat.find_spec hne, fun y hy ↦ Nat.find_min hne hy⟩
  · refine le_antisymm (sInf_le ⟨x, hx, rfl⟩) (le_sInf ?_)
    rintro _ ⟨y, hy, rfl⟩; rw [ENat.natCast_le_natCast]
    by_contra hlt; exact hmin y (by omega) hy

private lemma sInf_image_shift_succ {P Q : ℕ → Prop} (h0 : ¬ Q 0) (hiff : ∀ x, Q (x + 1) ↔ P x) :
    sInf (Nat.cast '' {y : ℕ | Q y} : Set ℕ∞) = sInf (Nat.cast '' {x : ℕ | P x} : Set ℕ∞) + 1 := by
  by_cases hlt : sInf (Nat.cast '' {x : ℕ | P x} : Set ℕ∞) < ⊤
  · obtain ⟨x, hx⟩ := ENat.ne_top_iff_exists.mp hlt.ne
    obtain ⟨hx_mem, hmin⟩ := sInf_image_natCast_eq_coe_iff'.mp hx.symm
    rw [← hx, ← ENat.natCast_one, ← Nat.cast_add, sInf_image_natCast_eq_coe_iff']
    refine ⟨(hiff x).mpr hx_mem, fun y hy ↦ ?_⟩
    cases y with | zero => exact h0 | succ z => exact fun hz ↦ hmin z (by omega) ((hiff z).mp hz)
  · have htop := top_unique (le_of_not_gt hlt); rw [htop, top_add]; by_contra hne
    obtain ⟨y, hy⟩ := ENat.ne_top_iff_exists.mp hne
    obtain ⟨hy_mem, _⟩ := sInf_image_natCast_eq_coe_iff'.mp hy.symm
    cases y with
    | zero => exact h0 hy_mem
    | succ x =>
      exact not_lt_of_ge (htop ▸ sInf_le ⟨x, (hiff x).mp hy_mem, rfl⟩) (ENat.natCast_lt_top x)

private lemma effectivePos_surj_on_Iic' {k y i : ℕ} {η : BBSConfig}
    (hi : i ≤ effectivePos k η y) : ∃ x ≤ y, effectivePos k η x = i := by
  induction y with
  | zero => simp only [effectivePos_zero_pos, Nat.le_zero] at hi; exact ⟨0, le_rfl, by simp [hi]⟩
  | succ y ih =>
    by_cases hle : i ≤ effectivePos k η y
    · obtain ⟨x, hxy, hx⟩ := ih hle; exact ⟨x, Nat.le_succ_of_le hxy, hx⟩
    · refine ⟨y + 1, le_rfl, ?_⟩; have := effectivePos_succ k η y; omega

/-- Prefix-invariant equality on positive sites preserves `matchingPoint`. -/
theorem matchingPoint_congr_pos {η₁ η₂ : BBSConfig} (h : ∀ y, 1 ≤ y → η₁ y = η₂ y) (k j : ℕ) :
    matchingPoint k j η₁ = matchingPoint k j η₂ := by
  simp only [matchingPoint_def, fun σ x ↦ seatMult_congr (x := x) (fun y hy1 _ ↦ h y hy1) k σ]

/-- Equality on positive sites preserves `seatSlotPos`. -/
theorem seatSlotPos_congr_pos {η₁ η₂ : BBSConfig} (h : ∀ y, 1 ≤ y → η₁ y = η₂ y) (k i : ℕ) :
    seatSlotPos k i η₁ = seatSlotPos k i η₂ := by
  simp only [seatSlotPos_def, fun x ↦ effectivePos_congr (x := x) (fun y hy1 _ ↦ h y hy1) k]

/-- Equality on positive sites preserves `seatDecomp`. -/
theorem seatDecomp_congr_pos {η₁ η₂ : BBSConfig} (h : ∀ y, 1 ≤ y → η₁ y = η₂ y) (k i : ℕ) :
    seatDecomp k η₁ i = seatDecomp k η₂ i := by
  simp only [seatDecomp_def, matchingPoint_congr_pos h k,
    fun x ↦ effectivePos_congr (x := x) (fun y hy1 _ ↦ h y hy1) k]

@[simp, grind =] theorem effectivePos_bbsStep_zero (k : ℕ) (η : BBSConfig) (x : ℕ) :
    effectivePos k (bbsStep 0 η) x = effectivePos k η x :=
  effectivePos_congr (fun _ hy1 _ ↦ bbsStep_zero_cap η hy1) k

@[simp, grind =] theorem seatSlotPos_bbsStep_zero (k i : ℕ) (η : BBSConfig) :
    seatSlotPos k i (bbsStep 0 η) = seatSlotPos k i η :=
  seatSlotPos_congr_pos (fun _ hy1 ↦ bbsStep_zero_cap η hy1) k i

@[simp, grind =] theorem seatDecomp_bbsStep_zero (k : ℕ) (η : BBSConfig) (i : ℕ) :
    seatDecomp k (bbsStep 0 η) i = seatDecomp k η i :=
  seatDecomp_congr_pos (fun _ hy1 ↦ bbsStep_zero_cap η hy1) k i

/-- Under the right-shift operator $R$, cumulative $(k, \sigma)$-seat counts shift by one step. -/
@[grind =] theorem seatCount_rightShift_succ (k : ℕ) (σ : SeatPolarity) (η : BBSConfig) (x : ℕ) :
    seatCount k σ η.rightShift (x + 1) = seatCount k σ η x := by
  induction x with
  | zero => simp
  | succ x ih => rw [seatCount_succ, ih, isSeat_rightShift_succ, ← seatCount_succ]

/-- Under the right-shift operator $R$, seat multiplicities shift by one lattice step. -/
@[simp, grind =] theorem seatMult_rightShift_succ (k : ℕ) (σ : SeatPolarity) (η : BBSConfig)
    (x : ℕ) : seatMult k σ η.rightShift (x + 1) = seatMult k σ η x := by
  rw [seatMult_def, seatMult_def, seatCount_rightShift_succ, seatCount_rightShift_succ]

/-- Under the right-shift operator $R$, $\xi_k(R\eta, x + 1) = \xi_k(\eta, x) + 1$. -/
@[simp, grind =] theorem effectivePos_rightShift_succ (k : ℕ) (η : BBSConfig) (x : ℕ) :
    effectivePos k η.rightShift (x + 1) = effectivePos k η x + 1 := by
  have := sum_seatCount_le_pos k η x
  rw [effectivePos_def, effectivePos_def]; simp only [seatCount_rightShift_succ]; omega

/-- Pointwise dominance $\xi_k(\eta, x) \le \xi_k(R\eta, x)$ under right-shift. -/
theorem effectivePos_le_rightShift (k : ℕ) (η : BBSConfig) (x : ℕ) :
    effectivePos k η x ≤ effectivePos k η.rightShift x := by
  cases x with
  | zero => simp
  | succ x => rw [effectivePos_rightShift_succ, effectivePos_succ]; omega

/-- Under the right-shift operator $R$, positive matching points shift right by $1$:
$\tau_k(R\eta, j) = \tau_k(\eta, j) + 1$ for all $j \ge 1$. -/
theorem matchingPoint_rightShift_of_pos {j : ℕ} (hj : 1 ≤ j) (k : ℕ) (η : BBSConfig) :
    matchingPoint k j η.rightShift = matchingPoint k j η + 1 := by
  rw [matchingPoint_def, matchingPoint_def]
  exact sInf_image_shift_succ (by simp; omega) (fun x ↦ by simp)

/-- Under the right-shift operator $R$, positive slot positions shift right by $1$:
$s_k(R\eta, i + 1) = s_k(\eta, i) + 1$ for all $k, i \in \mathbb{N}$. -/
@[simp, grind =] theorem seatSlotPos_rightShift_succ (k i : ℕ) (η : BBSConfig) :
    seatSlotPos k (i + 1) η.rightShift = seatSlotPos k i η + 1 := by
  rw [seatSlotPos_def, seatSlotPos_def]
  exact sInf_image_shift_succ (by simp) (fun x ↦ by simp)

/-- At effective position `0`, `R η` has zero matching points: $\zeta_k(R\eta, 0) = 0$. -/
@[simp, grind =] theorem seatDecomp_rightShift_zero (k : ℕ) (η : BBSConfig) :
    seatDecomp k η.rightShift 0 = 0 := by
  rw [seatDecomp_def]
  have hempty : {j : ℕ | 1 ≤ j ∧ ∃ y : ℕ,
      matchingPoint k j η.rightShift = (y : ℕ∞) ∧ effectivePos k η.rightShift y = 0} = ∅ := by
    ext j; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hj, y, hτ, hξ⟩; cases y with
    | zero =>
      rw [matchingPoint_rightShift_of_pos hj] at hτ
      cases hm : matchingPoint k j η with
      | top => rw [hm] at hτ; simp at hτ
      | coe x => rw [hm, ← ENat.natCast_one, ← Nat.cast_add] at hτ; exact absurd hτ (by simp)
    | succ x => rw [effectivePos_rightShift_succ] at hξ; omega
  rw [hempty, Set.ncard_empty]

/-- Under the right-shift operator $R$, the seat decomposition shifts by $1$:
$\zeta_k(R\eta, i + 1) = \zeta_k(\eta, i)$ for all $k, i \in \mathbb{N}$ and $\eta \in \Omega$. -/
@[simp, grind =] theorem seatDecomp_rightShift_succ (k : ℕ) (η : BBSConfig) (i : ℕ) :
    seatDecomp k η.rightShift (i + 1) = seatDecomp k η i := by
  rw [seatDecomp_def, seatDecomp_def]; congr 1; ext j; simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun hj ↦ ?_; rw [matchingPoint_rightShift_of_pos hj]
  refine ⟨fun ⟨y, hτ, hξ⟩ ↦ ?_, fun ⟨x, hτ, hξ⟩ ↦ ?_⟩
  · cases y with
    | zero => simp at hξ
    | succ x =>
      refine ⟨x, ?_, by rw [effectivePos_rightShift_succ] at hξ; omega⟩
      cases hm : matchingPoint k j η with
      | top => rw [hm, top_add] at hτ; exact absurd hτ.symm (ENat.natCast_ne_top (x + 1))
      | coe z =>
        rw [hm, ← ENat.natCast_one, ← Nat.cast_add, ENat.natCast_inj] at hτ
        exact ENat.natCast_inj.mpr (by omega)
  · exact ⟨x + 1, by rw [hτ, ← ENat.natCast_one, ← Nat.cast_add],
      by rw [effectivePos_rightShift_succ, hξ]⟩

/-! ### 2. `10`-Elimination (`piStrip`) and Seat-Index Shift Invariants -/

/-- Normalized occupation indicator returning `false` at site `0` and `η x` for `x ≥ 1`. -/
def normEta (η : BBSConfig) (x : ℕ) : Bool := if x = 0 then false else η x

theorem normEta_def (η : BBSConfig) (x : ℕ) :
    normEta η x = if x = 0 then false else η x := rfl

@[simp, grind =] theorem normEta_zero (η : BBSConfig) : normEta η 0 = false := rfl

@[simp, grind =] theorem normEta_succ (η : BBSConfig) (x : ℕ) : normEta η (x + 1) = η (x + 1) := rfl

/-- On positive sites `x ≥ 1`, `normEta η x` agrees with `η x`. -/
theorem normEta_of_pos (η : BBSConfig) {x : ℕ} (hx : 1 ≤ x) : normEta η x = η x := by
  simp [normEta_def, show x ≠ 0 by omega]

@[simp, grind =] theorem normEta_bbsStep (ℓ : ℕ∞) (η : BBSConfig) (x : ℕ) :
    normEta (bbsStep ℓ η) x = bbsStep ℓ η x := by cases x <;> simp

/-- Seat-`1` carrier occupancy equals `(normEta η x).toNat` at every site `x ≥ 0`. -/
@[grind =] theorem seatLoad_one_eq_normEta (η : BBSConfig) (x : ℕ) :
    seatLoad 1 η x = (normEta η x).toNat := by
  cases x with
  | zero => simp
  | succ x =>
    rw [seatLoad_of_pos le_rfl, ENat.natCast_one, carrierLoad_one_succ, Nat.sub_self,
      ENat.natCast_zero, carrierLoad_zero_cap, Nat.sub_zero, normEta_succ]

/-- Kept-site indicator for `10`-elimination: a positive site `x ≥ 1` is kept if and only if it is
neither a $(1, \uparrow)$-seat nor a $(1, \downarrow)$-seat (with `isKeptSite η 0 = false`). -/
def isKeptSite (η : BBSConfig) (x : ℕ) : Bool :=
  if x = 0 then false else !isSeat 1 .up η x && !isSeat 1 .down η x

theorem isKeptSite_def (η : BBSConfig) (x : ℕ) :
    isKeptSite η x = if x = 0 then false else !isSeat 1 .up η x && !isSeat 1 .down η x := rfl

@[simp, grind =] theorem isKeptSite_zero (η : BBSConfig) : isKeptSite η 0 = false := rfl

/-- Characterization of kept sites via occupation repetition: site `x + 1` is kept if and only if
`η (x + 1) = normEta η x`. -/
theorem isKeptSite_succ_eq_decide (η : BBSConfig) (x : ℕ) :
    isKeptSite η (x + 1) = decide (η (x + 1) = normEta η x) := by
  rw [isKeptSite_def, isSeat_def, isSeat_def]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, false_or, ↓reduceIte,
    Nat.add_sub_cancel, seatLoad_one_eq_normEta, normEta_succ]
  cases normEta η x <;> cases η (x + 1) <;> decide

/-- Indicator relation between $1$-seats and kept sites under `10`-elimination. -/
theorem isSeat_one_add_toNat_eq_sub_isKeptSite (η : BBSConfig) (x : ℕ) :
    (isSeat 1 .up η (x + 1)).toNat + (isSeat 1 .down η (x + 1)).toNat =
      1 - (isKeptSite η (x + 1)).toNat := by
  rw [isKeptSite_def]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
  cases hu : isSeat 1 .up η (x + 1) <;> cases hd : isSeat 1 .down η (x + 1) <;>
    [simp; simp; simp; exact absurd (isSeat_unique hu hd).2 SeatPolarity.noConfusion]

/-- On non-kept sites, higher seats ($k \ge 2$) are never active. -/
theorem isSeat_succ_eq_false_of_not_isKeptSite {k x : ℕ} {η : BBSConfig} (hk : 1 ≤ k)
    (σ : SeatPolarity) (h : isKeptSite η (x + 1) = false) :
    isSeat (k + 1) σ η (x + 1) = false := by
  have hsum := isSeat_one_add_toNat_eq_sub_isKeptSite η x
  rw [h, Bool.toNat_false, Nat.sub_zero] at hsum
  cases hs : isSeat (k + 1) σ η (x + 1)
  · rfl
  · cases hu : isSeat 1 .up η (x + 1)
    · cases hd : isSeat 1 .down η (x + 1)
      · simp [hu, hd] at hsum
      · exact absurd (isSeat_unique hs hd).1 (by omega)
    · exact absurd (isSeat_unique hs hu).1 (by omega)

/-- Effective position at threshold `k = 1` counts kept sites in `[1, x]`. -/
theorem effectivePos_one_succ (η : BBSConfig) (x : ℕ) :
    effectivePos 1 η (x + 1) = effectivePos 1 η x + (isKeptSite η (x + 1)).toNat := by
  rw [effectivePos_succ, Finset.Icc_self, Finset.sum_singleton,
    isSeat_one_add_toNat_eq_sub_isKeptSite]
  cases isKeptSite η (x + 1) <;> simp

/-- Kept-site compression operator $\pi : \Omega \to \Omega$ eliminating $(1, \uparrow)$ and
$(1, \downarrow)$ sites: for $z \ge 1$, $\pi(\eta)(z)$ reads the occupation at the $z$-th kept site
$s_1(\eta, z)$ when finite, and `false` otherwise (with $\pi(\eta)(0) = \mathrm{false}$). -/
noncomputable def piStrip (η : BBSConfig) : BBSConfig := fun z ↦
  if z = 0 then false else match seatSlotPos 1 z η with | ⊤ => false | (x : ℕ) => η x

theorem piStrip_def (η : BBSConfig) (z : ℕ) :
    piStrip η z = if z = 0 then false
      else match seatSlotPos 1 z η with | ⊤ => false | (x : ℕ) => η x := rfl

@[simp, grind =] theorem piStrip_zero (η : BBSConfig) : piStrip η 0 = false := rfl

/-- When $s_1(\eta, z) = x < \infty$ for $z \ge 1$, `piStrip η z = η x`, $x \ge 1$, `x` is a kept
site, and $\xi_1(\eta, x - 1) = z - 1$. -/
theorem piStrip_of_seatSlotPos {z x : ℕ} {η : BBSConfig} (hz : 1 ≤ z)
    (hslot : seatSlotPos 1 z η = (x : ℕ∞)) :
    piStrip η z = η x ∧ 1 ≤ x ∧ isKeptSite η x = true ∧ effectivePos 1 η (x - 1) = z - 1 := by
  have hz0 : z ≠ 0 := by omega
  have hpi : piStrip η z = η x := by simp [piStrip_def, hz0, hslot]
  obtain ⟨hx_eq, hmin⟩ := sInf_image_natCast_eq_coe_iff'.mp (seatSlotPos_def 1 z η ▸ hslot)
  change effectivePos 1 η x = z at hx_eq
  cases x with
  | zero => simp only [effectivePos_zero_pos] at hx_eq; omega
  | succ y =>
    have hy_ne : effectivePos 1 η y ≠ z := fun hy ↦ hmin y (Nat.lt_succ_self y) hy
    have hstep := effectivePos_one_succ η y
    have hkept : isKeptSite η (y + 1) = true := by
      cases hk : isKeptSite η (y + 1)
      · rw [hk, Bool.toNat_false, add_zero] at hstep; exact absurd (hstep.symm.trans hx_eq) hy_ne
      · rfl
    rw [hkept, Bool.toNat_true] at hstep
    exact ⟨hpi, by omega, hkept, by simp; omega⟩

/-- Every kept site `x + 1` is the minimal site attaining effective position $\xi_1(\eta, x) + 1$,
so $s_1(\eta, \xi_1(\eta, x) + 1) = x + 1$ and $\pi(\eta)(\xi_1(\eta, x) + 1) = \eta(x + 1)$. -/
theorem seatSlotPos_one_of_isKeptSite {x : ℕ} {η : BBSConfig}
    (hkept : isKeptSite η (x + 1) = true) :
    seatSlotPos 1 (effectivePos 1 η x + 1) η = ((x + 1 : ℕ) : ℕ∞) ∧
      piStrip η (effectivePos 1 η x + 1) = η (x + 1) := by
  have hslot : seatSlotPos 1 (effectivePos 1 η x + 1) η = ((x + 1 : ℕ) : ℕ∞) := by
    rw [seatSlotPos_def, sInf_image_natCast_eq_coe_iff']
    refine ⟨by simp only [Set.mem_ofPred_eq, effectivePos_one_succ, hkept, Bool.toNat_true],
      fun y hy ↦ ?_⟩
    simp only [Set.mem_ofPred_eq]; have := effectivePos_mono_pos 1 η (by omega : y ≤ x); omega
  exact ⟨hslot, (piStrip_of_seatSlotPos (by omega) hslot).1⟩

/-- Fundamental seat-carrier shift invariant under `piStrip`: for all $k \ge 1$ and $x \ge 0$,
$\mathcal{W}_k(\pi(\eta), \xi_1(\eta, x)) = \mathcal{W}_{k+1}(\eta, x)$. -/
theorem seatLoad_piStrip_effectivePos {k : ℕ} (hk : 1 ≤ k) (η : BBSConfig) (x : ℕ) :
    seatLoad k (piStrip η) (effectivePos 1 η x) = seatLoad (k + 1) η x := by
  revert k; induction x with
  | zero => intro k _; simp
  | succ x ih =>
    intro k hk; cases hkept : isKeptSite η (x + 1) with
    | false =>
      have hstep := seatLoad_succ_sub_eq_isSeat (k + 1) η x
      rw [isSeat_succ_eq_false_of_not_isKeptSite hk .up hkept,
        isSeat_succ_eq_false_of_not_isKeptSite hk .down hkept] at hstep
      rw [effectivePos_one_succ, hkept, Bool.toNat_false, add_zero, ih hk]; omega
    | true =>
      set z := effectivePos 1 η x
      have hrep := of_decide_eq_true ((isKeptSite_succ_eq_decide η x).symm.trans hkept)
      have hs1 : seatLoad 1 η x = (η (x + 1)).toNat := by rw [seatLoad_one_eq_normEta, hrep]
      rw [effectivePos_one_succ, hkept, Bool.toNat_true]
      suffices hZ : (seatLoad k (piStrip η) (z + 1) : ℤ) = (seatLoad (k + 1) η (x + 1) : ℤ) from
        Int.ofNat.inj hZ
      rw [seatLoad_succ_eq_dynamics hk (piStrip η) z,
        seatLoad_succ_eq_dynamics (by omega : 1 ≤ k + 1) η x,
        (seatSlotPos_one_of_isKeptSite hkept).2, ih hk]
      have hprod : ∀ f : ℕ → ℤ, (∏ j ∈ Finset.Icc 2 k, f (seatLoad j η x)) =
          ∏ l ∈ Finset.Icc 1 (k - 1), f (seatLoad l (piStrip η) z) := fun f ↦ by
        refine Finset.prod_nbij' (· - 1) (· + 1) ?_ ?_ ?_ ?_ fun j hj ↦ ?_
        · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
        · intro l hl; simp only [Finset.mem_Icc] at hl ⊢; omega
        · intro j hj; simp only [Finset.mem_Icc] at hj; omega
        · intro l hl; simp only [Finset.mem_Icc] at hl; omega
        · simp only [Finset.mem_Icc] at hj
          rw [ih (by omega : 1 ≤ j - 1), show j - 1 + 1 = j by omega]
      have hunion : Finset.Icc 1 (k + 1 - 1) = insert 1 (Finset.Icc 2 k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : (1 : ℕ) ∉ Finset.Icc 2 k := by simp
      rw [hunion, Finset.prod_insert hnotmem, Finset.prod_insert hnotmem,
        hprod Nat.cast, hprod (fun n ↦ 1 - (n : ℤ)), hs1]
      cases η (x + 1) <;> simp

/-- At a kept site `x + 1`, `(k, σ)`-seats of `piStrip η` at `effectivePos 1 η x + 1` coincide
with `(k + 1, σ)`-seats of `η` at `x + 1`. -/
theorem isSeat_piStrip_of_isKeptSite {k x : ℕ} {η : BBSConfig} (hk : 1 ≤ k)
    (σ : SeatPolarity) (hkept : isKeptSite η (x + 1) = true) :
    isSeat k σ (piStrip η) (effectivePos 1 η x + 1) = isSeat (k + 1) σ η (x + 1) := by
  have hξ : effectivePos 1 η (x + 1) = effectivePos 1 η x + 1 := by
    rw [effectivePos_one_succ, hkept, Bool.toNat_true]
  have hk0 : k ≠ 0 := by omega
  rw [isSeat_def, isSeat_def]
  simp only [hk0, Nat.add_eq_zero_iff, one_ne_zero, and_false, or_self, ↓reduceIte,
    Nat.add_sub_cancel, seatLoad_piStrip_effectivePos hk η x,
    hξ ▸ seatLoad_piStrip_effectivePos hk η (x + 1)]

/-- Cumulative `(k, σ)`-seat counts of `piStrip η` at `effectivePos 1 η x` equal `(k + 1, σ)`-seat
counts of `η` at `x` for all $k \ge 1$. -/
theorem seatCount_piStrip_effectivePos {k : ℕ} (hk : 1 ≤ k) (σ : SeatPolarity) (η : BBSConfig)
    (x : ℕ) :
    seatCount k σ (piStrip η) (effectivePos 1 η x) = seatCount (k + 1) σ η x := by
  induction x with
  | zero => simp
  | succ x ih =>
    cases hkept : isKeptSite η (x + 1) with
    | false =>
      rw [effectivePos_one_succ, hkept, Bool.toNat_false, add_zero, ih, seatCount_succ,
        isSeat_succ_eq_false_of_not_isKeptSite hk σ hkept, Bool.toNat_false, add_zero]
    | true =>
      rw [effectivePos_one_succ, hkept, Bool.toNat_true, seatCount_succ, ih,
        isSeat_piStrip_of_isKeptSite hk σ hkept, ← seatCount_succ]

/-- Seat multiplicities shift down by one index under `piStrip`: for all $k \ge 1$,
$m_k^\sigma(\pi(\eta), \xi_1(\eta, x)) = m_{k+1}^\sigma(\eta, x)$. -/
theorem seatMult_piStrip_effectivePos {k : ℕ} (hk : 1 ≤ k) (σ : SeatPolarity) (η : BBSConfig)
    (x : ℕ) :
    seatMult k σ (piStrip η) (effectivePos 1 η x) = seatMult (k + 1) σ η x := by
  rw [seatMult_of_pos hk, seatMult_of_pos (by omega), seatCount_piStrip_effectivePos hk,
    seatCount_piStrip_effectivePos (by omega)]

/-- Shifted interval sum identity for seat counts. -/
theorem sum_Icc_succ_shift (n : ℕ) (f : ℕ → ℕ) :
    ∑ k ∈ Finset.Icc 1 n, f (k + 1) = ∑ j ∈ Finset.Icc 2 (n + 1), f j := by
  refine Finset.sum_nbij' (· + 1) (· - 1) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
  all_goals intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega

/-- Effective positions compose cleanly under `piStrip`: for every $k \ge 0$ and $x \ge 0$,
$\xi_k(\pi(\eta), \xi_1(\eta, x)) = \xi_{k+1}(\eta, x)$. -/
theorem effectivePos_piStrip_effectivePos (k : ℕ) (η : BBSConfig) (x : ℕ) :
    effectivePos k (piStrip η) (effectivePos 1 η x) = effectivePos (k + 1) η x := by
  have hle1 := sum_seatCount_le_pos 1 η x; have hle_kp1 := sum_seatCount_le_pos (k + 1) η x
  have hbij : ∑ l ∈ Finset.Icc 1 k, (seatCount l .up (piStrip η) (effectivePos 1 η x) +
      seatCount l .down (piStrip η) (effectivePos 1 η x)) =
        ∑ j ∈ Finset.Icc 2 (k + 1), (seatCount j .up η x + seatCount j .down η x) := by
    rw [← sum_Icc_succ_shift k (fun j ↦ seatCount j .up η x + seatCount j .down η x)]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_Icc] at hl
    rw [seatCount_piStrip_effectivePos hl.1, seatCount_piStrip_effectivePos hl.1]
  have hunion : Finset.Icc 1 (k + 1) = insert 1 (Finset.Icc 2 (k + 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [effectivePos_def k, hbij, effectivePos_def 1, Finset.Icc_self, Finset.sum_singleton,
    effectivePos_def (k + 1), hunion, Finset.sum_insert (by simp)]
  omega

/-- Finite slot positions at level `k + 1` map to their `ξ_1`-images on `piStrip η`: whenever
$s_{k+1}(\eta, m) = X < \infty$, $s_k(\pi(\eta), m) = \xi_1(\eta, X)$. -/
theorem seatSlotPos_piStrip_eq_effectivePos {k m X : ℕ} {η : BBSConfig}
    (hslot : seatSlotPos (k + 1) m η = (X : ℕ∞)) :
    seatSlotPos k m (piStrip η) = ((effectivePos 1 η X : ℕ) : ℕ∞) := by
  obtain ⟨hX_eq, hmin⟩ := sInf_image_natCast_eq_coe_iff'.mp (seatSlotPos_def (k + 1) m η ▸ hslot)
  change effectivePos (k + 1) η X = m at hX_eq
  rw [seatSlotPos_def, sInf_image_natCast_eq_coe_iff']
  refine ⟨by simp only [Set.mem_ofPred_eq, effectivePos_piStrip_effectivePos, hX_eq], fun z hz ↦ ?_⟩
  simp only [Set.mem_ofPred_eq]
  obtain ⟨y, hyX, hyz⟩ := effectivePos_surj_on_Iic' (le_of_lt hz)
  rw [← hyz, effectivePos_piStrip_effectivePos]
  exact hmin y (lt_of_le_of_ne hyX (by rintro rfl; omega))

/-- Seat-index reduction under `piStrip`: for $k \ge 1$, if $\{x : \xi_{k+1}(\eta, x) = i\}$ is
nonempty and finite, then $\{z : \xi_k(\pi(\eta), z) = i\}$ is nonempty and finite and
$\zeta_{k+1}(\eta, i) = \zeta_k(\pi(\eta), i)$. -/
theorem seatDecomp_succ_eq_piStrip {k i : ℕ} {η : BBSConfig} (hk : 1 ≤ k)
    (h : {x : ℕ | effectivePos (k + 1) η x = i}.Nonempty ∧
      {x : ℕ | effectivePos (k + 1) η x = i}.Finite) :
    ({z : ℕ | effectivePos k (piStrip η) z = i}.Nonempty ∧
        {z : ℕ | effectivePos k (piStrip η) z = i}.Finite) ∧
      seatDecomp (k + 1) η i = seatDecomp k (piStrip η) i := by
  have hlt₂ := nonempty_and_finite_effectivePos_iff_seatSlotPos_succ_lt_top.mp h
  have hlt₁ := lt_of_le_of_lt (seatSlotPos_mono (k + 1) (Nat.le_succ i) η) hlt₂
  obtain ⟨X₁, hX₁⟩ := ENat.ne_top_iff_exists.mp hlt₁.ne
  obtain ⟨X₂, hX₂⟩ := ENat.ne_top_iff_exists.mp hlt₂.ne
  have hs₁ := seatSlotPos_piStrip_eq_effectivePos hX₁.symm
  have hs₂ := seatSlotPos_piStrip_eq_effectivePos hX₂.symm
  refine ⟨nonempty_and_finite_effectivePos_iff_seatSlotPos_succ_lt_top.mpr
    (hs₂ ▸ ENat.natCast_lt_top _), ?_⟩
  rw [seatDecomp_eq_seatMult_sub (by omega) .up hX₁.symm hX₂.symm,
    seatDecomp_eq_seatMult_sub hk .up hs₁ hs₂, seatMult_piStrip_effectivePos hk,
    seatMult_piStrip_effectivePos hk]


end Papers.arxiv_2301_00132
