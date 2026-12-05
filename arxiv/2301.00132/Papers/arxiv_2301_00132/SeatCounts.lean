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

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2301_00132.CarrierInvariants

/-!
# Seat Counts, Multiplicities, Matching Points, and Seat Decomposition

Defines `capShift`, `seatCount`, `seatMult` ($m_k^\sigma$), `matchingPoint` ($\tau_k$),
`effectivePos` ($\xi_k$), `seatSlotPos` ($s_k$), and seat decompositions `seatDecomp` /
`seatDecompInt` ($\zeta_k$).
-/

@[expose] public section

namespace Papers.arxiv_2301_00132

/-! ### 1. Capacity Shift, Cumulative Seat Counts `seatCount`, and Multiplicities `seatMult` -/

/-- Capacity-truncated shift $k \wedge \ell$ for seat index $k \in \mathbb{N}$ and carrier capacity
$\ell \in \mathbb{N} \cup \{\infty\}$, equal to $k$ when $\ell = \top$ and $\min(k, l)$ when
$\ell = l \in \mathbb{N}$. -/
def capShift (k : ℕ) (ℓ : ℕ∞) : ℕ :=
  match ℓ with
  | ⊤ => k
  | (l : ℕ) => min k l

theorem capShift_def (k : ℕ) (ℓ : ℕ∞) :
    capShift k ℓ = match ℓ with | ⊤ => k | (l : ℕ) => min k l := rfl

@[simp, grind =] theorem capShift_top (k : ℕ) : capShift k ⊤ = k := rfl

@[simp, grind =] theorem capShift_coe (k l : ℕ) : capShift k (l : ℕ∞) = min k l := rfl

/-- Cumulative number $\sum_{y=1}^x \eta_k^\sigma(y)$ of $(k, \sigma)$-seats in $[1, x]$. -/
def seatCount (k : ℕ) (σ : SeatPolarity) (η : BBSConfig) (x : ℕ) : ℕ :=
  ∑ y ∈ Finset.Icc 1 x, (isSeat k σ η y).toNat

theorem seatCount_def (k : ℕ) (σ : SeatPolarity) (η : BBSConfig) (x : ℕ) :
    seatCount k σ η x = ∑ y ∈ Finset.Icc 1 x, (isSeat k σ η y).toNat := rfl

@[simp, grind =]
theorem seatCount_zero_seat (σ : SeatPolarity) (η : BBSConfig) (x : ℕ) :
    seatCount 0 σ η x = 0 := by simp [seatCount_def]

@[simp, grind =]
theorem seatCount_zero_pos (k : ℕ) (σ : SeatPolarity) (η : BBSConfig) :
    seatCount k σ η 0 = 0 := by simp [seatCount_def]

@[simp, grind =]
theorem seatCount_succ (k : ℕ) (σ : SeatPolarity) (η : BBSConfig) (x : ℕ) :
    seatCount k σ η (x + 1) = seatCount k σ η x + (isSeat k σ η (x + 1)).toNat := by
  rw [seatCount_def, seatCount_def, Finset.sum_Icc_succ_top (by omega)]

/-- Cumulative $(k, \sigma)$-seat counts are non-decreasing in the position `x`. -/
theorem seatCount_mono_pos {x₁ x₂ : ℕ} (k : ℕ) (σ : SeatPolarity) (η : BBSConfig)
    (hx : x₁ ≤ x₂) : seatCount k σ η x₁ ≤ seatCount k σ η x₂ :=
  Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hx)

/-- No $(k, \sigma)$-seats occur in $[1, x]$ when $x < k$. -/
theorem seatCount_eq_zero_of_gt {k x : ℕ} (σ : SeatPolarity) (η : BBSConfig) (hk : x < k) :
    seatCount k σ η x = 0 := by
  rw [seatCount_def]
  refine Finset.sum_eq_zero fun y hy ↦ ?_
  rw [Finset.mem_Icc] at hy
  rw [isSeat_eq_false_of_gt (by omega), Bool.toNat_false]

/-- Prefix locality: `seatCount k σ η x` depends only on `η(1), ..., η(x)`. -/
theorem seatCount_congr {η₁ η₂ : BBSConfig} {x : ℕ}
    (h : ∀ y, 1 ≤ y → y ≤ x → η₁ y = η₂ y) (k : ℕ) (σ : SeatPolarity) :
    seatCount k σ η₁ x = seatCount k σ η₂ x := by
  rw [seatCount_def, seatCount_def]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [Finset.mem_Icc] at hy
  rw [isSeat_congr (fun z hz1 hzy ↦ h z hz1 (le_trans hzy hy.2))]

/-- Difference between cumulative pickup and drop-off counts at seat `k` equals the seat occupancy
$\mathcal{W}_k(x)$. -/
theorem seatCount_up_sub_down_eq_seatLoad (k : ℕ) (η : BBSConfig) (x : ℕ) :
    (seatCount k .up η x : ℤ) - (seatCount k .down η x : ℤ) = (seatLoad k η x : ℤ) := by
  rw [seatLoad_eq_sum_isSeat, Finset.sum_sub_distrib, seatCount_def, seatCount_def,
    Nat.cast_sum, Nat.cast_sum]

private lemma seatCount_succ_seat_le {k : ℕ} (hk : 1 ≤ k) (η : BBSConfig) (x : ℕ) :
    seatCount (k + 1) .up η x ≤ seatCount k .up η x ∧
      seatCount (k + 1) .down η x ≤ seatCount k .down η x := by
  induction x with
  | zero => simp
  | succ x ih =>
    have h1 := seatCount_up_sub_down_eq_seatLoad k η x
    have h2 := seatCount_up_sub_down_eq_seatLoad (k + 1) η x
    simp only [seatCount_succ]
    constructor
    · cases hs : isSeat (k + 1) .up η (x + 1) with
      | false => simp only [Bool.toNat_false, add_zero]; omega
      | true =>
        have hk_l : seatLoad k η x = 1 := by
          simpa using seatLoad_pred_eq_one_of_isSeat_up hs hk (by omega)
        have hkp1_l : seatLoad (k + 1) η x = 0 := by
          simpa using (isSeat_up_eq_true_iff.mp hs).2.2.1
        rw [hk_l] at h1; rw [hkp1_l] at h2; simp only [Bool.toNat_true]; omega
    · cases hs : isSeat (k + 1) .down η (x + 1) with
      | false => simp only [Bool.toNat_false, add_zero]; omega
      | true =>
        have hk_l : seatLoad k η x = 0 := by
          simpa using seatLoad_pred_eq_zero_of_isSeat_down hs hk (by omega)
        have hkp1_l : seatLoad (k + 1) η x = 1 := by
          simpa using (isSeat_down_eq_true_iff.mp hs).2.2.1
        rw [hk_l] at h1; rw [hkp1_l] at h2; simp only [Bool.toNat_true]; omega

/-- Seat-index antitonicity: for $1 \le k_1 \le k_2$, the cumulative number of $(k_2, \sigma)$-seats
up to site `x` never exceeds that of $(k_1, \sigma)$-seats. -/
theorem seatCount_antitone {k₁ k₂ : ℕ} (hk1 : 1 ≤ k₁) (hle : k₁ ≤ k₂) (σ : SeatPolarity)
    (η : BBSConfig) (x : ℕ) :
    seatCount k₂ σ η x ≤ seatCount k₁ σ η x := by
  induction k₂, hle using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    have hstep := seatCount_succ_seat_le (le_trans hk1 hm) η x
    cases σ <;> [exact le_trans hstep.1 ih; exact le_trans hstep.2 ih]

/-- Cumulative seat multiplicity $m_k^\sigma(x) = \sum_{y=1}^x (\eta_k^\sigma(y) -
\eta_{k+1}^\sigma(y))$ for $k \ge 1$ (and $0$ at $k = 0$). -/
def seatMult (k : ℕ) (σ : SeatPolarity) (η : BBSConfig) (x : ℕ) : ℕ :=
  if k = 0 then 0 else seatCount k σ η x - seatCount (k + 1) σ η x

theorem seatMult_def (k : ℕ) (σ : SeatPolarity) (η : BBSConfig) (x : ℕ) :
    seatMult k σ η x = if k = 0 then 0 else seatCount k σ η x - seatCount (k + 1) σ η x := rfl

@[simp, grind =]
theorem seatMult_zero_seat (σ : SeatPolarity) (η : BBSConfig) (x : ℕ) :
    seatMult 0 σ η x = 0 := rfl

@[simp, grind =]
theorem seatMult_zero_pos (k : ℕ) (σ : SeatPolarity) (η : BBSConfig) :
    seatMult k σ η 0 = 0 := by simp [seatMult_def]

/-- For $k \ge 1$, `seatMult k σ η x` equals `seatCount k σ η x - seatCount (k + 1) σ η x`. -/
theorem seatMult_of_pos {k : ℕ} (hk : 1 ≤ k) (σ : SeatPolarity) (η : BBSConfig) (x : ℕ) :
    seatMult k σ η x = seatCount k σ η x - seatCount (k + 1) σ η x := by
  simp [seatMult_def, show k ≠ 0 by omega]

/-- Prefix locality: `seatMult k σ η x` depends only on `η(1), ..., η(x)`. -/
theorem seatMult_congr {η₁ η₂ : BBSConfig} {x : ℕ}
    (h : ∀ y, 1 ≤ y → y ≤ x → η₁ y = η₂ y) (k : ℕ) (σ : SeatPolarity) :
    seatMult k σ η₁ x = seatMult k σ η₂ x := by
  rw [seatMult_def, seatMult_def, seatCount_congr h, seatCount_congr h]

/-- Exact signed-sum expansion $m_k^\sigma(x) = \sum_{y=1}^x (\eta_k^\sigma(y) -
\eta_{k+1}^\sigma(y))$ in $\mathbb{Z}$ for $k \ge 1$, without clamping. -/
theorem seatMult_cast_eq_sum_sub {k : ℕ} (hk : 1 ≤ k) (σ : SeatPolarity) (η : BBSConfig)
    (x : ℕ) :
    (seatMult k σ η x : ℤ) =
      ∑ y ∈ Finset.Icc 1 x,
        (((isSeat k σ η y).toNat : ℤ) - ((isSeat (k + 1) σ η y).toNat : ℤ)) := by
  have hant := seatCount_antitone hk (by omega : k ≤ k + 1) σ η x
  rw [seatMult_of_pos hk, Nat.cast_sub hant, seatCount_def, seatCount_def,
    Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]

/-- Polarity difference identity $m_k^\uparrow(x) - m_k^\downarrow(x) = \mathcal{W}_k(x) -
\mathcal{W}_{k+1}(x)$ for $k \ge 1$. -/
theorem seatMult_up_sub_down_eq_seatLoad_sub {k : ℕ} (hk : 1 ≤ k) (η : BBSConfig) (x : ℕ) :
    (seatMult k .up η x : ℤ) - (seatMult k .down η x : ℤ) =
      (seatLoad k η x : ℤ) - (seatLoad (k + 1) η x : ℤ) := by
  have hant_up := seatCount_antitone hk (by omega : k ≤ k + 1) .up η x
  have hant_dn := seatCount_antitone hk (by omega : k ≤ k + 1) .down η x
  have h1 := seatCount_up_sub_down_eq_seatLoad k η x
  have h2 := seatCount_up_sub_down_eq_seatLoad (k + 1) η x
  rw [seatMult_of_pos hk, seatMult_of_pos hk, Nat.cast_sub hant_up, Nat.cast_sub hant_dn]
  omega

/-- The polarity difference $m_k^\uparrow(x) - m_k^\downarrow(x)$ takes values in $\{-1, 0, 1\}$. -/
theorem seatMult_up_sub_down_mem {k : ℕ} (hk : 1 ≤ k) (η : BBSConfig) (x : ℕ) :
    (seatMult k .up η x : ℤ) - (seatMult k .down η x : ℤ) ∈ ({-1, 0, 1} : Set ℤ) := by
  rw [seatMult_up_sub_down_eq_seatLoad_sub hk]
  rcases seatLoad_eq_zero_or_one k η x with h | h <;>
    rcases seatLoad_eq_zero_or_one (k + 1) η x with h' | h' <;> simp [h, h']

/-- Step difference identity $m_k^\sigma(x + 1) - m_k^\sigma(x) = \eta_k^\sigma(x + 1) -
\eta_{k+1}^\sigma(x + 1)$ for $k \ge 1$. -/
theorem seatMult_succ_sub_eq {k : ℕ} (hk : 1 ≤ k) (σ : SeatPolarity) (η : BBSConfig) (x : ℕ) :
    (seatMult k σ η (x + 1) : ℤ) - (seatMult k σ η x : ℤ) =
      ((isSeat k σ η (x + 1)).toNat : ℤ) - ((isSeat (k + 1) σ η (x + 1)).toNat : ℤ) := by
  rw [seatMult_cast_eq_sum_sub hk, seatMult_cast_eq_sum_sub hk,
    Finset.sum_Icc_succ_top (by omega)]
  omega

/-- Each spatial step $m_k^\sigma(x + 1) - m_k^\sigma(x)$ takes values in $\{-1, 0, 1\}$. -/
theorem seatMult_succ_sub_mem {k : ℕ} (hk : 1 ≤ k) (σ : SeatPolarity) (η : BBSConfig) (x : ℕ) :
    (seatMult k σ η (x + 1) : ℤ) - (seatMult k σ η x : ℤ) ∈ ({-1, 0, 1} : Set ℤ) := by
  rw [seatMult_succ_sub_eq hk]
  cases isSeat k σ η (x + 1) <;> cases isSeat (k + 1) σ η (x + 1) <;> simp

/-! ### 2. Matching Points, Effective Positions, Slot Positions, and Seat Decomposition -/

/-- Characterization of `sInf` in `ℕ∞` on the image of a subset of `ℕ`. -/
theorem sInf_image_natCast_eq_coe_iff {S : Set ℕ} {x : ℕ} :
    sInf (Nat.cast '' S : Set ℕ∞) = (x : ℕ∞) ↔ x ∈ S ∧ ∀ y < x, y ∉ S := by
  classical
  constructor
  · intro hs
    have hne : S.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Set.image_empty, sInf_empty] at hs
      exact ENat.natCast_ne_top x hs.symm
    let m := Nat.find hne
    have hm_mem : m ∈ S := Nat.find_spec hne
    have hm_eq : sInf (Nat.cast '' S : Set ℕ∞) = (m : ℕ∞) := by
      refine le_antisymm (sInf_le ⟨m, hm_mem, rfl⟩) (le_sInf ?_)
      rintro _ ⟨y, hy, rfl⟩
      exact ENat.natCast_le_natCast.mpr (Nat.find_min' hne hy)
    have hxm : m = x := ENat.natCast_inj.mp (hm_eq.symm.trans hs)
    subst hxm
    exact ⟨hm_mem, fun y hy ↦ Nat.find_min hne hy⟩
  · rintro ⟨hx, hmin⟩
    refine le_antisymm (sInf_le ⟨x, hx, rfl⟩) (le_sInf ?_)
    rintro _ ⟨y, hy, rfl⟩
    rw [ENat.natCast_le_natCast]
    by_contra hlt
    exact hmin y (by omega) hy

private lemma sInf_image_natCast_lt_top_iff {S : Set ℕ} :
    sInf (Nat.cast '' S : Set ℕ∞) < ⊤ ↔ S.Nonempty := by
  constructor
  · intro hlt
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Set.image_empty, sInf_empty] at hlt
    exact lt_irrefl ⊤ hlt
  · rintro ⟨x, hx⟩
    exact lt_of_le_of_lt (sInf_le ⟨x, hx, rfl⟩) (ENat.natCast_lt_top x)

/-- Leftmost matching point $\tau_k(j) \in \mathbb{N} \cup \{\infty\}$, the minimal lattice site
$x \ge 0$ at which both $m_k^\uparrow(x) \ge j$ and $m_k^\downarrow(x) \ge j$. -/
noncomputable def matchingPoint (k j : ℕ) (η : BBSConfig) : ℕ∞ :=
  sInf ((↑) '' {x : ℕ | j ≤ seatMult k .up η x ∧ j ≤ seatMult k .down η x})

theorem matchingPoint_def (k j : ℕ) (η : BBSConfig) :
    matchingPoint k j η =
      sInf ((↑) '' {x : ℕ | j ≤ seatMult k .up η x ∧ j ≤ seatMult k .down η x}) := rfl

@[simp, grind =]
theorem matchingPoint_zero_right (k : ℕ) (η : BBSConfig) : matchingPoint k 0 η = 0 := by
  rw [matchingPoint_def, ← ENat.natCast_zero, sInf_image_natCast_eq_coe_iff]; simp

@[simp, grind =]
theorem matchingPoint_zero_left {j : ℕ} (hj : 1 ≤ j) (η : BBSConfig) :
    matchingPoint 0 j η = ⊤ := by
  have hempty : {x : ℕ | j ≤ seatMult 0 .up η x ∧ j ≤ seatMult 0 .down η x} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, seatMult_zero_seat, iff_false]
    omega
  rw [matchingPoint_def, hempty, Set.image_empty, sInf_empty]

/-- Exact equality characterization of the leftmost matching point: for $k \ge 1$, $\tau_k(j)$
coincides with the minimum site $x \ge 0$ where $m_k^\uparrow(x) = m_k^\downarrow(x) = j$. -/
theorem matchingPoint_eq_sInf_eq {k : ℕ} (hk : 1 ≤ k) (j : ℕ) (η : BBSConfig) :
    matchingPoint k j η =
      sInf ((↑) '' {x : ℕ | seatMult k .up η x = j ∧ seatMult k .down η x = j}) := by
  rw [matchingPoint_def]
  set A := {x : ℕ | j ≤ seatMult k .up η x ∧ j ≤ seatMult k .down η x}
  set B := {x : ℕ | seatMult k .up η x = j ∧ seatMult k .down η x = j}
  have hBA : B ⊆ A := fun _ ⟨h1, h2⟩ ↦ ⟨by omega, by omega⟩
  refine le_antisymm (sInf_le_sInf (Set.image_mono hBA)) ?_
  by_cases hlt : sInf (Nat.cast '' A : Set ℕ∞) < ⊤
  · obtain ⟨x, hx_eq⟩ : ∃ x : ℕ, (x : ℕ∞) = sInf (Nat.cast '' A : Set ℕ∞) :=
      ENat.ne_top_iff_exists.mp hlt.ne
    rw [← hx_eq]
    obtain ⟨hxA, hmin⟩ := sInf_image_natCast_eq_coe_iff.mp hx_eq.symm
    suffices hxB : x ∈ B from sInf_le ⟨x, hxB, rfl⟩
    cases x with
    | zero =>
      obtain ⟨h1, h2⟩ := hxA
      simp only [seatMult_zero_pos] at h1 h2
      exact ⟨by simp; omega, by simp; omega⟩
    | succ y =>
      have hy_not : ¬ (j ≤ seatMult k .up η y ∧ j ≤ seatMult k .down η y) :=
        hmin y (Nat.lt_succ_self y)
      have hbal_y := seatMult_up_sub_down_mem hk η y
      have hstep_up := seatMult_succ_sub_eq hk .up η y
      have hstep_dn := seatMult_succ_sub_eq hk .down η y
      have hku_kd : (isSeat k .up η (y + 1)).toNat + (isSeat k .down η (y + 1)).toNat ≤ 1 := by
        cases hku : isSeat k .up η (y + 1) <;> cases hkd : isSeat k .down η (y + 1) <;>
          [decide; decide; decide; exact absurd (isSeat_unique hku hkd).2 SeatPolarity.noConfusion]
      have hu_le : (isSeat (k + 1) .up η (y + 1)).toNat ≤ 1 := by
        cases isSeat (k + 1) .up η (y + 1) <;> simp
      have hd_le : (isSeat (k + 1) .down η (y + 1)).toNat ≤ 1 := by
        cases isSeat (k + 1) .down η (y + 1) <;> simp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hbal_y
      obtain ⟨hge_up, hge_dn⟩ := hxA
      change seatMult k .up η (y + 1) = j ∧ seatMult k .down η (y + 1) = j
      omega
  · rw [top_unique (le_of_not_gt hlt)]; exact le_top

/-- Effective position $\xi_k(x) = x - \sum_{\ell=1}^k \sum_{y=1}^x (\eta_\ell^\uparrow(y) +
\eta_\ell^\downarrow(y))$ counting all $(\ell, \sigma)$-seats with $\ell \ge k + 1$ and positive
records in $[1, x]$. -/
def effectivePos (k : ℕ) (η : BBSConfig) (x : ℕ) : ℕ :=
  x - ∑ l ∈ Finset.Icc 1 k, (seatCount l .up η x + seatCount l .down η x)

theorem effectivePos_def (k : ℕ) (η : BBSConfig) (x : ℕ) :
    effectivePos k η x =
      x - ∑ l ∈ Finset.Icc 1 k, (seatCount l .up η x + seatCount l .down η x) := rfl

/-- Total $(\ell, \sigma)$-seats with $1 \le \ell \le k$ in $[1, x]$ never exceed `x`, ensuring
that the subtraction in `effectivePos` never clamps. -/
theorem sum_seatCount_le_pos (k : ℕ) (η : BBSConfig) (x : ℕ) :
    ∑ l ∈ Finset.Icc 1 k, (seatCount l .up η x + seatCount l .down η x) ≤ x := by
  calc ∑ l ∈ Finset.Icc 1 k, (seatCount l .up η x + seatCount l .down η x)
      = ∑ y ∈ Finset.Icc 1 x,
          ∑ l ∈ Finset.Icc 1 k, ((isSeat l .up η y).toNat + (isSeat l .down η y).toNat) := by
        rw [← Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [seatCount_def, seatCount_def, ← Finset.sum_add_distrib]
    _ ≤ ∑ _y ∈ Finset.Icc 1 x, 1 := by
        refine Finset.sum_le_sum fun y hy ↦ ?_
        rw [Finset.mem_Icc] at hy
        have hpart := sum_isSeat_add_isRecord η hy.1 (le_max_left y k)
        have hsub := Finset.sum_le_sum_of_subset
          (f := fun l ↦ (isSeat l .up η y).toNat + (isSeat l .down η y).toNat)
          (Finset.Icc_subset_Icc_right (a := 1) (le_max_right y k))
        omega
    _ = x := by simp

@[simp, grind =]
theorem effectivePos_zero_pos (k : ℕ) (η : BBSConfig) : effectivePos k η 0 = 0 := by
  simp [effectivePos_def]

@[simp, grind =]
theorem effectivePos_zero_seat (η : BBSConfig) (x : ℕ) : effectivePos 0 η x = x := by
  simp [effectivePos_def]

/-- At each site, at most one seat across all indices is active for a given polarity. -/
theorem sum_isSeat_Icc_le_one (k : ℕ) (η : BBSConfig) (x : ℕ) :
    ∑ l ∈ Finset.Icc 1 k, ((isSeat l .up η (x + 1)).toNat + (isSeat l .down η (x + 1)).toNat) ≤
      1 := by
  have hpart := sum_isSeat_add_isRecord η (by omega : 1 ≤ x + 1) (le_max_left (x + 1) k)
  have hsub := Finset.sum_le_sum_of_subset
    (f := fun l ↦ (isSeat l .up η (x + 1)).toNat + (isSeat l .down η (x + 1)).toNat)
    (Finset.Icc_subset_Icc_right (a := 1) (le_max_right (x + 1) k))
  omega

/-- Spatial step of `effectivePos`: advancing from `x` to `x + 1` increments $\xi_k$ by
$1 - \sum_{l=1}^k (\eta_l^\uparrow(x + 1) + \eta_l^\downarrow(x + 1)) \in \{0, 1\}$. -/
theorem effectivePos_succ (k : ℕ) (η : BBSConfig) (x : ℕ) :
    effectivePos k η (x + 1) =
      effectivePos k η x +
        (1 - ∑ l ∈ Finset.Icc 1 k,
          ((isSeat l .up η (x + 1)).toNat + (isSeat l .down η (x + 1)).toNat)) := by
  have hle_x := sum_seatCount_le_pos k η x
  have hle_step := sum_isSeat_Icc_le_one k η x
  have hsum_succ :
      ∑ l ∈ Finset.Icc 1 k, (seatCount l .up η (x + 1) + seatCount l .down η (x + 1)) =
        (∑ l ∈ Finset.Icc 1 k, (seatCount l .up η x + seatCount l .down η x)) +
          ∑ l ∈ Finset.Icc 1 k,
            ((isSeat l .up η (x + 1)).toNat + (isSeat l .down η (x + 1)).toNat) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [seatCount_succ]; omega
  rw [effectivePos_def, effectivePos_def, hsum_succ]; omega

/-- The step $\xi_k(x + 1) = \xi_k(x)$ occurs if and only if site `x + 1` is an $(l, \sigma)$-seat
for some $1 \le l \le k$. -/
theorem effectivePos_succ_eq_self_iff (k : ℕ) (η : BBSConfig) (x : ℕ) :
    effectivePos k η (x + 1) = effectivePos k η x ↔
      ∃ l ∈ Finset.Icc 1 k,
        isSeat l .up η (x + 1) = true ∨ isSeat l .down η (x + 1) = true := by
  have hbd := sum_isSeat_Icc_le_one k η x
  rw [effectivePos_succ]
  constructor
  · intro heq
    have hpos :
        0 < ∑ l ∈ Finset.Icc 1 k,
          ((isSeat l .up η (x + 1)).toNat + (isSeat l .down η (x + 1)).toNat) := by omega
    obtain ⟨l, hl, hne⟩ := Finset.sum_pos_iff.mp hpos
    refine ⟨l, hl, ?_⟩
    cases hu : isSeat l .up η (x + 1) <;> cases hd : isSeat l .down η (x + 1) <;> simp_all
  · rintro ⟨l, hl, hseat⟩
    have hge :
        1 ≤ ∑ j ∈ Finset.Icc 1 k,
          ((isSeat j .up η (x + 1)).toNat + (isSeat j .down η (x + 1)).toNat) := by
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hl)
      rcases hseat with hu | hd <;> [simp [hu]; simp [hd]]
    omega

/-- Effective position $\xi_k(x)$ is non-decreasing in the spatial coordinate `x`. -/
theorem effectivePos_mono_pos {x₁ x₂ : ℕ} (k : ℕ) (η : BBSConfig) (hx : x₁ ≤ x₂) :
    effectivePos k η x₁ ≤ effectivePos k η x₂ := by
  induction x₂, hx using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => rw [effectivePos_succ]; omega

/-- Effective position $\xi_k(x)$ is non-increasing in the seat threshold `k`. -/
theorem effectivePos_antitone_seat {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (η : BBSConfig) (x : ℕ) :
    effectivePos k₂ η x ≤ effectivePos k₁ η x := by
  rw [effectivePos_def, effectivePos_def]
  have hsub := Finset.sum_le_sum_of_subset
    (f := fun l ↦ seatCount l .up η x + seatCount l .down η x)
    (Finset.Icc_subset_Icc_right (a := 1) hle)
  omega

/-- Prefix locality: `effectivePos k η x` depends only on `η(1), ..., η(x)`. -/
theorem effectivePos_congr {η₁ η₂ : BBSConfig} {x : ℕ}
    (h : ∀ y, 1 ≤ y → y ≤ x → η₁ y = η₂ y) (k : ℕ) :
    effectivePos k η₁ x = effectivePos k η₂ x := by
  rw [effectivePos_def, effectivePos_def]
  congr 1
  exact Finset.sum_congr rfl fun l _ ↦ by rw [seatCount_congr h, seatCount_congr h]

/-- Positive decomposition of $\xi_k(x)$ as the sum of $(\ell, \sigma)$-seat counts with
$\ell \ge k + 1$ (truncated at any $K \ge x$) plus the cumulative number of positive records in
$[1, x]$. -/
theorem effectivePos_eq_sum_gt_add_record {x K : ℕ} (k : ℕ) (η : BBSConfig) (hK : x ≤ K) :
    effectivePos k η x =
      (∑ l ∈ Finset.Icc (k + 1) K, (seatCount l .up η x + seatCount l .down η x)) +
        ∑ y ∈ Finset.Icc 1 x, (isRecord η y).toNat := by
  have htot :
      (∑ l ∈ Finset.Icc 1 K, (seatCount l .up η x + seatCount l .down η x)) +
          ∑ y ∈ Finset.Icc 1 x, (isRecord η y).toNat = x := by
    have hcomm :
        ∑ l ∈ Finset.Icc 1 K, (seatCount l .up η x + seatCount l .down η x) =
          ∑ y ∈ Finset.Icc 1 x,
            ∑ l ∈ Finset.Icc 1 K, ((isSeat l .up η y).toNat + (isSeat l .down η y).toNat) := by
      rw [← Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [seatCount_def, seatCount_def, ← Finset.sum_add_distrib]
    rw [hcomm, ← Finset.sum_add_distrib]
    calc ∑ y ∈ Finset.Icc 1 x,
          ((∑ l ∈ Finset.Icc 1 K, ((isSeat l .up η y).toNat + (isSeat l .down η y).toNat)) +
            (isRecord η y).toNat)
        = ∑ _y ∈ Finset.Icc 1 x, 1 := by
          refine Finset.sum_congr rfl fun y hy ↦ ?_
          rw [Finset.mem_Icc] at hy
          exact sum_isSeat_add_isRecord η hy.1 (le_trans hy.2 hK)
      _ = x := by simp
  rw [effectivePos_def]
  by_cases hkK : k ≤ K
  · have hunion : Finset.Icc 1 K = Finset.Icc 1 k ∪ Finset.Icc (k + 1) K := by
      ext l; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 k) (Finset.Icc (k + 1) K) := by
      rw [Finset.disjoint_left]; intro l h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hunion, Finset.sum_union hdisj] at htot; omega
  · have hempty : Finset.Icc (k + 1) K = ∅ := Finset.Icc_eq_empty (by omega)
    have htail :
        ∑ l ∈ Finset.Icc (K + 1) k, (seatCount l .up η x + seatCount l .down η x) = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      rw [Finset.mem_Icc] at hl
      rw [seatCount_eq_zero_of_gt .up η (by omega), seatCount_eq_zero_of_gt .down η (by omega)]
      rfl
    have hunion : Finset.Icc 1 k = Finset.Icc 1 K ∪ Finset.Icc (K + 1) k := by
      ext l; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) k) := by
      rw [Finset.disjoint_left]; intro l h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hunion, Finset.sum_union hdisj, htail, add_zero, hempty, Finset.sum_empty, zero_add]
    omega

/-- Intermediate-value property of `effectivePos` on `[0, x]`. -/
theorem effectivePos_surj_on_Iic {k y i : ℕ} {η : BBSConfig}
    (hi : i ≤ effectivePos k η y) : ∃ x ≤ y, effectivePos k η x = i := by
  induction y with
  | zero =>
    simp only [effectivePos_zero_pos, Nat.le_zero] at hi
    exact ⟨0, le_rfl, by simp [hi]⟩
  | succ y ih =>
    by_cases hle : i ≤ effectivePos k η y
    · obtain ⟨x, hxy, hx⟩ := ih hle
      exact ⟨x, Nat.le_succ_of_le hxy, hx⟩
    · refine ⟨y + 1, le_rfl, ?_⟩
      have hbd := sum_isSeat_Icc_le_one k η y
      rw [effectivePos_succ] at hi ⊢; omega

/-- Slot position $s_k(i) = \min \{x \ge 0 : \xi_k(x) = i\} \in \mathbb{N} \cup \{\infty\}$
associated to effective position $i$ at seat threshold $k$. -/
noncomputable def seatSlotPos (k i : ℕ) (η : BBSConfig) : ℕ∞ :=
  sInf ((↑) '' {x : ℕ | effectivePos k η x = i})

theorem seatSlotPos_def (k i : ℕ) (η : BBSConfig) :
    seatSlotPos k i η = sInf ((↑) '' {x : ℕ | effectivePos k η x = i}) := rfl

@[simp, grind =]
theorem seatSlotPos_zero_right (k : ℕ) (η : BBSConfig) : seatSlotPos k 0 η = 0 := by
  rw [seatSlotPos_def, ← ENat.natCast_zero, sInf_image_natCast_eq_coe_iff]; simp

/-- When $s_k(i) = x < \infty$, the effective position at `x` equals `i`. -/
theorem effectivePos_seatSlotPos {k i x : ℕ} {η : BBSConfig}
    (h : seatSlotPos k i η = (x : ℕ∞)) : effectivePos k η x = i :=
  (sInf_image_natCast_eq_coe_iff.mp h).1

/-- Between consecutive slot positions, no `k`-seat of either polarity occurs. -/
theorem isSeat_eq_false_of_seatSlotPos {k i x l : ℕ} {η : BBSConfig} (σ : SeatPolarity)
    (h : seatSlotPos k i η = (x : ℕ∞)) (hl : l ≤ k) :
    isSeat l σ η x = false := by
  rcases Nat.eq_zero_or_pos l with rfl | hl1
  · simp
  · cases x with
    | zero => simp
    | succ y =>
      obtain ⟨hx_eq, hmin⟩ := sInf_image_natCast_eq_coe_iff.mp h
      have hne : effectivePos k η (y + 1) ≠ effectivePos k η y := by
        intro heq; exact hmin y (Nat.lt_succ_self y) (heq.symm.trans hx_eq)
      rw [Ne, effectivePos_succ_eq_self_iff] at hne
      push Not at hne
      obtain ⟨hu, hd⟩ := hne l (Finset.mem_Icc.mpr ⟨hl1, hl⟩)
      cases σ <;> [exact Bool.eq_false_iff.mpr hu; exact Bool.eq_false_iff.mpr hd]

/-- Slot positions $s_k(i)$ are non-decreasing in the effective coordinate `i`. -/
theorem seatSlotPos_mono {i₁ i₂ : ℕ} (k : ℕ) (hi : i₁ ≤ i₂) (η : BBSConfig) :
    seatSlotPos k i₁ η ≤ seatSlotPos k i₂ η := by
  by_cases hlt : seatSlotPos k i₂ η < ⊤
  · obtain ⟨x₂, hx₂⟩ := ENat.ne_top_iff_exists.mp hlt.ne
    rw [← hx₂]
    have heq₂ := effectivePos_seatSlotPos hx₂.symm
    obtain ⟨x₁, hx₁_le, hx₁_eq⟩ := effectivePos_surj_on_Iic (by omega : i₁ ≤ effectivePos k η x₂)
    exact le_trans (sInf_le ⟨x₁, hx₁_eq, rfl⟩) (ENat.natCast_le_natCast.mpr hx₁_le)
  · rw [top_unique (le_of_not_gt hlt)]; exact le_top

/-- Whenever $s_k(i_2) < \infty$, slot positions are strictly increasing on $[0, i_2]$. -/
theorem seatSlotPos_strictMono_of_lt_top {k i₁ i₂ : ℕ} {η : BBSConfig} (hi : i₁ < i₂)
    (hlt : seatSlotPos k i₂ η < ⊤) :
    seatSlotPos k i₁ η < seatSlotPos k i₂ η := by
  have hle := seatSlotPos_mono k (le_of_lt hi) η
  obtain ⟨x₁, hx₁⟩ := ENat.ne_top_iff_exists.mp (lt_of_le_of_lt hle hlt).ne
  obtain ⟨x₂, hx₂⟩ := ENat.ne_top_iff_exists.mp hlt.ne
  rw [← hx₁, ← hx₂, ENat.natCast_le_natCast] at hle
  rw [← hx₁, ← hx₂, ENat.natCast_lt_natCast]
  have heq₁ := effectivePos_seatSlotPos hx₁.symm
  have heq₂ := effectivePos_seatSlotPos hx₂.symm
  by_contra hnotlt; obtain rfl : x₁ = x₂ := by omega
  omega

/-- Interval characterization of effective positions: $\xi_k(x) = i$ if and only if
$s_k(i) \le x < s_k(i + 1)$. -/
theorem effectivePos_eq_iff_seatSlotPos {k i x : ℕ} {η : BBSConfig} :
    effectivePos k η x = i ↔ seatSlotPos k i η ≤ (x : ℕ∞) ∧ (x : ℕ∞) < seatSlotPos k (i + 1) η := by
  refine ⟨fun hx ↦ ⟨sInf_le ⟨x, hx, rfl⟩, ?_⟩, fun ⟨hle, hlt⟩ ↦ ?_⟩
  · by_contra hnotlt
    have hle := le_of_not_gt hnotlt
    obtain ⟨z, hz⟩ := ENat.ne_top_iff_exists.mp (lt_of_le_of_lt hle (ENat.natCast_lt_top x)).ne
    rw [← hz, ENat.natCast_le_natCast] at hle
    have hz_eq := effectivePos_seatSlotPos hz.symm
    have hmono := effectivePos_mono_pos k η hle; omega
  · obtain ⟨z, hz⟩ := ENat.ne_top_iff_exists.mp (lt_of_le_of_lt hle (ENat.natCast_lt_top x)).ne
    rw [← hz, ENat.natCast_le_natCast] at hle
    have hge : i ≤ effectivePos k η x :=
      effectivePos_seatSlotPos hz.symm ▸ effectivePos_mono_pos k η hle
    by_contra hne
    obtain ⟨w, hwx, hw_eq⟩ := effectivePos_surj_on_Iic (by omega : i + 1 ≤ effectivePos k η x)
    exact not_le_of_gt hlt (le_trans (sInf_le ⟨w, hw_eq, rfl⟩) (ENat.natCast_le_natCast.mpr hwx))

/-- The level set $\{x \in \mathbb{N} : \xi_k(x) = i\}$ is nonempty and finite if and only if
$s_k(i + 1) < \infty$. -/
theorem nonempty_and_finite_effectivePos_iff_seatSlotPos_succ_lt_top {k i : ℕ} {η : BBSConfig} :
    ({x : ℕ | effectivePos k η x = i}.Nonempty ∧ {x : ℕ | effectivePos k η x = i}.Finite) ↔
      seatSlotPos k (i + 1) η < ⊤ := by
  refine ⟨fun ⟨⟨x₀, hx₀⟩, hfin⟩ ↦ ?_, fun hlt ↦ ?_⟩
  · change effectivePos k η x₀ = i at hx₀
    let M := hfin.toFinset.sup (fun z ↦ z)
    set y := max x₀ M + 1
    have hge : i ≤ effectivePos k η y := hx₀ ▸ effectivePos_mono_pos k η (by omega : x₀ ≤ y)
    have hne : effectivePos k η y ≠ i := fun hy ↦ by
      have hleM : y ≤ M := Finset.le_sup (f := fun z ↦ z) (hfin.mem_toFinset.mpr hy); omega
    obtain ⟨z, _, hz⟩ := effectivePos_surj_on_Iic (by omega : i + 1 ≤ effectivePos k η y)
    exact lt_of_le_of_lt (sInf_le ⟨z, hz, rfl⟩) (ENat.natCast_lt_top z)
  · have hlt_i := lt_of_le_of_lt (seatSlotPos_mono k (Nat.le_succ i) η) hlt
    obtain ⟨x₂, hx₂⟩ := ENat.ne_top_iff_exists.mp hlt.ne
    refine ⟨sInf_image_natCast_lt_top_iff.mp (by rwa [← seatSlotPos_def]),
      (Finset.range x₂).finite_toSet.subset fun x hx ↦ ?_⟩
    rw [Finset.mem_coe, Finset.mem_range]
    have hlt_x := (effectivePos_eq_iff_seatSlotPos.mp hx).2
    rwa [← hx₂, ENat.natCast_lt_natCast] at hlt_x

/-- Seat decomposition $\zeta_k(i)$, counting matching indices $j \ge 1$ whose leftmost matching
point $\tau_k(j)$ is finite and sits at effective position $\xi_k(\tau_k(j)) = i$. -/
noncomputable def seatDecomp (k : ℕ) (η : BBSConfig) (i : ℕ) : ℕ :=
  {j : ℕ | 1 ≤ j ∧ ∃ x : ℕ, matchingPoint k j η = (x : ℕ∞) ∧ effectivePos k η x = i}.ncard

theorem seatDecomp_def (k : ℕ) (η : BBSConfig) (i : ℕ) :
    seatDecomp k η i =
      {j : ℕ | 1 ≤ j ∧ ∃ x : ℕ, matchingPoint k j η = (x : ℕ∞) ∧ effectivePos k η x = i}.ncard :=
  rfl

@[simp, grind =]
theorem seatDecomp_zero_seat (η : BBSConfig) (i : ℕ) : seatDecomp 0 η i = 0 := by
  rw [seatDecomp_def]
  have hempty :
      {j : ℕ | 1 ≤ j ∧ ∃ x : ℕ, matchingPoint 0 j η = (x : ℕ∞) ∧ effectivePos 0 η x = i} = ∅ := by
    ext j; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hj, x, hx, _⟩; rw [matchingPoint_zero_left hj] at hx
    exact ENat.natCast_ne_top x hx.symm
  rw [hempty, Set.ncard_empty]

/-- Finiteness guard for `seatDecomp`: whenever the level set $\{x \in \mathbb{N} : \xi_k(x) = i\}$
is finite, only finitely many matching indices $j \ge 1$ land in it, so `Set.ncard` computes a
genuine finite cardinality rather than its infinite junk value. -/
theorem finite_matchingPoint_effectivePos_of_finite {k i : ℕ} {η : BBSConfig}
    (hfin : {x : ℕ | effectivePos k η x = i}.Finite) :
    {j : ℕ | 1 ≤ j ∧ ∃ x : ℕ, matchingPoint k j η = (x : ℕ∞) ∧ effectivePos k η x = i}.Finite := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine Set.finite_empty.subset ?_
    rintro j ⟨hj, x, hx, _⟩; rw [matchingPoint_zero_left hj] at hx
    exact (ENat.natCast_ne_top x hx.symm).elim
  · refine (hfin.image (seatMult k .up η)).subset ?_
    rintro j ⟨_, x, hx, hξ⟩
    rw [matchingPoint_eq_sInf_eq hk, sInf_image_natCast_eq_coe_iff] at hx
    exact ⟨x, hξ, hx.1.1⟩

/-- Integer-indexed seat decomposition $\zeta_k(i)$ for $i \in \mathbb{Z}$, extending
`seatDecomp k η` by zero for $i < 0$. -/
noncomputable def seatDecompInt (k : ℕ) (η : BBSConfig) (i : ℤ) : ℕ :=
  if i < 0 then 0 else seatDecomp k η i.toNat

theorem seatDecompInt_def (k : ℕ) (η : BBSConfig) (i : ℤ) :
    seatDecompInt k η i = if i < 0 then 0 else seatDecomp k η i.toNat := rfl

@[simp, grind =]
theorem seatDecompInt_natCast (k : ℕ) (η : BBSConfig) (i : ℕ) :
    seatDecompInt k η (i : ℤ) = seatDecomp k η i := by simp [seatDecompInt_def]

/-- Convention $\zeta_k(i) = 0$ for negative integer positions $i < 0$. -/
theorem seatDecompInt_of_neg (k : ℕ) (η : BBSConfig) {i : ℤ} (hi : i < 0) :
    seatDecompInt k η i = 0 := by simp [seatDecompInt_def, hi]

@[simp, grind =]
theorem seatDecompInt_zero_seat (η : BBSConfig) (i : ℤ) : seatDecompInt 0 η i = 0 := by
  simp [seatDecompInt_def]

end Papers.arxiv_2301_00132
