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

public import Papers.arxiv_2301_00132.Defs

/-!
# Seat Carrier, Polarized Seats, and Record Sites

Defines seat carrier occupancy `seatLoad`, $(k, \sigma)$-seat indicators `isSeat`, record sites
`isRecord`, and the infinite-record configuration space `BBSConfig.HasInfinitelyManyRecords`
($\Omega_r$).
-/

@[expose] public section

namespace Papers.arxiv_2301_00132

/-! ### 3. Seat Carrier `seatLoad`, `(k, σ)`-Seats `isSeat`, and Records `isRecord` -/

/-- Occupancy $\mathcal{W}_k(x) \in \{0, 1\}$ of seat number `k` after the carrier visits site `x`
(defined as `0` at `k = 0`, and $W_k(x) - W_{k-1}(x)$ for $k \ge 1$). -/
def seatLoad (k : ℕ) (η : BBSConfig) (x : ℕ) : ℕ :=
  if k = 0 then 0 else carrierLoad (k : ℕ∞) η x - carrierLoad ((k - 1 : ℕ) : ℕ∞) η x

theorem seatLoad_def (k : ℕ) (η : BBSConfig) (x : ℕ) :
    seatLoad k η x =
      if k = 0 then 0 else carrierLoad (k : ℕ∞) η x - carrierLoad ((k - 1 : ℕ) : ℕ∞) η x := rfl

@[simp, grind =] theorem seatLoad_zero_left (η : BBSConfig) (x : ℕ) : seatLoad 0 η x = 0 := rfl

@[simp, grind =]
theorem seatLoad_zero_right (k : ℕ) (η : BBSConfig) : seatLoad k η 0 = 0 := by
  simp [seatLoad_def]

/-- For $k \ge 1$, `seatLoad k η x` equals $W_k(x) - W_{k-1}(x)$. -/
theorem seatLoad_of_pos {k : ℕ} (hk : 1 ≤ k) (η : BBSConfig) (x : ℕ) :
    seatLoad k η x = carrierLoad (k : ℕ∞) η x - carrierLoad ((k - 1 : ℕ) : ℕ∞) η x := by
  have hk0 : k ≠ 0 := by omega
  simp [seatLoad_def, hk0]

/-- Every seat holds at most one ball: $\mathcal{W}_k(x) \le 1$. -/
theorem seatLoad_le_one (k : ℕ) (η : BBSConfig) (x : ℕ) : seatLoad k η x ≤ 1 := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hk1 : 1 ≤ k := by omega
    have hstep := carrierLoad_coe_le_pred_add_one hk1 η x
    rw [seatLoad_of_pos hk1]; omega

/-- Seat occupancy takes values solely in `{0, 1}`. -/
theorem seatLoad_eq_zero_or_one (k : ℕ) (η : BBSConfig) (x : ℕ) :
    seatLoad k η x = 0 ∨ seatLoad k η x = 1 := by
  have h := seatLoad_le_one k η x; omega

/-- Seat `k` cannot be occupied at site `x` when `x < k`. -/
theorem seatLoad_eq_zero_of_gt {k x : ℕ} (η : BBSConfig) (hk : x < k) :
    seatLoad k η x = 0 := by
  have hk1 : 1 ≤ k := by omega
  rw [seatLoad_of_pos hk1]
  have h1 : carrierLoad (k : ℕ∞) η x = carrierLoad ⊤ η x :=
    carrierLoad_coe_eq_top_of_le (l := k) η (by omega)
  have h2 : carrierLoad ((k - 1 : ℕ) : ℕ∞) η x = carrierLoad ⊤ η x :=
    carrierLoad_coe_eq_top_of_le (l := k - 1) η (by omega)
  rw [h1, h2, Nat.sub_self]

/-- Telescoping decomposition $W_\ell(x) = \sum_{k=1}^\ell \mathcal{W}_k(x)$ for finite capacity
`l`. -/
theorem carrierLoad_coe_eq_sum_seatLoad (l : ℕ) (η : BBSConfig) (x : ℕ) :
    carrierLoad (l : ℕ∞) η x = ∑ k ∈ Finset.Icc 1 l, seatLoad k η x := by
  induction l with
  | zero => rw [ENat.natCast_zero, carrierLoad_zero_cap]; simp
  | succ l ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ← ih, seatLoad_of_pos (by omega)]
    have hmono : carrierLoad (l : ℕ∞) η x ≤ carrierLoad ((l + 1 : ℕ) : ℕ∞) η x :=
      carrierLoad_mono_cap (ENat.natCast_le_natCast.mpr (by omega)) η x
    simp only [Nat.add_sub_cancel]; omega

/-- Telescoping decomposition $W_\infty(x) = \sum_{k=1}^x \mathcal{W}_k(x)$ for infinite capacity
(truncated at $x$ since $\mathcal{W}_k(x) = 0$ for $k > x$). -/
theorem carrierLoad_top_eq_sum_seatLoad (η : BBSConfig) (x : ℕ) :
    carrierLoad ⊤ η x = ∑ k ∈ Finset.Icc 1 x, seatLoad k η x := by
  rw [← carrierLoad_coe_eq_top_of_le η le_rfl, carrierLoad_coe_eq_sum_seatLoad]

/-- More generally, for any `K ≥ x`, $W_\infty(x) = \sum_{k=1}^K \mathcal{W}_k(x)$. -/
theorem carrierLoad_top_eq_sum_seatLoad_of_le {x K : ℕ} (η : BBSConfig) (hK : x ≤ K) :
    carrierLoad ⊤ η x = ∑ k ∈ Finset.Icc 1 K, seatLoad k η x := by
  rw [← carrierLoad_coe_eq_top_of_le η hK, carrierLoad_coe_eq_sum_seatLoad]

private lemma carrierLoad_coe_eq_self_iff_seatLoad_eq_one (k : ℕ) (η : BBSConfig) (x : ℕ) :
    carrierLoad (k : ℕ∞) η x = k ↔ ∀ l ∈ Finset.Icc 1 k, seatLoad l η x = 1 := by
  rw [carrierLoad_coe_eq_sum_seatLoad]
  constructor
  · intro hsum l hl
    by_contra hne
    have h0 : seatLoad l η x = 0 := by
      rcases seatLoad_eq_zero_or_one l η x with h | h
      · exact h
      · exact absurd h hne
    have hlt : ∑ j ∈ Finset.Icc 1 k, seatLoad j η x < ∑ j ∈ Finset.Icc 1 k, 1 := by
      refine Finset.sum_lt_sum (fun j _ ↦ seatLoad_le_one j η x) ⟨l, hl, by omega⟩
    have hcard : ∑ j ∈ Finset.Icc 1 k, 1 = k := by simp
    omega
  · intro hall
    calc ∑ l ∈ Finset.Icc 1 k, seatLoad l η x = ∑ l ∈ Finset.Icc 1 k, 1 := Finset.sum_congr rfl hall
      _ = k := by simp

private lemma carrierLoad_coe_eq_zero_iff_seatLoad_eq_zero (k : ℕ) (η : BBSConfig) (x : ℕ) :
    carrierLoad (k : ℕ∞) η x = 0 ↔ ∀ l ∈ Finset.Icc 1 k, seatLoad l η x = 0 := by
  rw [carrierLoad_coe_eq_sum_seatLoad, Finset.sum_eq_zero_iff]

/-- Recursive seat-carrier dynamics: for `1 ≤ k`, seat `k` picks up a ball at `x + 1` iff
`η (x + 1) = true`, seat `k` is empty at `x`, and all seats `1 .. k - 1` are occupied at `x`; it
drops a ball iff `η (x + 1) = false`, seat `k` is occupied at `x`, and all seats `1 .. k - 1` are
empty at `x`. -/
theorem seatLoad_succ_eq_dynamics {k : ℕ} (hk : 1 ≤ k) (η : BBSConfig) (x : ℕ) :
    (seatLoad k η (x + 1) : ℤ) =
      (seatLoad k η x : ℤ) +
        ((η (x + 1)).toNat : ℤ) * (1 - (seatLoad k η x : ℤ)) *
          (∏ l ∈ Finset.Icc 1 (k - 1), (seatLoad l η x : ℤ)) -
        (1 - ((η (x + 1)).toNat : ℤ)) * (seatLoad k η x : ℤ) *
          (∏ l ∈ Finset.Icc 1 (k - 1), (1 - (seatLoad l η x : ℤ))) := by
  have hk_le : carrierLoad (k : ℕ∞) η x ≤ k := carrierLoad_coe_le k η x
  have hkm1_le : carrierLoad ((k - 1 : ℕ) : ℕ∞) η x ≤ k - 1 := carrierLoad_coe_le (k - 1) η x
  have hmono : carrierLoad ((k - 1 : ℕ) : ℕ∞) η x ≤ carrierLoad (k : ℕ∞) η x :=
    carrierLoad_mono_cap (ENat.natCast_le_natCast.mpr (by omega)) η x
  have hstep : carrierLoad (k : ℕ∞) η x ≤ carrierLoad ((k - 1 : ℕ) : ℕ∞) η x + 1 :=
    carrierLoad_coe_le_pred_add_one hk η x
  have hmono' : carrierLoad ((k - 1 : ℕ) : ℕ∞) η (x + 1) ≤ carrierLoad (k : ℕ∞) η (x + 1) :=
    carrierLoad_mono_cap (ENat.natCast_le_natCast.mpr (by omega)) η (x + 1)
  rw [seatLoad_of_pos hk η (x + 1), seatLoad_of_pos hk η x]
  cases hη : η (x + 1)
  · simp only [Bool.toNat_false, Nat.cast_zero, zero_mul, add_zero, sub_zero, one_mul]
    by_cases hzero : carrierLoad ((k - 1 : ℕ) : ℕ∞) η x = 0
    · have hall0 := (carrierLoad_coe_eq_zero_iff_seatLoad_eq_zero (k - 1) η x).mp hzero
      have hprod : (∏ l ∈ Finset.Icc 1 (k - 1), (1 - (seatLoad l η x : ℤ))) = 1 := by
        calc (∏ l ∈ Finset.Icc 1 (k - 1), (1 - (seatLoad l η x : ℤ)))
            = ∏ l ∈ Finset.Icc 1 (k - 1), (1 : ℤ) :=
              Finset.prod_congr rfl fun l hl ↦ by simp [hall0 l hl]
          _ = 1 := Finset.prod_const_one
      rw [hprod, mul_one, carrierLoad_succ, carrierLoad_succ]
      simp only [hη, Bool.false_eq_true, ↓reduceIte, hzero]; omega
    · obtain ⟨l, hl, hlne⟩ : ∃ l ∈ Finset.Icc 1 (k - 1), seatLoad l η x ≠ 0 := by
        by_contra hno; push Not at hno
        exact hzero ((carrierLoad_coe_eq_zero_iff_seatLoad_eq_zero (k - 1) η x).mpr hno)
      have hl1 : seatLoad l η x = 1 := by
        rcases seatLoad_eq_zero_or_one l η x with h0 | h1
        · exact absurd h0 hlne
        · exact h1
      have hprod := Finset.prod_eq_zero (f := fun j ↦ (1 - (seatLoad j η x : ℤ))) hl (by simp [hl1])
      rw [hprod, mul_zero, sub_zero, carrierLoad_succ, carrierLoad_succ]
      simp only [hη, Bool.false_eq_true, ↓reduceIte]; omega
  · simp only [Bool.toNat_true, Nat.cast_one, one_mul, sub_self, zero_mul, sub_zero]
    by_cases hfull : carrierLoad ((k - 1 : ℕ) : ℕ∞) η x = k - 1
    · have hall1 := (carrierLoad_coe_eq_self_iff_seatLoad_eq_one (k - 1) η x).mp hfull
      have hprod : (∏ l ∈ Finset.Icc 1 (k - 1), (seatLoad l η x : ℤ)) = 1 := by
        calc (∏ l ∈ Finset.Icc 1 (k - 1), (seatLoad l η x : ℤ))
            = ∏ l ∈ Finset.Icc 1 (k - 1), (1 : ℤ) :=
              Finset.prod_congr rfl fun l hl ↦ by simp [hall1 l hl]
          _ = 1 := Finset.prod_const_one
      rw [hprod, mul_one, carrierLoad_succ, carrierLoad_succ]
      simp only [hη, ↓reduceIte, ENat.natCast_lt_natCast]; split_ifs <;> omega
    · obtain ⟨l, hl, hlne⟩ : ∃ l ∈ Finset.Icc 1 (k - 1), seatLoad l η x ≠ 1 := by
        by_contra hno; push Not at hno
        exact hfull ((carrierLoad_coe_eq_self_iff_seatLoad_eq_one (k - 1) η x).mpr hno)
      have hl0 : seatLoad l η x = 0 := by
        rcases seatLoad_eq_zero_or_one l η x with h0 | h1
        · exact h0
        · exact absurd h1 hlne
      have hprod := Finset.prod_eq_zero (f := fun j ↦ (seatLoad j η x : ℤ)) hl (by simp [hl0])
      rw [hprod, mul_zero, add_zero, carrierLoad_succ, carrierLoad_succ]
      simp only [hη, ↓reduceIte, ENat.natCast_lt_natCast]; split_ifs <;> omega

/-- Seat number configuration $\eta_k^\sigma(x) \in \{0, 1\}$: for $k \ge 1$ and $x \ge 1$,
`isSeat k .up η x` records that seat `k` transitions from `0` to `1` at site `x`, and
`isSeat k .down η x` records that seat `k` transitions from `1` to `0` at site `x` (returning
`false` at `k = 0` or `x = 0`). -/
def isSeat (k : ℕ) (σ : SeatPolarity) (η : BBSConfig) (x : ℕ) : Bool :=
  if k = 0 ∨ x = 0 then false
  else
    match σ with
    | .up => decide (seatLoad k η (x - 1) = 0 ∧ seatLoad k η x = 1)
    | .down => decide (seatLoad k η (x - 1) = 1 ∧ seatLoad k η x = 0)

theorem isSeat_def (k : ℕ) (σ : SeatPolarity) (η : BBSConfig) (x : ℕ) :
    isSeat k σ η x =
      if k = 0 ∨ x = 0 then false
      else
        match σ with
        | .up => decide (seatLoad k η (x - 1) = 0 ∧ seatLoad k η x = 1)
        | .down => decide (seatLoad k η (x - 1) = 1 ∧ seatLoad k η x = 0) := rfl

@[simp, grind =]
theorem isSeat_zero_seat (σ : SeatPolarity) (η : BBSConfig) (x : ℕ) :
    isSeat 0 σ η x = false := by simp [isSeat_def]

@[simp, grind =]
theorem isSeat_zero_pos (k : ℕ) (σ : SeatPolarity) (η : BBSConfig) :
    isSeat k σ η 0 = false := by simp [isSeat_def]

/-- Characterization of $(k, \uparrow)$-seats via the `0 → 1` transition of `seatLoad k`. -/
@[simp, grind =]
theorem isSeat_up_eq_true_iff {k x : ℕ} {η : BBSConfig} :
    isSeat k .up η x = true ↔ 1 ≤ k ∧ 1 ≤ x ∧ seatLoad k η (x - 1) = 0 ∧ seatLoad k η x = 1 := by
  rw [isSeat_def]
  split_ifs with h0
  · constructor
    · intro h; simp at h
    · rintro ⟨hk, hx, _, _⟩; omega
  · push Not at h0; simp only [decide_eq_true_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by omega, by omega, h1, h2⟩, fun ⟨_, _, h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Characterization of $(k, \downarrow)$-seats via the `1 → 0` transition of `seatLoad k`. -/
@[simp, grind =]
theorem isSeat_down_eq_true_iff {k x : ℕ} {η : BBSConfig} :
    isSeat k .down η x = true ↔ 1 ≤ k ∧ 1 ≤ x ∧ seatLoad k η (x - 1) = 1 ∧ seatLoad k η x = 0 := by
  rw [isSeat_def]
  split_ifs with h0
  · constructor
    · intro h; simp at h
    · rintro ⟨hk, hx, _, _⟩; omega
  · push Not at h0; simp only [decide_eq_true_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by omega, by omega, h1, h2⟩, fun ⟨_, _, h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Every $(k, \uparrow)$-seat occurs at a site occupied by a ball (`η x = true`). -/
theorem eta_eq_true_of_isSeat_up {k x : ℕ} {η : BBSConfig} (h : isSeat k .up η x = true) :
    η x = true := by
  obtain ⟨hk, hx, hprev, hcur⟩ := isSeat_up_eq_true_iff.mp h
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le' hx
  simp only [Nat.add_sub_cancel] at hprev
  have hdyn := seatLoad_succ_eq_dynamics hk η y
  rw [hprev, hcur] at hdyn
  cases hη : η (y + 1)
  · simp [hη] at hdyn
  · rfl

/-- Every $(k, \downarrow)$-seat occurs at an empty site (`η x = false`). -/
theorem eta_eq_false_of_isSeat_down {k x : ℕ} {η : BBSConfig} (h : isSeat k .down η x = true) :
    η x = false := by
  obtain ⟨hk, hx, hprev, hcur⟩ := isSeat_down_eq_true_iff.mp h
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le' hx
  simp only [Nat.add_sub_cancel] at hprev
  have hdyn := seatLoad_succ_eq_dynamics hk η y
  rw [hprev, hcur] at hdyn
  cases hη : η (y + 1)
  · rfl
  · simp [hη] at hdyn

/-- Seat `k` cannot be a $(k, \sigma)$-seat at site `x` when `x < k`. -/
theorem isSeat_eq_false_of_gt {k x : ℕ} {σ : SeatPolarity} {η : BBSConfig} (hk : x < k) :
    isSeat k σ η x = false := by
  cases σ
  · by_contra hne
    obtain ⟨_, _, _, hcur⟩ := isSeat_up_eq_true_iff.mp (Bool.eq_true_of_not_eq_false hne)
    have h0 := seatLoad_eq_zero_of_gt (k := k) (x := x) η hk
    omega
  · by_contra hne
    obtain ⟨_, _, hprev, _⟩ := isSeat_down_eq_true_iff.mp (Bool.eq_true_of_not_eq_false hne)
    have h0 := seatLoad_eq_zero_of_gt (k := k) (x := x - 1) η (by omega)
    omega

/-- At site `x + 1`, the integer step in `seatLoad k` equals `(isSeat k .up).toNat -
(isSeat k .down).toNat`. -/
theorem seatLoad_succ_sub_eq_isSeat (k : ℕ) (η : BBSConfig) (x : ℕ) :
    (seatLoad k η (x + 1) : ℤ) - (seatLoad k η x : ℤ) =
      ((isSeat k .up η (x + 1)).toNat : ℤ) - ((isSeat k .down η (x + 1)).toNat : ℤ) := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hprev := seatLoad_eq_zero_or_one k η x
    have hcur := seatLoad_eq_zero_or_one k η (x + 1)
    rw [isSeat_def, isSeat_def]
    simp only [hk, Nat.add_eq_zero_iff, one_ne_zero, and_false, or_self, ↓reduceIte,
      Nat.add_sub_cancel]
    rcases hprev with h0 | h1 <;> rcases hcur with h0' | h1'
    · simp [h0, h0']
    · simp [h0, h1']
    · simp [h1, h0']
    · simp [h1, h1']

/-- Cumulative seat difference identity
$\mathcal{W}_k(x) = \sum_{y=1}^x (\eta_k^\uparrow(y) - \eta_k^\downarrow(y))$. -/
theorem seatLoad_eq_sum_isSeat (k : ℕ) (η : BBSConfig) (x : ℕ) :
    (seatLoad k η x : ℤ) =
      ∑ y ∈ Finset.Icc 1 x,
        (((isSeat k .up η y).toNat : ℤ) - ((isSeat k .down η y).toNat : ℤ)) := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ← ih]
    have hstep := seatLoad_succ_sub_eq_isSeat k η x; omega

/-- Record indicator $r(x) \in \{0, 1\}$: a site $x$ is a record if $x = 0$, or if $x \ge 1$ is
empty (`η x = false`) and the infinite-capacity carrier arriving from $x - 1$ is empty
(`W_∞(x - 1) = 0`, equivalently `W_∞(x) = W_∞(x - 1) = 0`). -/
def isRecord (η : BBSConfig) : ℕ → Bool
  | 0 => true
  | x + 1 => !η (x + 1) && decide (carrierLoad ⊤ η x = 0)

theorem isRecord_def (η : BBSConfig) (x : ℕ) :
    isRecord η x =
      match x with
      | 0 => true
      | y + 1 => !η (y + 1) && decide (carrierLoad ⊤ η y = 0) := by cases x <;> rfl

@[simp, grind =] theorem isRecord_zero (η : BBSConfig) : isRecord η 0 = true := rfl

@[simp, grind =]
theorem isRecord_succ (η : BBSConfig) (x : ℕ) :
    isRecord η (x + 1) = (!η (x + 1) && decide (carrierLoad ⊤ η x = 0)) := rfl

/-- Characterization of positive records: for $x \ge 1$, `isRecord η x = true` iff
$W_\infty(x) = 0$ and $W_\infty(x - 1) = 0$. -/
theorem isRecord_pos_iff_carrierLoad_top_eq_zero {η : BBSConfig} {x : ℕ} (hx : 1 ≤ x) :
    isRecord η x = true ↔ carrierLoad ⊤ η x = 0 ∧ carrierLoad ⊤ η (x - 1) = 0 := by
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le' hx
  simp only [Nat.add_sub_cancel, isRecord_succ, carrierLoad_top_succ]
  cases η (y + 1)
  · simp only [Bool.not_false, Bool.true_and, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun h ↦ ⟨by simp [h], h⟩, fun ⟨_, h⟩ ↦ h⟩
  · simp

/-- Predicate characterizing $\Omega_r$: configurations possessing infinitely many positive record
sites. -/
def BBSConfig.HasInfinitelyManyRecords (η : BBSConfig) : Prop :=
  {x : ℕ | 1 ≤ x ∧ isRecord η x = true}.Infinite

theorem BBSConfig.hasInfinitelyManyRecords_def (η : BBSConfig) :
    η.HasInfinitelyManyRecords = {x : ℕ | 1 ≤ x ∧ isRecord η x = true}.Infinite := rfl

@[simp, grind =]
theorem BBSConfig.hasInfinitelyManyRecords_iff {η : BBSConfig} :
    η.HasInfinitelyManyRecords ↔ {x : ℕ | 1 ≤ x ∧ isRecord η x = true}.Infinite := Iff.rfl


end Papers.arxiv_2301_00132
