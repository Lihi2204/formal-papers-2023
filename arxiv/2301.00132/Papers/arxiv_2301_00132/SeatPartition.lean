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

public import Papers.arxiv_2301_00132.Seats

/-!
# Fundamental Seat Identities and Site Partition

Establishes Lemma 3.1, site uniqueness and partition identities
(`existsUnique_isSeat_or_isRecord`, `sum_isSeat_add_isRecord`), and evolution seat-sum
formulas for finite and infinite capacities.
-/

@[expose] public section

namespace Papers.arxiv_2301_00132

/-! ### 4. Fundamental Lemmas and Identities (`\label{lem:1}` and Section 2.1) -/

/-- If `x` is a $(k, \uparrow)$-seat, then all seats `1 .. k` are occupied after visiting site `x`:
$\mathcal{W}_\ell(x) = 1$ for $1 \le \ell \le k$. -/
theorem seatLoad_eq_one_of_isSeat_up {k x l : ℕ} {η : BBSConfig}
    (h : isSeat k .up η x = true) (hl1 : 1 ≤ l) (hlk : l ≤ k) :
    seatLoad l η x = 1 := by
  obtain ⟨hk, hx, hprev, hcur⟩ := isSeat_up_eq_true_iff.mp h
  rcases eq_or_lt_of_le hlk with rfl | hlt
  · exact hcur
  · obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le' hx
    simp only [Nat.add_sub_cancel] at hprev
    have hdyn := seatLoad_succ_eq_dynamics hk η y
    have hη := eta_eq_true_of_isSeat_up h
    rw [hprev, hcur, hη] at hdyn
    simp only [Bool.toNat_true, Nat.cast_one, Nat.cast_zero, sub_zero, one_mul, zero_add, sub_self,
      zero_mul] at hdyn
    have hmem : l ∈ Finset.Icc 1 (k - 1) := Finset.mem_Icc.mpr ⟨hl1, by omega⟩
    have hlprev : seatLoad l η y = 1 := by
      rcases seatLoad_eq_zero_or_one l η y with h0 | h1
      · exfalso
        have hp0 := Finset.prod_eq_zero (f := fun j ↦ (seatLoad j η y : ℤ)) hmem (by simp [h0])
        omega
      · exact h1
    have hldyn := seatLoad_succ_eq_dynamics hl1 η y
    rw [hlprev, hη] at hldyn
    simp only [Bool.toNat_true, Nat.cast_one, sub_self, mul_zero, zero_mul, add_zero,
      sub_zero] at hldyn
    exact Int.ofNat.inj hldyn

/-- Cumulative form at a $(k, \uparrow)$-seat: if `isSeat k .up η x = true`, then
$\sum_{y=1}^x (\eta_\ell^\uparrow(y) - \eta_\ell^\downarrow(y)) = 1$ for all $1 \le \ell \le k$. -/
theorem sum_isSeat_sub_eq_one_of_isSeat_up {k x l : ℕ} {η : BBSConfig}
    (h : isSeat k .up η x = true) (hl1 : 1 ≤ l) (hlk : l ≤ k) :
    (∑ y ∈ Finset.Icc 1 x,
      (((isSeat l .up η y).toNat : ℤ) - ((isSeat l .down η y).toNat : ℤ))) = 1 := by
  rw [← seatLoad_eq_sum_isSeat, seatLoad_eq_one_of_isSeat_up h hl1 hlk]; rfl

/-- Before a $(k, \uparrow)$-seat at `x`, all strictly smaller seats `1 .. k - 1` were already
occupied at `x - 1`. -/
theorem seatLoad_pred_eq_one_of_isSeat_up {k x l : ℕ} {η : BBSConfig}
    (h : isSeat k .up η x = true) (hl1 : 1 ≤ l) (hlk : l < k) :
    seatLoad l η (x - 1) = 1 := by
  obtain ⟨hk, hx, hprev, hcur⟩ := isSeat_up_eq_true_iff.mp h
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le' hx
  simp only [Nat.add_sub_cancel] at hprev ⊢
  have hdyn := seatLoad_succ_eq_dynamics hk η y
  have hη := eta_eq_true_of_isSeat_up h
  rw [hprev, hcur, hη] at hdyn
  simp only [Bool.toNat_true, Nat.cast_one, Nat.cast_zero, sub_zero, one_mul, zero_add, sub_self,
    zero_mul] at hdyn
  have hmem : l ∈ Finset.Icc 1 (k - 1) := Finset.mem_Icc.mpr ⟨hl1, by omega⟩
  rcases seatLoad_eq_zero_or_one l η y with h0 | h1
  · exfalso
    have hp0 := Finset.prod_eq_zero (f := fun j ↦ (seatLoad j η y : ℤ)) hmem (by simp [h0])
    omega
  · exact h1

/-- If `x` is a $(k, \downarrow)$-seat, then all seats `1 .. k` are empty after visiting site `x`:
$\mathcal{W}_\ell(x) = 0$ for $1 \le \ell \le k$. -/
theorem seatLoad_eq_zero_of_isSeat_down {k x l : ℕ} {η : BBSConfig}
    (h : isSeat k .down η x = true) (hl1 : 1 ≤ l) (hlk : l ≤ k) :
    seatLoad l η x = 0 := by
  obtain ⟨hk, hx, hprev, hcur⟩ := isSeat_down_eq_true_iff.mp h
  rcases eq_or_lt_of_le hlk with rfl | hlt
  · exact hcur
  · obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le' hx
    simp only [Nat.add_sub_cancel] at hprev
    have hdyn := seatLoad_succ_eq_dynamics hk η y
    have hη := eta_eq_false_of_isSeat_down h
    rw [hprev, hcur, hη] at hdyn
    simp only [Bool.toNat_false, Nat.cast_zero, Nat.cast_one, zero_mul, add_zero, sub_zero,
      one_mul] at hdyn
    have hmem : l ∈ Finset.Icc 1 (k - 1) := Finset.mem_Icc.mpr ⟨hl1, by omega⟩
    have hlprev : seatLoad l η y = 0 := by
      rcases seatLoad_eq_zero_or_one l η y with h0 | h1
      · exact h0
      · exfalso
        have hp0 :=
          Finset.prod_eq_zero (f := fun j ↦ (1 - (seatLoad j η y : ℤ))) hmem (by simp [h1])
        omega
    have hldyn := seatLoad_succ_eq_dynamics hl1 η y
    rw [hlprev, hη] at hldyn
    simp only [Bool.toNat_false, Nat.cast_zero, zero_mul, mul_zero, add_zero, sub_zero] at hldyn
    exact Int.ofNat.inj hldyn

/-- Cumulative form at a $(k, \downarrow)$-seat: if `isSeat k .down η x = true`, then
$\sum_{y=1}^x (\eta_\ell^\uparrow(y) - \eta_\ell^\downarrow(y)) = 0$ for all $1 \le \ell \le k$. -/
theorem sum_isSeat_sub_eq_zero_of_isSeat_down {k x l : ℕ} {η : BBSConfig}
    (h : isSeat k .down η x = true) (hl1 : 1 ≤ l) (hlk : l ≤ k) :
    (∑ y ∈ Finset.Icc 1 x,
      (((isSeat l .up η y).toNat : ℤ) - ((isSeat l .down η y).toNat : ℤ))) = 0 := by
  rw [← seatLoad_eq_sum_isSeat, seatLoad_eq_zero_of_isSeat_down h hl1 hlk]; rfl

/-- Before a $(k, \downarrow)$-seat at `x`, all strictly smaller seats `1 .. k - 1` were already
empty at `x - 1`. -/
theorem seatLoad_pred_eq_zero_of_isSeat_down {k x l : ℕ} {η : BBSConfig}
    (h : isSeat k .down η x = true) (hl1 : 1 ≤ l) (hlk : l < k) :
    seatLoad l η (x - 1) = 0 := by
  obtain ⟨hk, hx, hprev, hcur⟩ := isSeat_down_eq_true_iff.mp h
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le' hx
  simp only [Nat.add_sub_cancel] at hprev ⊢
  have hdyn := seatLoad_succ_eq_dynamics hk η y
  have hη := eta_eq_false_of_isSeat_down h
  rw [hprev, hcur, hη] at hdyn
  simp only [Bool.toNat_false, Nat.cast_zero, Nat.cast_one, zero_mul, add_zero, sub_zero,
    one_mul] at hdyn
  have hmem : l ∈ Finset.Icc 1 (k - 1) := Finset.mem_Icc.mpr ⟨hl1, by omega⟩
  rcases seatLoad_eq_zero_or_one l η y with h0 | h1
  · exact h0
  · exfalso
    have hp0 :=
      Finset.prod_eq_zero (f := fun j ↦ (1 - (seatLoad j η y : ℤ))) hmem (by simp [h1])
    omega

/-- If `x` is a record (`isRecord η x = true`), then every seat `k` is empty after visiting site
`x`: $\mathcal{W}_k(x) = 0$. -/
theorem seatLoad_eq_zero_of_isRecord {k x : ℕ} {η : BBSConfig} (h : isRecord η x = true) :
    seatLoad k η x = 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · cases x with
    | zero => simp
    | succ y =>
      have htop := (isRecord_pos_iff_carrierLoad_top_eq_zero (by omega)).mp h
      have hle := carrierLoad_mono_cap (ℓ₁ := (k : ℕ∞)) (ℓ₂ := ⊤) le_top η (y + 1)
      rw [seatLoad_of_pos (by omega)]; omega

/-- Also at a positive record `x`, every seat was already empty at `x - 1`. -/
theorem seatLoad_pred_eq_zero_of_isRecord {k x : ℕ} {η : BBSConfig}
    (hx : 1 ≤ x) (h : isRecord η x = true) :
    seatLoad k η (x - 1) = 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · have htop := (isRecord_pos_iff_carrierLoad_top_eq_zero hx).mp h
    have hle := carrierLoad_mono_cap (ℓ₁ := (k : ℕ∞)) (ℓ₂ := ⊤) le_top η (x - 1)
    rw [seatLoad_of_pos (by omega)]; omega

/-- Cumulative form at a record: if `isRecord η x = true`, then
$\sum_{y=1}^x (\eta_k^\uparrow(y) - \eta_k^\downarrow(y)) = 0$ for all `k`. -/
theorem sum_isSeat_sub_eq_zero_of_isRecord {k x : ℕ} {η : BBSConfig} (h : isRecord η x = true) :
    (∑ y ∈ Finset.Icc 1 x,
      (((isSeat k .up η y).toNat : ℤ) - ((isSeat k .down η y).toNat : ℤ))) = 0 := by
  rw [← seatLoad_eq_sum_isSeat, seatLoad_eq_zero_of_isRecord h]; rfl

/-- At most one `(k, σ)` pair can have `isSeat k σ η x = true` at a given site `x`. -/
theorem isSeat_unique {k₁ k₂ x : ℕ} {σ₁ σ₂ : SeatPolarity} {η : BBSConfig}
    (h₁ : isSeat k₁ σ₁ η x = true) (h₂ : isSeat k₂ σ₂ η x = true) :
    k₁ = k₂ ∧ σ₁ = σ₂ := by
  have hσ : σ₁ = σ₂ := by
    cases σ₁ <;> cases σ₂
    · rfl
    · exact absurd ((eta_eq_false_of_isSeat_down h₂).symm.trans (eta_eq_true_of_isSeat_up h₁))
        Bool.false_ne_true
    · exact absurd ((eta_eq_false_of_isSeat_down h₁).symm.trans (eta_eq_true_of_isSeat_up h₂))
        Bool.false_ne_true
    · rfl
  subst hσ
  refine ⟨?_, rfl⟩
  cases σ₁
  · rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · obtain ⟨hk₁, _, _, _⟩ := isSeat_up_eq_true_iff.mp h₁
      have hp := seatLoad_pred_eq_one_of_isSeat_up h₂ hk₁ hlt; omega
    · rfl
    · obtain ⟨hk₂, _, _, _⟩ := isSeat_up_eq_true_iff.mp h₂
      have hp := seatLoad_pred_eq_one_of_isSeat_up h₁ hk₂ hgt; omega
  · rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · obtain ⟨hk₁, _, _, _⟩ := isSeat_down_eq_true_iff.mp h₁
      have hp := seatLoad_pred_eq_zero_of_isSeat_down h₂ hk₁ hlt; omega
    · rfl
    · obtain ⟨hk₂, _, _, _⟩ := isSeat_down_eq_true_iff.mp h₂
      have hp := seatLoad_pred_eq_zero_of_isSeat_down h₁ hk₂ hgt; omega

/-- A site cannot simultaneously be a `(k, σ)`-seat and a record. -/
theorem not_isRecord_of_isSeat {k x : ℕ} {σ : SeatPolarity} {η : BBSConfig}
    (h : isSeat k σ η x = true) : isRecord η x = false := by
  by_contra hne
  have hrec : isRecord η x = true := Bool.eq_true_of_not_eq_false hne
  cases σ
  · obtain ⟨_, _, _, hcur⟩ := isSeat_up_eq_true_iff.mp h
    have h0 := seatLoad_eq_zero_of_isRecord (k := k) hrec; omega
  · obtain ⟨_, hx, _, _⟩ := isSeat_down_eq_true_iff.mp h
    have h0 := seatLoad_pred_eq_zero_of_isRecord (k := k) hx hrec; omega

/-- Every occupied site `x ≥ 1` (`η x = true`) is a `(k, ↑)`-seat for a unique `1 ≤ k ≤ x`. -/
theorem exists_isSeat_up_of_eta_eq_true {η : BBSConfig} {x : ℕ} (hx : 1 ≤ x) (hη : η x = true) :
    ∃ k, 1 ≤ k ∧ k ≤ x ∧ isSeat k .up η x = true := by
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le' hx
  have hstep : carrierLoad ⊤ η (y + 1) = carrierLoad ⊤ η y + 1 := by simp [hη]
  rw [carrierLoad_top_eq_sum_seatLoad η (y + 1),
    carrierLoad_top_eq_sum_seatLoad_of_le (x := y) (K := y + 1) η (Nat.le_succ y)] at hstep
  have hex : ∃ k ∈ Finset.Icc 1 (y + 1), seatLoad k η y < seatLoad k η (y + 1) := by
    by_contra hno; push Not at hno
    have hle := Finset.sum_le_sum hno
    omega
  obtain ⟨k, hkmem, hklt⟩ := hex
  rw [Finset.mem_Icc] at hkmem
  have h0 : seatLoad k η y = 0 := by have h1 := seatLoad_le_one k η (y + 1); omega
  have h1 : seatLoad k η (y + 1) = 1 := by have hle := seatLoad_le_one k η (y + 1); omega
  refine ⟨k, hkmem.1, hkmem.2, isSeat_up_eq_true_iff.mpr ⟨hkmem.1, by omega, ?_, h1⟩⟩
  simpa using h0

/-- Every empty site `x ≥ 1` (`η x = false`) where the incoming carrier is non-empty (`!isRecord`)
is a `(k, ↓)`-seat for a unique `1 ≤ k ≤ x`. -/
theorem exists_isSeat_down_of_eta_eq_false_of_not_isRecord {η : BBSConfig} {x : ℕ} (hx : 1 ≤ x)
    (hη : η x = false) (hrec : isRecord η x = false) :
    ∃ k, 1 ≤ k ∧ k ≤ x ∧ isSeat k .down η x = true := by
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le' hx
  have hpos : 0 < carrierLoad ⊤ η y := by
    rw [isRecord_succ, hη] at hrec
    simp only [Bool.not_false, Bool.true_and, decide_eq_false_iff_not] at hrec; omega
  have hstep : carrierLoad ⊤ η (y + 1) + 1 = carrierLoad ⊤ η y := by
    rw [carrierLoad_top_succ]; simp [hη]; omega
  rw [carrierLoad_top_eq_sum_seatLoad η (y + 1),
    carrierLoad_top_eq_sum_seatLoad_of_le (x := y) (K := y + 1) η (Nat.le_succ y)] at hstep
  have hex : ∃ k ∈ Finset.Icc 1 (y + 1), seatLoad k η (y + 1) < seatLoad k η y := by
    by_contra hno; push Not at hno
    have hle := Finset.sum_le_sum hno
    omega
  obtain ⟨k, hkmem, hklt⟩ := hex
  rw [Finset.mem_Icc] at hkmem
  have h1 : seatLoad k η y = 1 := by have hle := seatLoad_le_one k η y; omega
  have h0 : seatLoad k η (y + 1) = 0 := by omega
  refine ⟨k, hkmem.1, hkmem.2, isSeat_down_eq_true_iff.mpr ⟨hkmem.1, by omega, ?_, h0⟩⟩
  simpa using h1

/-- Unique site classification: every positive site $x \ge 1$ is exclusively either a record or a
$(k, \sigma)$-seat for a unique pair $(k, \sigma)$. -/
theorem existsUnique_isSeat_or_isRecord (η : BBSConfig) {x : ℕ} (hx : 1 ≤ x) :
    (isRecord η x = true ∧ ∀ k σ, isSeat k σ η x = false) ∨
      (isRecord η x = false ∧ ∃! p : ℕ × SeatPolarity, isSeat p.1 p.2 η x = true) := by
  cases hrec : isRecord η x with
  | true =>
    left
    refine ⟨rfl, fun k σ ↦ ?_⟩
    by_contra hne
    have hs := not_isRecord_of_isSeat (Bool.eq_true_of_not_eq_false hne)
    exact Bool.false_ne_true (hs.symm.trans hrec)
  | false =>
    right
    refine ⟨rfl, ?_⟩
    cases hη : η x with
    | true =>
      obtain ⟨k, _, _, hk⟩ := exists_isSeat_up_of_eta_eq_true hx hη
      refine ⟨(k, .up), hk, fun ⟨k', σ'⟩ hk' ↦ ?_⟩
      obtain ⟨rfl, rfl⟩ := isSeat_unique hk' hk; rfl
    | false =>
      obtain ⟨k, _, _, hk⟩ := exists_isSeat_down_of_eta_eq_false_of_not_isRecord hx hη hrec
      refine ⟨(k, .down), hk, fun ⟨k', σ'⟩ hk' ↦ ?_⟩
      obtain ⟨rfl, rfl⟩ := isSeat_unique hk' hk; rfl

/-- Partition of `(η x).toNat` across `(k, ↑)`-seats: for any $x \ge 1$ and $K \ge x$,
$\sum_{k=1}^K \eta_k^\uparrow(x) = \eta(x)$. -/
theorem sum_isSeat_up_eq_eta_toNat (η : BBSConfig) {x K : ℕ} (hx : 1 ≤ x) (hK : x ≤ K) :
    (∑ k ∈ Finset.Icc 1 K, (isSeat k .up η x).toNat) = (η x).toNat := by
  cases hη : η x with
  | false =>
    simp only [Bool.toNat_false]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    cases hs : isSeat k .up η x with
    | false => rfl
    | true => exact absurd (hη.symm.trans (eta_eq_true_of_isSeat_up hs)) Bool.false_ne_true
  | true =>
    obtain ⟨k₀, hk₀1, hk₀x, hk₀⟩ := exists_isSeat_up_of_eta_eq_true hx hη
    have hmem : k₀ ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hk₀1, le_trans hk₀x hK⟩
    rw [Finset.sum_eq_single k₀]
    · simp [hk₀]
    · intro k _ hkne
      cases hs : isSeat k .up η x with
      | false => rfl
      | true => exact absurd (isSeat_unique hs hk₀).1 hkne
    · intro hnotmem; exact absurd hmem hnotmem

/-- Partition of empty non-record sites across `(k, ↓)`-seats: for any $x \ge 1$ and $K \ge x$,
$\sum_{k=1}^K \eta_k^\downarrow(x) + r(x) = 1 - \eta(x)$. -/
theorem sum_isSeat_down_add_isRecord (η : BBSConfig) {x K : ℕ} (hx : 1 ≤ x) (hK : x ≤ K) :
    (∑ k ∈ Finset.Icc 1 K, (isSeat k .down η x).toNat) + (isRecord η x).toNat =
      1 - (η x).toNat := by
  cases hη : η x with
  | true =>
    have hrec : isRecord η x = false := by
      obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le' hx; simp [isRecord_succ, hη]
    have hsum : (∑ k ∈ Finset.Icc 1 K, (isSeat k .down η x).toNat) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      cases hs : isSeat k .down η x with
      | false => rfl
      | true => exact absurd ((eta_eq_false_of_isSeat_down hs).symm.trans hη) Bool.false_ne_true
    simp [hsum, hrec]
  | false =>
    cases hrec : isRecord η x with
    | true =>
      have hsum : (∑ k ∈ Finset.Icc 1 K, (isSeat k .down η x).toNat) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        cases hs : isSeat k .down η x with
        | false => rfl
        | true => exact absurd ((not_isRecord_of_isSeat hs).symm.trans hrec) Bool.false_ne_true
      simp [hsum]
    | false =>
      obtain ⟨k₀, hk₀1, hk₀x, hk₀⟩ :=
        exists_isSeat_down_of_eta_eq_false_of_not_isRecord hx hη hrec
      have hmem : k₀ ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hk₀1, le_trans hk₀x hK⟩
      rw [Finset.sum_eq_single k₀]
      · simp [hk₀]
      · intro k _ hkne
        cases hs : isSeat k .down η x with
        | false => rfl
        | true => exact absurd (isSeat_unique hs hk₀).1 hkne
      · intro hnotmem; exact absurd hmem hnotmem

/-- Complete site partition: for every $x \ge 1$ and $K \ge x$,
$\sum_{k=1}^K (\eta_k^\uparrow(x) + \eta_k^\downarrow(x)) + r(x) = 1$. -/
theorem sum_isSeat_add_isRecord (η : BBSConfig) {x K : ℕ} (hx : 1 ≤ x) (hK : x ≤ K) :
    (∑ k ∈ Finset.Icc 1 K, ((isSeat k .up η x).toNat + (isSeat k .down η x).toNat)) +
      (isRecord η x).toNat = 1 := by
  rw [Finset.sum_add_distrib, sum_isSeat_up_eq_eta_toNat η hx hK]
  have hdown := sum_isSeat_down_add_isRecord η hx hK
  have hbd : (η x).toNat ≤ 1 := by cases η x <;> simp
  omega

/-- Finite-capacity BBS evolution expressed in terms of seats: for finite capacity `l` and any
$x \ge 1$, $K \ge \max(x, l)$,
$(T_l \eta)(x) = \sum_{k=1}^l \eta_k^\downarrow(x) + \sum_{k=l+1}^K \eta_k^\uparrow(x)$. -/
theorem bbsStep_coe_toNat_eq_sum_isSeat (l : ℕ) (η : BBSConfig) {x K : ℕ} (hx : 1 ≤ x)
    (hK : max x l ≤ K) :
    (bbsStep (l : ℕ∞) η x).toNat =
      (∑ k ∈ Finset.Icc 1 l, (isSeat k .down η x).toNat) +
        (∑ k ∈ Finset.Icc (l + 1) K, (isSeat k .up η x).toNat) := by
  have hcons := bbsStep_add_carrierLoad_eq (l : ℕ∞) η hx
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le' hx
  simp only [Nat.add_sub_cancel] at hcons
  have hW_cur := carrierLoad_coe_eq_sum_seatLoad l η (y + 1)
  have hW_prev := carrierLoad_coe_eq_sum_seatLoad l η y
  have hdiff : (carrierLoad (l : ℕ∞) η (y + 1) : ℤ) - (carrierLoad (l : ℕ∞) η y : ℤ) =
      (∑ k ∈ Finset.Icc 1 l, ((isSeat k .up η (y + 1)).toNat : ℤ)) -
        (∑ k ∈ Finset.Icc 1 l, ((isSeat k .down η (y + 1)).toNat : ℤ)) := by
    rw [hW_cur, hW_prev, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
    calc (∑ k ∈ Finset.Icc 1 l, ((seatLoad k η (y + 1) : ℤ) - (seatLoad k η y : ℤ)))
        = ∑ k ∈ Finset.Icc 1 l,
            (((isSeat k .up η (y + 1)).toNat : ℤ) - ((isSeat k .down η (y + 1)).toNat : ℤ)) :=
          Finset.sum_congr rfl fun k _ ↦ seatLoad_succ_sub_eq_isSeat k η y
      _ = (∑ k ∈ Finset.Icc 1 l, ((isSeat k .up η (y + 1)).toNat : ℤ)) -
            (∑ k ∈ Finset.Icc 1 l, ((isSeat k .down η (y + 1)).toNat : ℤ)) := by
          rw [Finset.sum_sub_distrib]
  have hxK : y + 1 ≤ K := le_trans (le_max_left _ _) hK
  have hsplit : (η (y + 1)).toNat =
      (∑ k ∈ Finset.Icc 1 l, (isSeat k .up η (y + 1)).toNat) +
        (∑ k ∈ Finset.Icc (l + 1) K, (isSeat k .up η (y + 1)).toNat) := by
    rw [← sum_isSeat_up_eq_eta_toNat η (by omega) hxK]
    have hunion : Finset.Icc 1 K = Finset.Icc 1 l ∪ Finset.Icc (l + 1) K := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 l) (Finset.Icc (l + 1) K) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
    rw [hunion, Finset.sum_union hdisj]
  have hsplitZ : ((η (y + 1)).toNat : ℤ) =
      (∑ k ∈ Finset.Icc 1 l, ((isSeat k .up η (y + 1)).toNat : ℤ)) +
        (∑ k ∈ Finset.Icc (l + 1) K, ((isSeat k .up η (y + 1)).toNat : ℤ)) := by
    exact_mod_cast hsplit
  have hcast : ((bbsStep (l : ℕ∞) η (y + 1)).toNat : ℤ) =
      (∑ k ∈ Finset.Icc 1 l, ((isSeat k .down η (y + 1)).toNat : ℤ)) +
        (∑ k ∈ Finset.Icc (l + 1) K, ((isSeat k .up η (y + 1)).toNat : ℤ)) := by omega
  exact Int.ofNat.inj (by simpa using hcast)

/-- Infinite-capacity BBS evolution equals the indicator that $x$ is a $(k, \downarrow)$-seat for
some $k \ge 1$: $(T\eta)(x) = \sum_{k=1}^K \eta_k^\downarrow(x)$ for any $K \ge x$. -/
theorem bbsStep_top_toNat_eq_sum_isSeat_down (η : BBSConfig) {x K : ℕ} (hx : 1 ≤ x) (hK : x ≤ K) :
    (bbsStep ⊤ η x).toNat = ∑ k ∈ Finset.Icc 1 K, (isSeat k .down η x).toNat := by
  have hstab : bbsStep ⊤ η x = bbsStep (K : ℕ∞) η x := by
    obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le' hx
    rw [bbsStep_top_succ, bbsStep_succ, carrierLoad_coe_eq_top_of_le η (by omega)]
    have hlt : (carrierLoad ⊤ η y : ℕ∞) < (K : ℕ∞) := by
      rw [ENat.natCast_lt_natCast]; have hbd := carrierLoad_le_pos ⊤ η y; omega
    have hnotle : ¬ (K : ℕ∞) ≤ (carrierLoad ⊤ η y : ℕ∞) := not_le_of_gt hlt
    cases η (y + 1) <;> simp [hnotle]
  rw [hstab, bbsStep_coe_toNat_eq_sum_isSeat K η hx (max_le hK le_rfl)]; simp

/-- Boolean characterization of $(T\eta)(x)$: $(T\eta)(x) = 1$ iff $x$ is a $(k, \downarrow)$-seat
for some $k \ge 1$. -/
theorem bbsStep_top_eq_true_iff_exists_isSeat_down {η : BBSConfig} {x : ℕ} :
    bbsStep ⊤ η x = true ↔ ∃ k, isSeat k .down η x = true := by
  cases x with
  | zero => simp
  | succ y =>
    have hsum := bbsStep_top_toNat_eq_sum_isSeat_down η (x := y + 1) (K := y + 1) (by omega) le_rfl
    constructor
    · intro htrue
      rw [htrue, Bool.toNat_true] at hsum
      obtain ⟨k, _, hk⟩ : ∃ k ∈ Finset.Icc 1 (y + 1), (isSeat k .down η (y + 1)).toNat ≠ 0 := by
        by_contra hno; push Not at hno
        have h0 := Finset.sum_eq_zero hno; omega
      refine ⟨k, ?_⟩
      cases hs : isSeat k .down η (y + 1)
      · simp [hs] at hk
      · rfl
    · rintro ⟨k, hk⟩
      have hkle : k ≤ y + 1 := by
        by_contra hgt
        have hf := isSeat_eq_false_of_gt (k := k) (x := y + 1) (σ := .down) (η := η) (by omega)
        exact Bool.false_ne_true (hf.symm.trans hk)
      obtain ⟨hk1, _, _, _⟩ := isSeat_down_eq_true_iff.mp hk
      have hmem : k ∈ Finset.Icc 1 (y + 1) := Finset.mem_Icc.mpr ⟨hk1, hkle⟩
      have hle : (isSeat k .down η (y + 1)).toNat ≤
          ∑ j ∈ Finset.Icc 1 (y + 1), (isSeat j .down η (y + 1)).toNat :=
        Finset.single_le_sum (fun j _ ↦ Nat.zero_le (isSeat j .down η (y + 1)).toNat) hmem
      simp only [hk, Bool.toNat_true] at hle
      cases hb : bbsStep ⊤ η (y + 1)
      · rw [hb, Bool.toNat_false] at hsum; omega
      · rfl


end Papers.arxiv_2301_00132
