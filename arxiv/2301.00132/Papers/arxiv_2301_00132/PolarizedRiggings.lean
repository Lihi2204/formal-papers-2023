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

public import Papers.arxiv_2301_00132.InterlacingSeq

/-!
# Polarized Energies, Vacancies, and Last-Seat Riggings

Defines polarized energies `polarizedEnergy`, polarized vacancies `polarizedVacancy`,
`polarizedRiggings`, and `lastSeatTime`, proving post-seat monotonicity and explicit last-seat
rigging representations.
-/

@[expose] public section

namespace Papers.arxiv_2301_00132

/-! ### 3. Polarized Energies, Vacancies, and Post-Seat Monotonicity -/

/-- Polarized $k$-energy $E_k^\sigma(x) = (\mu^\sigma(x)).\mathrm{colPrefixSum}(k)$. -/
noncomputable def polarizedEnergy (σ : SeatPolarity) (k : ℕ) (η : BBSConfig) (x : ℕ) : ℕ :=
  (interlacingDiag σ η x).colPrefixSum k

theorem polarizedEnergy_def (σ : SeatPolarity) (k : ℕ) (η : BBSConfig) (x : ℕ) :
    polarizedEnergy σ k η x = (interlacingDiag σ η x).colPrefixSum k := rfl
@[simp, grind =] theorem polarizedEnergy_zero_seat (σ : SeatPolarity) (η : BBSConfig) (x : ℕ) :
    polarizedEnergy σ 0 η x = 0 := by simp [polarizedEnergy_def]
@[simp, grind =] theorem polarizedEnergy_zero_pos (σ : SeatPolarity) (k : ℕ) (η : BBSConfig) :
    polarizedEnergy σ k η 0 = 0 := by simp [polarizedEnergy_def]

/-- Polarized $k$-vacancy $p_k^\sigma(x) = x - 2 E_k^\sigma(x)$. -/
noncomputable def polarizedVacancy (σ : SeatPolarity) (k : ℕ) (η : BBSConfig) (x : ℕ) : ℤ :=
  vacancy (interlacingDiag σ η x) k x

theorem polarizedVacancy_def (σ : SeatPolarity) (k : ℕ) (η : BBSConfig) (x : ℕ) :
    polarizedVacancy σ k η x = vacancy (interlacingDiag σ η x) k x := rfl
@[simp, grind =] theorem polarizedVacancy_zero_seat (σ : SeatPolarity) (η : BBSConfig) (x : ℕ) :
    polarizedVacancy σ 0 η x = (x : ℤ) := by simp [polarizedVacancy_def]
@[simp, grind =] theorem polarizedVacancy_zero_pos (σ : SeatPolarity) (k : ℕ) (η : BBSConfig) :
    polarizedVacancy σ k η 0 = 0 := by simp [polarizedVacancy_def]

/-- Seat-sum representation $E_k^\sigma(x) = \sum_{l=1}^k \sum_{y=1}^x \eta_l^\sigma(y)$. -/
theorem polarizedEnergy_eq_sum_seatCount (σ : SeatPolarity) (k : ℕ) (η : BBSConfig) (x : ℕ) :
    polarizedEnergy σ k η x = ∑ l ∈ Finset.Icc 1 k, seatCount l σ η x := by
  rw [polarizedEnergy_def]; dsimp only [YoungDiagram.colPrefixSum]
  rw [PaperLib.YoungDiagram.colPrefixSum_def]
  refine Finset.sum_bij (fun m _ ↦ m + 1) ?_ (fun _ _ _ _ h ↦ by omega) ?_
    (fun m _ ↦ colLen_interlacingDiag_eq_seatCount_succ σ η x m)
  · intro m hm; rw [Finset.mem_range] at hm; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro l hl; rw [Finset.mem_Icc] at hl
    exact ⟨l - 1, Finset.mem_range.mpr (by omega), Nat.sub_add_cancel hl.1⟩

/-- Upward polarized vacancy decomposition: $p_k^\uparrow(x) = \xi_k(x) - W_k(x)$. -/
theorem polarizedVacancy_eq_effectivePos_sub (k : ℕ) (η : BBSConfig) (x : ℕ) :
    polarizedVacancy .up k η x = (effectivePos k η x : ℤ) - (carrierLoad (k : ℕ∞) η x : ℤ) := by
  rw [polarizedVacancy_def, vacancy_def, ← polarizedEnergy_def, polarizedEnergy_eq_sum_seatCount,
    effectivePos_def, Nat.cast_sub (sum_seatCount_le_pos k η x), carrierLoad_coe_eq_sum_seatLoad]
  simp only [Nat.cast_sum, Nat.cast_add]
  have h2 : 2 * (∑ l ∈ Finset.Icc 1 k, (seatCount l .up η x : ℤ)) =
      (∑ l ∈ Finset.Icc 1 k, ((seatCount l .up η x : ℤ) + (seatCount l .down η x : ℤ))) +
        ∑ l ∈ Finset.Icc 1 k, (seatLoad l η x : ℤ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by have := seatCount_up_sub_down_eq_seatLoad l η x; omega
  omega

/-- Downward polarized vacancy decomposition: $p_k^\downarrow(x) = \xi_k(x) + W_k(x)$. -/
theorem polarizedVacancy_down_eq_effectivePos_add (k : ℕ) (η : BBSConfig) (x : ℕ) :
    polarizedVacancy .down k η x = (effectivePos k η x : ℤ) + (carrierLoad (k : ℕ∞) η x : ℤ) := by
  rw [polarizedVacancy_def, vacancy_def, ← polarizedEnergy_def, polarizedEnergy_eq_sum_seatCount,
    effectivePos_def, Nat.cast_sub (sum_seatCount_le_pos k η x), carrierLoad_coe_eq_sum_seatLoad]
  simp only [Nat.cast_sum, Nat.cast_add]
  have h2 : 2 * (∑ l ∈ Finset.Icc 1 k, (seatCount l .down η x : ℤ)) +
      ∑ l ∈ Finset.Icc 1 k, (seatLoad l η x : ℤ) =
        ∑ l ∈ Finset.Icc 1 k, ((seatCount l .up η x : ℤ) + (seatCount l .down η x : ℤ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by have := seatCount_up_sub_down_eq_seatLoad l η x; omega
  omega

private theorem effectivePos_sub_eq_sum_Icc {x x' K : ℕ} (k : ℕ) (η : BBSConfig)
    (hx : x ≤ x') (hK : x' ≤ K) :
    effectivePos k η x' - effectivePos k η x =
      ∑ y ∈ Finset.Icc (x + 1) x',
        ((∑ l ∈ Finset.Icc (k + 1) K, ((isSeat l .up η y).toNat + (isSeat l .down η y).toNat)) +
          (isRecord η y).toNat) := by
  have hunion : Finset.Icc 1 x' = Finset.Icc 1 x ∪ Finset.Icc (x + 1) x' := by
    ext y; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 x) (Finset.Icc (x + 1) x') := by
    rw [Finset.disjoint_left]; intro y hy1 hy2; simp only [Finset.mem_Icc] at hy1 hy2; omega
  have hseats : ∀ z : ℕ, ∑ l ∈ Finset.Icc (k + 1) K, (seatCount l .up η z + seatCount l .down η z) =
      ∑ y ∈ Finset.Icc 1 z,
        ∑ l ∈ Finset.Icc (k + 1) K, ((isSeat l .up η y).toNat + (isSeat l .down η y).toNat) := by
    intro z; rw [← Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [seatCount_def, seatCount_def, ← Finset.sum_add_distrib]
  have hx_eq := effectivePos_eq_sum_gt_add_record k η (hx.trans hK)
  have hx'_eq := effectivePos_eq_sum_gt_add_record k η hK
  rw [hseats x, ← Finset.sum_add_distrib] at hx_eq
  rw [hseats x', ← Finset.sum_add_distrib, hunion, Finset.sum_union hdisj, ← hx_eq] at hx'_eq
  omega

/-- At a $(k, \uparrow)$-seat $x$, $p_k^\uparrow(x) = \xi_k(x) - k$. -/
theorem polarizedVacancy_up_of_isSeat {k x : ℕ} {η : BBSConfig} (h : isSeat k .up η x = true) :
    polarizedVacancy .up k η x = (effectivePos k η x : ℤ) - (k : ℤ) := by
  rw [polarizedVacancy_eq_effectivePos_sub, carrierLoad_coe_eq_sum_seatLoad]
  have hsum : ∑ l ∈ Finset.Icc 1 k, seatLoad l η x = k :=
    (Finset.sum_congr rfl fun l hl ↦
      seatLoad_eq_one_of_isSeat_up h (Finset.mem_Icc.mp hl).1 (Finset.mem_Icc.mp hl).2).trans
      (by simp)
  rw [hsum]

/-- If $x$ is a $(k, \uparrow)$-seat, then $p_k^\uparrow(x) \le p_k^\uparrow(x')$ for $x' \ge x$. -/
theorem polarizedVacancy_up_le_of_isSeat {k x x' : ℕ} {η : BBSConfig}
    (h : isSeat k .up η x = true) (hx : x ≤ x') :
    polarizedVacancy .up k η x ≤ polarizedVacancy .up k η x' := by
  rw [polarizedVacancy_up_of_isSeat h, polarizedVacancy_eq_effectivePos_sub]
  have := effectivePos_mono_pos k η hx; have := carrierLoad_coe_le k η x'; omega

/-- Upward vacancy equality after a $(k, \uparrow)$-seat: $p_k^\uparrow(x) = p_k^\uparrow(x') \iff
\xi_k(x) = \xi_k(x') \land W_k(x') = k$. -/
theorem polarizedVacancy_up_eq_iff_of_isSeat {k x x' : ℕ} {η : BBSConfig}
    (h : isSeat k .up η x = true) (hx : x ≤ x') :
    polarizedVacancy .up k η x = polarizedVacancy .up k η x' ↔
      effectivePos k η x = effectivePos k η x' ∧ carrierLoad (k : ℕ∞) η x' = k := by
  rw [polarizedVacancy_up_of_isSeat h, polarizedVacancy_eq_effectivePos_sub]
  have := effectivePos_mono_pos k η hx; have := carrierLoad_coe_le k η x'; omega

/-- Seat-and-record sum characterization of upward vacancy equality ($K \ge x' \ge x$). -/
theorem polarizedVacancy_up_eq_iff_sum_of_isSeat {k x x' K : ℕ} {η : BBSConfig}
    (h : isSeat k .up η x = true) (hx : x ≤ x') (hK : x' ≤ K) :
    polarizedVacancy .up k η x = polarizedVacancy .up k η x' ↔
      (∑ y ∈ Finset.Icc (x + 1) x',
          ((∑ l ∈ Finset.Icc (k + 1) K, ((isSeat l .up η y).toNat + (isSeat l .down η y).toNat)) +
            (isRecord η y).toNat) = 0) ∧
        ∑ l ∈ Finset.Icc 1 k, seatLoad l η x' = k := by
  rw [polarizedVacancy_up_eq_iff_of_isSeat h hx, ← carrierLoad_coe_eq_sum_seatLoad]
  have := effectivePos_mono_pos k η hx; have := effectivePos_sub_eq_sum_Icc k η hx hK; omega

/-- At a $(k, \downarrow)$-seat $x$, $p_k^\downarrow(x) = \xi_k(x)$. -/
theorem polarizedVacancy_down_of_isSeat {k x : ℕ} {η : BBSConfig} (h : isSeat k .down η x = true) :
    polarizedVacancy .down k η x = (effectivePos k η x : ℤ) := by
  rw [polarizedVacancy_down_eq_effectivePos_add, carrierLoad_coe_eq_sum_seatLoad,
    Finset.sum_eq_zero (fun l hl ↦
      seatLoad_eq_zero_of_isSeat_down h (Finset.mem_Icc.mp hl).1 (Finset.mem_Icc.mp hl).2)]
  simp

/-- If $x$ is a $(k, \downarrow)$-seat, then $p_k^\downarrow(x) \le p_k^\downarrow(x')$ for
$x' \ge x$. -/
theorem polarizedVacancy_down_le_of_isSeat {k x x' : ℕ} {η : BBSConfig}
    (h : isSeat k .down η x = true) (hx : x ≤ x') :
    polarizedVacancy .down k η x ≤ polarizedVacancy .down k η x' := by
  rw [polarizedVacancy_down_of_isSeat h, polarizedVacancy_down_eq_effectivePos_add]
  have := effectivePos_mono_pos k η hx; omega

/-- Downward vacancy equality after a $(k, \downarrow)$-seat: $p_k^\downarrow(x) =
p_k^\downarrow(x') \iff \xi_k(x) = \xi_k(x') \land W_k(x') = 0$. -/
theorem polarizedVacancy_down_eq_iff_of_isSeat {k x x' : ℕ} {η : BBSConfig}
    (h : isSeat k .down η x = true) (hx : x ≤ x') :
    polarizedVacancy .down k η x = polarizedVacancy .down k η x' ↔
      effectivePos k η x = effectivePos k η x' ∧ carrierLoad (k : ℕ∞) η x' = 0 := by
  rw [polarizedVacancy_down_of_isSeat h, polarizedVacancy_down_eq_effectivePos_add]
  have := effectivePos_mono_pos k η hx; omega

/-- Seat-and-record sum characterization of downward vacancy equality ($K \ge x' \ge x$). -/
theorem polarizedVacancy_down_eq_iff_sum_of_isSeat {k x x' K : ℕ} {η : BBSConfig}
    (h : isSeat k .down η x = true) (hx : x ≤ x') (hK : x' ≤ K) :
    polarizedVacancy .down k η x = polarizedVacancy .down k η x' ↔
      (∑ y ∈ Finset.Icc (x + 1) x',
          ((∑ l ∈ Finset.Icc (k + 1) K, ((isSeat l .up η y).toNat + (isSeat l .down η y).toNat)) +
            (isRecord η y).toNat) = 0) ∧
        ∑ l ∈ Finset.Icc 1 k, seatLoad l η x' = 0 := by
  rw [polarizedVacancy_down_eq_iff_of_isSeat h hx, ← carrierLoad_coe_eq_sum_seatLoad]
  have := effectivePos_mono_pos k η hx; have := effectivePos_sub_eq_sum_Icc k η hx hK; omega

/-! ### 4. Refined Polarized Riggings, Last-Seat Times, and Singular Rows -/

private theorem sup_filter_isSeat_eq_zero {σ : SeatPolarity} {η : BBSConfig} {x : ℕ}
    (h : ∀ m, isSeat m σ η (x + 1) = false) :
    ((Finset.Icc 1 (x + 1)).filter fun m ↦ isSeat m σ η (x + 1) = true).sup id = 0 := by
  have hemp : ((Finset.Icc 1 (x + 1)).filter fun m ↦ isSeat m σ η (x + 1) = true) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun m _ ↦ by simp [h m]
  rw [hemp]; rfl

private theorem sup_filter_isSeat_eq {m x : ℕ} {σ : SeatPolarity} {η : BBSConfig}
    (h : isSeat m σ η (x + 1) = true) :
    ((Finset.Icc 1 (x + 1)).filter fun l ↦ isSeat l σ η (x + 1) = true).sup id = m := by
  have hm1 : 1 ≤ m := by
    cases σ <;> [exact (isSeat_up_eq_true_iff.mp h).1; exact (isSeat_down_eq_true_iff.mp h).1]
  have hmx : m ≤ x + 1 := by
    by_contra hgt; exact Bool.false_ne_true ((isSeat_eq_false_of_gt (by omega)).symm.trans h)
  have hsing : ((Finset.Icc 1 (x + 1)).filter fun l ↦ isSeat l σ η (x + 1) = true) = {m} := by
    ext l; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    exact ⟨fun ⟨_, hs⟩ ↦ (isSeat_unique hs h).1, fun hl ↦ hl ▸ ⟨⟨hm1, hmx⟩, h⟩⟩
  rw [hsing, Finset.sup_singleton, id_eq]

/-- Refined polarized rigging array $\mathbf{J}^\sigma(x) = (J_k^\sigma(x))_{k \in \mathbb{N}}$
constructed recursively along sites $x \ge 0$ by Cases 1, 2, and 3. -/
noncomputable def polarizedRiggings (σ : SeatPolarity) (η : BBSConfig) : ℕ → ℕ → List ℤ
  | 0 => fun _ ↦ []
  | x + 1 =>
    let J := polarizedRiggings σ η x
    match ((Finset.Icc 1 (x + 1)).filter fun m ↦ isSeat m σ η (x + 1) = true).sup id with
    | 0 => J
    | 1 => fun l ↦ if l = 1 then J 1 ++ [polarizedVacancy σ 1 η (x + 1)] else J l
    | k + 2 => fun l ↦
      if l = k + 2 then J (k + 2) ++ [polarizedVacancy σ (k + 2) η (x + 1)]
      else if l = k + 1 then (J (k + 1)).dropLast else J l

theorem polarizedRiggings_def (σ : SeatPolarity) (η : BBSConfig) (x k : ℕ) :
    polarizedRiggings σ η x k = match x with
      | 0 => []
      | y + 1 =>
        let J := polarizedRiggings σ η y
        (match ((Finset.Icc 1 (y + 1)).filter fun m ↦ isSeat m σ η (y + 1) = true).sup id with
        | 0 => J
        | 1 => fun l ↦ if l = 1 then J 1 ++ [polarizedVacancy σ 1 η (y + 1)] else J l
        | m + 2 => fun l ↦
          if l = m + 2 then J (m + 2) ++ [polarizedVacancy σ (m + 2) η (y + 1)]
          else if l = m + 1 then (J (m + 1)).dropLast else J l) k := by cases x <;> rfl

@[simp, grind =] theorem polarizedRiggings_zero_pos (σ : SeatPolarity) (η : BBSConfig) (k : ℕ) :
    polarizedRiggings σ η 0 k = [] := rfl
/-- Step recurrence for the polarized rigging list $J_k^\sigma(x + 1)$. -/
theorem polarizedRiggings_succ (σ : SeatPolarity) (η : BBSConfig) (x k : ℕ) :
    polarizedRiggings σ η (x + 1) k =
      let J := polarizedRiggings σ η x
      (match ((Finset.Icc 1 (x + 1)).filter fun m ↦ isSeat m σ η (x + 1) = true).sup id with
      | 0 => J
      | 1 => fun l ↦ if l = 1 then J 1 ++ [polarizedVacancy σ 1 η (x + 1)] else J l
      | m + 2 => fun l ↦
        if l = m + 2 then J (m + 2) ++ [polarizedVacancy σ (m + 2) η (x + 1)]
        else if l = m + 1 then (J (m + 1)).dropLast else J l) k := rfl

/-- Case 1 of `polarizedRiggings`: unchanged when no $(m, \sigma)$-seat occurs at $x + 1$. -/
theorem polarizedRiggings_succ_of_forall_isSeat_false {σ : SeatPolarity} {η : BBSConfig} {x : ℕ}
    (h : ∀ m, isSeat m σ η (x + 1) = false) (l : ℕ) :
    polarizedRiggings σ η (x + 1) l = polarizedRiggings σ η x l := by
  rw [polarizedRiggings_succ, sup_filter_isSeat_eq_zero h]

/-- Case 2 of `polarizedRiggings`: when $\eta_1^\sigma(x + 1) = 1$, append $p_1^\sigma(x + 1)$ to
$J_1^\sigma(x)$. -/
theorem polarizedRiggings_succ_of_isSeat_one {σ : SeatPolarity} {η : BBSConfig} {x : ℕ}
    (h : isSeat 1 σ η (x + 1) = true) (l : ℕ) :
    polarizedRiggings σ η (x + 1) l =
      if l = 1 then polarizedRiggings σ η x 1 ++ [polarizedVacancy σ 1 η (x + 1)]
      else polarizedRiggings σ η x l := by
  rw [polarizedRiggings_succ, sup_filter_isSeat_eq h]

/-- Case 3 of `polarizedRiggings`: when $\eta_{k+1}^\sigma(x + 1) = 1$ ($k \ge 1$), drop the last
entry of $J_k^\sigma(x)$ and append $p_{k+1}^\sigma(x + 1)$ to $J_{k+1}^\sigma(x)$. -/
theorem polarizedRiggings_succ_of_isSeat_succ {k x : ℕ} {σ : SeatPolarity} {η : BBSConfig}
    (hk : 1 ≤ k) (h : isSeat (k + 1) σ η (x + 1) = true) (l : ℕ) :
    polarizedRiggings σ η (x + 1) l =
      if l = k + 1 then polarizedRiggings σ η x (k + 1) ++ [polarizedVacancy σ (k + 1) η (x + 1)]
      else if l = k then (polarizedRiggings σ η x k).dropLast
      else polarizedRiggings σ η x l := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  rw [polarizedRiggings_succ, sup_filter_isSeat_eq h]

/-- Unified seat update for `polarizedRiggings` across Cases 2 and 3 ($k \ge 0$). -/
theorem polarizedRiggings_succ_of_isSeat {k x : ℕ} {σ : SeatPolarity} {η : BBSConfig}
    (h : isSeat (k + 1) σ η (x + 1) = true) (l : ℕ) :
    polarizedRiggings σ η (x + 1) l =
      if l = k + 1 then polarizedRiggings σ η x (k + 1) ++ [polarizedVacancy σ (k + 1) η (x + 1)]
      else if 1 ≤ k ∧ l = k then (polarizedRiggings σ η x k).dropLast
      else polarizedRiggings σ η x l := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · rw [polarizedRiggings_succ_of_isSeat_one h l]; by_cases hl1 : l = 1
    · rw [ite_eq_left hl1, ite_eq_left hl1]
    · rw [ite_eq_right hl1, ite_eq_right hl1, ite_eq_right (by omega)]
  · rw [polarizedRiggings_succ_of_isSeat_succ hkpos h l]; by_cases hl1 : l = k + 1
    · rw [ite_eq_left hl1, ite_eq_left hl1]
    · rw [ite_eq_right hl1, ite_eq_right hl1]; by_cases hlk : l = k
      · rw [ite_eq_left hlk, ite_eq_left ⟨hkpos, hlk⟩]
      · rw [ite_eq_right hlk, ite_eq_right (fun hc ↦ hlk hc.2)]

@[simp, grind =]
theorem polarizedRiggings_zero_seat (σ : SeatPolarity) (η : BBSConfig) (x : ℕ) :
    polarizedRiggings σ η x 0 = [] := by
  induction x with
  | zero => rfl
  | succ x ih =>
    by_cases hex : ∃ m, isSeat m σ η (x + 1) = true
    · obtain ⟨m, hm⟩ := hex
      have hm1 : 1 ≤ m := by
        cases σ <;> [exact (isSeat_up_eq_true_iff.mp hm).1; exact (isSeat_down_eq_true_iff.mp hm).1]
      rw [← Nat.sub_add_cancel hm1] at hm
      rw [polarizedRiggings_succ_of_isSeat hm 0, ite_eq_right (by omega),
        ite_eq_right (by omega), ih]
    · push Not at hex
      exact (polarizedRiggings_succ_of_forall_isSeat_false
        (fun m ↦ Bool.eq_false_iff.mpr (hex m)) 0).trans ih

/-- Last-seat time $t_k^\sigma(x, j) = \max \{1 \le y \le x \mid m_k^\sigma(y) = j \land
\eta_k^\sigma(y) = 1\}$, defined totally via `Finset.sup id`. -/
def lastSeatTime (k : ℕ) (σ : SeatPolarity) (η : BBSConfig) (x j : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter fun y ↦ seatMult k σ η y = j ∧ isSeat k σ η y = true).sup id

theorem lastSeatTime_def (k : ℕ) (σ : SeatPolarity) (η : BBSConfig) (x j : ℕ) :
    lastSeatTime k σ η x j =
      ((Finset.Icc 1 x).filter fun y ↦ seatMult k σ η y = j ∧ isSeat k σ η y = true).sup id := rfl

@[simp, grind =] theorem lastSeatTime_zero_pos (k : ℕ) (σ : SeatPolarity) (η : BBSConfig) (j : ℕ) :
    lastSeatTime k σ η 0 j = 0 := by simp [lastSeatTime_def]
@[simp, grind =] theorem lastSeatTime_zero_seat (σ : SeatPolarity) (η : BBSConfig) (x j : ℕ) :
    lastSeatTime 0 σ η x j = 0 := by simp [lastSeatTime_def]

private theorem exists_gt_seatMult_eq_succ_and_isSeat {k t z m : ℕ} {σ : SeatPolarity}
    {η : BBSConfig} (hk : 1 ≤ k) (htz : t ≤ z) (hlo : seatMult k σ η t ≤ m)
    (hhi : m + 1 ≤ seatMult k σ η z) :
    ∃ y, t < y ∧ y ≤ z ∧ seatMult k σ η y = m + 1 ∧ isSeat k σ η y = true := by
  induction z, htz using Nat.le_induction with
  | base => omega
  | succ w _ ih =>
    by_cases hw : m + 1 ≤ seatMult k σ η w
    · obtain ⟨y, hty, hyw, hmy, hsy⟩ := ih hw; exact ⟨y, hty, Nat.le_succ_of_le hyw, hmy, hsy⟩
    · have hstep := seatMult_succ_sub_eq hk σ η w
      have hku : isSeat k σ η (w + 1) = true := by
        cases hs : isSeat k σ η (w + 1) <;> [(rw [hs] at hstep; simp at hstep; omega); rfl]
      have hkp1 : isSeat (k + 1) σ η (w + 1) = false := by
        cases hs : isSeat (k + 1) σ η (w + 1) <;> [rfl; (have := (isSeat_unique hku hs).1; omega)]
      rw [hku, hkp1, Bool.toNat_true, Bool.toNat_false] at hstep
      exact ⟨w + 1, by omega, le_rfl, by omega, hku⟩

/-- Nonemptiness of the set of $(k, \sigma)$-seat sites attaining multiplicity $j$ in $[1, x]$
whenever $1 \le k$ and $1 \le j \le m_k^\sigma(x)$. -/
theorem nonempty_lastSeatTime_filter {k x j : ℕ} {σ : SeatPolarity} {η : BBSConfig}
    (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hj2 : j ≤ seatMult k σ η x) :
    ((Finset.Icc 1 x).filter fun y ↦ seatMult k σ η y = j ∧ isSeat k σ η y = true).Nonempty := by
  obtain ⟨y, hy0, hyx, hmy, hsy⟩ := exists_gt_seatMult_eq_succ_and_isSeat (σ := σ) (η := η) hk
    (Nat.zero_le x) (m := j - 1) (by simp) (by omega)
  exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hyx⟩, ⟨by omega, hsy⟩⟩⟩

/-- When $1 \le k$ and $1 \le j \le m_k^\sigma(x)$, `lastSeatTime` equals `Finset.max'`. -/
theorem lastSeatTime_eq_max' {k x j : ℕ} {σ : SeatPolarity} {η : BBSConfig}
    (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hj2 : j ≤ seatMult k σ η x) :
    lastSeatTime k σ η x j =
      ((Finset.Icc 1 x).filter fun y ↦ seatMult k σ η y = j ∧ isSeat k σ η y = true).max'
        (nonempty_lastSeatTime_filter hk hj1 hj2) := by
  set S := (Finset.Icc 1 x).filter fun y ↦ seatMult k σ η y = j ∧ isSeat k σ η y = true
  have hne := nonempty_lastSeatTime_filter hk hj1 hj2; rw [lastSeatTime_def]
  exact le_antisymm (Finset.sup_le fun y hy ↦ Finset.le_max' S y hy)
    (Finset.le_sup (f := id) (Finset.max'_mem S hne))

/-- Bounds and membership for `lastSeatTime` when $1 \le k$ and $1 \le j \le m_k^\sigma(x)$. -/
theorem lastSeatTime_mem {k x j : ℕ} {σ : SeatPolarity} {η : BBSConfig}
    (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hj2 : j ≤ seatMult k σ η x) :
    1 ≤ lastSeatTime k σ η x j ∧ lastSeatTime k σ η x j ≤ x ∧
      seatMult k σ η (lastSeatTime k σ η x j) = j ∧
      isSeat k σ η (lastSeatTime k σ η x j) = true := by
  rw [lastSeatTime_eq_max' hk hj1 hj2]
  have hmem := Finset.max'_mem _ (nonempty_lastSeatTime_filter hk hj1 hj2)
  rw [Finset.mem_filter, Finset.mem_Icc] at hmem; exact ⟨hmem.1.1, hmem.1.2, hmem.2.1, hmem.2.2⟩

/-- Maximality of `lastSeatTime`: any $y \le x$ with $m_k^\sigma(y) = j$ and $\eta_k^\sigma(y) = 1$
satisfies $y \le t_k^\sigma(x, j)$. -/
theorem le_lastSeatTime {k x j y : ℕ} {σ : SeatPolarity} {η : BBSConfig}
    (hyx : y ≤ x) (hmult : seatMult k σ η y = j) (hseat : isSeat k σ η y = true) :
    y ≤ lastSeatTime k σ η x j := by
  have hy1 : 1 ≤ y := by cases y with | zero => simp at hseat | succ _ => omega
  rw [lastSeatTime_def]
  exact Finset.le_sup (f := id)
    (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hy1, hyx⟩, hmult, hseat⟩)

/-- Strict monotonicity of `lastSeatTime` in $1 \le j_1 < j_2 \le m_k^\sigma(x)$. -/
theorem lastSeatTime_strictMono {k x j₁ j₂ : ℕ} {σ : SeatPolarity} {η : BBSConfig}
    (hk : 1 ≤ k) (hj1 : 1 ≤ j₁) (hlt : j₁ < j₂) (hj2 : j₂ ≤ seatMult k σ η x) :
    lastSeatTime k σ η x j₁ < lastSeatTime k σ η x j₂ := by
  have hstep : ∀ j, 1 ≤ j → j + 1 ≤ seatMult k σ η x →
      lastSeatTime k σ η x j < lastSeatTime k σ η x (j + 1) := fun j hj_lo hj_hi ↦ by
    obtain ⟨_, htx, hmt, _⟩ :=
      lastSeatTime_mem (σ := σ) (η := η) hk hj_lo (by omega : j ≤ seatMult k σ η x)
    obtain ⟨y, hty, hyx, hmy, hsy⟩ :=
      exists_gt_seatMult_eq_succ_and_isSeat hk htx (le_of_eq hmt) hj_hi
    exact lt_of_lt_of_le hty (le_lastSeatTime hyx hmy hsy)
  induction j₂, hlt using Nat.le_induction with
  | base => exact hstep j₁ hj1 hj2
  | succ m hm ih => exact lt_trans (ih (by omega)) (hstep m (by omega) hj2)

private theorem lastSeatTime_succ_of_isSeat_eq_false {k x : ℕ} {σ : SeatPolarity} {η : BBSConfig}
    (h : isSeat k σ η (x + 1) = false) (j : ℕ) :
    lastSeatTime k σ η (x + 1) j = lastSeatTime k σ η x j := by
  rw [lastSeatTime_def, lastSeatTime_def]; congr 1; ext y
  simp only [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun ⟨⟨hy1, hyx1⟩, hmy, hsy⟩ ↦ ⟨⟨hy1, ?_⟩, hmy, hsy⟩,
    fun ⟨⟨hy1, _⟩, hmy, hsy⟩ ↦ ⟨⟨hy1, by omega⟩, hmy, hsy⟩⟩
  rcases eq_or_lt_of_le hyx1 with rfl | hlt <;>
    [exact absurd (h.symm.trans hsy) Bool.false_ne_true; omega]

private theorem lastSeatTime_succ_of_isSeat_eq_true {k x : ℕ} {σ : SeatPolarity} {η : BBSConfig}
    (hk : 1 ≤ k) (h : isSeat k σ η (x + 1) = true) :
    seatMult k σ η (x + 1) = seatMult k σ η x + 1 ∧
      lastSeatTime k σ η (x + 1) (seatMult k σ η x + 1) = x + 1 ∧
      ∀ j, j ≠ seatMult k σ η x + 1 →
        lastSeatTime k σ η (x + 1) j = lastSeatTime k σ η x j := by
  have hkp1 : isSeat (k + 1) σ η (x + 1) = false := by
    cases hs : isSeat (k + 1) σ η (x + 1) <;> [rfl; (have := (isSeat_unique h hs).1; omega)]
  have hstep := seatMult_succ_sub_eq hk σ η x
  rw [h, hkp1, Bool.toNat_true, Bool.toNat_false] at hstep
  have hmult_succ : seatMult k σ η (x + 1) = seatMult k σ η x + 1 := by omega
  refine ⟨hmult_succ, le_antisymm ?_ (le_lastSeatTime le_rfl hmult_succ h), fun j hjne ↦ ?_⟩
  · rw [lastSeatTime_def]
    exact Finset.sup_le fun y hy ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).2
  · rw [lastSeatTime_def, lastSeatTime_def]; congr 1; ext y
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun ⟨⟨hy1, hyx1⟩, hmy, hsy⟩ ↦ ⟨⟨hy1, ?_⟩, hmy, hsy⟩,
      fun ⟨⟨hy1, _⟩, hmy, hsy⟩ ↦ ⟨⟨hy1, by omega⟩, hmy, hsy⟩⟩
    rcases eq_or_lt_of_le hyx1 with rfl | hlt <;>
      [exact absurd (hmy.symm.trans hmult_succ) hjne; omega]

/-- Explicit seat-time formula for `polarizedRiggings`: $J_k^\sigma(x) =
(p_k^\sigma(t_k^\sigma(x, j)))_{j=1}^{m_k^\sigma(x)}$ for $k \ge 1$. -/
theorem polarizedRiggings_eq_map_lastSeatTime (σ : SeatPolarity) (η : BBSConfig) (x : ℕ)
    {k : ℕ} (hk : 1 ≤ k) :
    polarizedRiggings σ η x k =
      (List.range (seatMult k σ η x)).map fun j ↦
        polarizedVacancy σ k η (lastSeatTime k σ η x (j + 1)) := by
  revert k
  induction x with
  | zero => intro k _; simp
  | succ x ih =>
    intro k hk
    by_cases hex : ∃ m, isSeat m σ η (x + 1) = true
    · obtain ⟨m, hm⟩ := hex
      have hm1 : 1 ≤ m := by
        cases σ <;> [exact (isSeat_up_eq_true_iff.mp hm).1; exact (isSeat_down_eq_true_iff.mp hm).1]
      obtain ⟨k₀, rfl⟩ : ∃ k₀, m = k₀ + 1 := ⟨m - 1, (Nat.sub_add_cancel hm1).symm⟩
      rw [polarizedRiggings_succ_of_isSeat hm k]
      by_cases hkk1 : k = k₀ + 1
      · subst hkk1
        obtain ⟨hm_succ, hlast_top, hlast_lt⟩ := lastSeatTime_succ_of_isSeat_eq_true hk hm
        rw [ite_eq_left rfl, ih hk, hm_succ, List.range_succ, List.map_append, List.map_singleton,
          hlast_top]
        congr 1; exact List.map_congr_left fun j hj ↦ by
          rw [List.mem_range] at hj; rw [hlast_lt (j + 1) (by omega)]
      · rw [ite_eq_right hkk1]
        have hk_false : isSeat k σ η (x + 1) = false := by
          cases hs : isSeat k σ η (x + 1) <;> [rfl; exact absurd (isSeat_unique hs hm).1 hkk1]
        by_cases hkk0 : 1 ≤ k₀ ∧ k = k₀
        · obtain ⟨_, rfl⟩ := hkk0
          rw [ite_eq_left ⟨hk, rfl⟩, ih hk]
          have hstep := seatMult_succ_sub_eq hk σ η x
          rw [hk_false, hm, Bool.toNat_false, Bool.toNat_true] at hstep
          have hpos_m : 1 ≤ seatMult k σ η x := by
            rw [seatMult_eq_rowMult_interlacingDiag]
            exact PaperLib.YoungDiagram.pos_rowMult_of_lt_colLen_pred hk
              (colLen_lt_pred_of_isSeat_succ hk hm)
          have hm_dec : seatMult k σ η x = seatMult k σ η (x + 1) + 1 := by omega
          rw [hm_dec, List.range_succ, List.map_append, List.map_singleton, List.dropLast_concat]
          exact List.map_congr_left fun j _ ↦ by rw [lastSeatTime_succ_of_isSeat_eq_false hk_false]
        · rw [ite_eq_right hkk0, ih hk]
          have hkp1_false : isSeat (k + 1) σ η (x + 1) = false := by
            cases hs : isSeat (k + 1) σ η (x + 1)
            · rfl
            · have heq := (isSeat_unique hs hm).1; exact False.elim (hkk0 ⟨by omega, by omega⟩)
          have hstep := seatMult_succ_sub_eq hk σ η x
          rw [hk_false, hkp1_false, Bool.toNat_false] at hstep
          rw [show seatMult k σ η (x + 1) = seatMult k σ η x by omega]
          exact List.map_congr_left fun j _ ↦ by rw [lastSeatTime_succ_of_isSeat_eq_false hk_false]
    · push Not at hex
      have hall : ∀ m, isSeat m σ η (x + 1) = false := fun m ↦ Bool.eq_false_iff.mpr (hex m)
      rw [polarizedRiggings_succ_of_forall_isSeat_false hall k, ih hk]
      have hstep := seatMult_succ_sub_eq hk σ η x
      rw [hall k, hall (k + 1), Bool.toNat_false] at hstep
      rw [show seatMult k σ η (x + 1) = seatMult k σ η x by omega]
      exact List.map_congr_left fun j _ ↦ by rw [lastSeatTime_succ_of_isSeat_eq_false (hall k)]

/-- Entrywise indexing of `polarizedRiggings` ($1 \le k$, $j < m_k^\sigma(x)$). -/
theorem getElem?_polarizedRiggings {σ : SeatPolarity} {η : BBSConfig} {x k j : ℕ}
    (hk : 1 ≤ k) (hj : j < seatMult k σ η x) :
    (polarizedRiggings σ η x k)[j]? =
      some (polarizedVacancy σ k η (lastSeatTime k σ η x (j + 1))) := by
  rw [polarizedRiggings_eq_map_lastSeatTime σ η x hk, List.getElem?_map,
    List.getElem?_range hj, Option.map_some]


end Papers.arxiv_2301_00132
