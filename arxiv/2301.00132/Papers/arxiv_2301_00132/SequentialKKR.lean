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

public import Papers.arxiv_2301_00132.RiggedConfigDefs

/-!
# Sequential KKR Dynamics and Crystal Local Energy

Defines the forward sequential KKR update `kkrStep`, prefix sequence `kkrSeq`, asymptotic limit
`kkr` on finite-ball configurations, and crystal local energy `crystalLocalEnergy`.
-/

@[expose] public section

namespace Papers.arxiv_2301_00132

/-! ### 3. Sequential KKR Dynamics, Stabilization, Inverse Step, and `kkrEquiv` -/

/-- One-step forward Kerov-Kirillov-Reshetikhin update `kkrStep rc x b`: when `rc` is admissible
at site `x`, leaves `rc` unchanged if `b = false`, and if `b = true` extends a row of maximal
singular length `k* = rc.maxSingularLen x` to `k* + 1`, drops the largest rigging entry at `k*`
(when `1 ≤ k*`), and appends the new vacancy at `k* + 1` (defaulting to `rc` outside the
admissible domain). -/
def kkrStep (rc : RiggedConfig) (x : ℕ) : Bool → RiggedConfig
  | false => rc
  | true =>
    if hadm : rc.IsAdmissibleAt x then
      let k := rc.maxSingularLen x
      let μ' := rc.shape.incrementCol k
      { shape := μ'
        riggings := fun l ↦
          if l = k + 1 then rc.riggings (k + 1) ++ [vacancy μ' (k + 1) (x + 1)]
          else if 1 ≤ k ∧ l = k then (rc.riggings k).dropLast
          else rc.riggings l
        riggings_zero := by
          rw [ite_eq_right (by omega : 0 ≠ k + 1), ite_eq_right (by omega : ¬(1 ≤ k ∧ 0 = k)),
            rc.riggings_zero]
        length_riggings := fun l _ ↦ by
          have hadd := rc.addable_maxSingularLen x
          dsimp only [μ', YoungDiagram.incrementCol]
          rw [PaperLib.YoungDiagram.rowMult_incrementCol hadd l]
          split_ifs
          · rw [List.length_append, List.length_singleton, rc.length_riggings_all]
          · rw [List.length_dropLast, rc.length_riggings_all]
          · exact rc.length_riggings_all l
        pairwise_le := fun l ↦ by
          have hadd := rc.addable_maxSingularLen x
          split_ifs
          · rw [List.pairwise_append]
            refine ⟨rc.pairwise_le (k + 1), List.pairwise_singleton _ _, fun r hr _ hb ↦ ?_⟩
            rw [List.mem_singleton] at hb; subst hb
            have hnotsing : ¬ rc.IsSingularRow (k + 1) x :=
              rc.not_isSingularRow_of_maxSingularLen_lt (Nat.lt_succ_self k)
            have hlt := lt_vacancy_of_not_isSingularRow hadm (by omega) hnotsing hr
            rw [vacancy_incrementCol hadd (k + 1) x, ite_eq_right (by omega : ¬ k + 1 ≤ k)]
            omega
          · exact (rc.pairwise_le k).sublist (List.dropLast_sublist _)
          · exact rc.pairwise_le l
        lower_bound := fun l hl1 r hr ↦ by
          split_ifs at hr with h1 h2
          · subst h1
            rw [List.mem_append, List.mem_singleton] at hr
            rcases hr with hr | rfl
            · exact rc.lower_bound (k + 1) (by omega) r hr
            · exact rc.lower_bound_vacancy_incrementCol_maxSingularLen hadm
          · exact rc.lower_bound l hl1 r (h2.2 ▸ List.dropLast_subset _ hr)
          · exact rc.lower_bound l hl1 r hr }
    else rc

/-- Updating with `b = false` leaves any rigged configuration unchanged. -/
@[simp, grind =]
theorem kkrStep_false (rc : RiggedConfig) (x : ℕ) : kkrStep rc x false = rc := rfl

/-- Outside the admissible domain, `kkrStep` returns `rc` unchanged. -/
theorem kkrStep_of_not_isAdmissibleAt {rc : RiggedConfig} {x : ℕ}
    (h : ¬ rc.IsAdmissibleAt x) (b : Bool) : kkrStep rc x b = rc := by
  cases b
  · rfl
  · unfold kkrStep
    exact dite_eq_right_of_eq_false (eq_false h)

theorem kkrStep_def (rc : RiggedConfig) (x : ℕ) (b : Bool) :
    kkrStep rc x b =
      if rc.IsAdmissibleAt x then
        if b then kkrStep rc x true else rc
      else rc := by
  by_cases hadm : rc.IsAdmissibleAt x
  · rw [ite_eq_left hadm]
    cases b <;> rfl
  · rw [ite_eq_right hadm, kkrStep_of_not_isAdmissibleAt hadm]

/-- Shape of `kkrStep rc x true` for an admissible rigged configuration `rc`. -/
@[grind =]
theorem kkrStep_true_shape {rc : RiggedConfig} {x : ℕ} (hadm : rc.IsAdmissibleAt x) :
    (kkrStep rc x true).shape = rc.shape.incrementCol (rc.maxSingularLen x) := by
  unfold kkrStep
  rw [dite_eq_left_of_eq_true (eq_true hadm)]

/-- Riggings of `kkrStep rc x true` for an admissible rigged configuration `rc`. -/
theorem kkrStep_true_riggings {rc : RiggedConfig} {x : ℕ} (hadm : rc.IsAdmissibleAt x) (l : ℕ) :
    (kkrStep rc x true).riggings l =
      let k := rc.maxSingularLen x
      if l = k + 1 then
        rc.riggings (k + 1) ++ [vacancy (rc.shape.incrementCol k) (k + 1) (x + 1)]
      else if 1 ≤ k ∧ l = k then (rc.riggings k).dropLast
      else rc.riggings l := by
  unfold kkrStep
  rw [dite_eq_left_of_eq_true (eq_true hadm)]

/-- Characterization of `kkrStep` on any admissible rigged configuration. -/
theorem kkrStep_of_isAdmissibleAt {rc : RiggedConfig} {x : ℕ} (hadm : rc.IsAdmissibleAt x)
    (b : Bool) :
    (kkrStep rc x b).shape =
      (if b then rc.shape.incrementCol (rc.maxSingularLen x) else rc.shape) ∧
    ∀ l, (kkrStep rc x b).riggings l =
      if b then
        let k := rc.maxSingularLen x
        if l = k + 1 then
          rc.riggings (k + 1) ++ [vacancy (rc.shape.incrementCol k) (k + 1) (x + 1)]
        else if 1 ≤ k ∧ l = k then (rc.riggings k).dropLast
        else rc.riggings l
      else rc.riggings l := by
  cases b
  · simp
  · exact ⟨kkrStep_true_shape hadm, fun l ↦ kkrStep_true_riggings hadm l⟩

/-- `kkrStep` preserves vacancy-admissibility when stepping from site `x` to `x + 1`. -/
theorem kkrStep_isAdmissibleAt {rc : RiggedConfig} {x : ℕ} (hadm : rc.IsAdmissibleAt x)
    (b : Bool) : (kkrStep rc x b).IsAdmissibleAt (x + 1) := by
  cases b
  · rw [kkrStep_false]; exact hadm.mono (Nat.le_succ x)
  · intro l hl1 r hr
    rw [kkrStep_true_riggings hadm l] at hr; rw [kkrStep_true_shape hadm]
    dsimp only at hr
    set k := rc.maxSingularLen x
    have hadd := rc.addable_maxSingularLen x
    split_ifs at hr with h1 h2
    · subst h1
      rw [List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · have hlt := lt_vacancy_of_not_isSingularRow hadm (by omega)
          (rc.not_isSingularRow_of_maxSingularLen_lt (lt_add_one k)) hr
        rw [vacancy_incrementCol hadd (k + 1) x, ite_eq_right (by omega : ¬ k + 1 ≤ k)]; omega
      · exact le_rfl
    · obtain ⟨hk1, hlk_eq⟩ := h2
      have hle := hadm k hk1 r (List.dropLast_subset _ hr)
      rw [hlk_eq, vacancy_incrementCol hadd k x, ite_eq_left le_rfl]; omega
    · rw [vacancy_incrementCol hadd l x]
      split_ifs with hlk
      · have hle := hadm l hl1 r hr; omega
      · have hlt := lt_vacancy_of_not_isSingularRow hadm hl1
          (rc.not_isSingularRow_of_maxSingularLen_lt (by omega)) hr
        omega

/-- At `b = false`, an admissible configuration has no singular rows at `x + 1`. -/
theorem minSingularLen_kkrStep_false {rc : RiggedConfig} {x : ℕ} (hadm : rc.IsAdmissibleAt x) :
    (kkrStep rc x false).minSingularLen (x + 1) = none := by
  rw [kkrStep_false, RiggedConfig.minSingularLen_eq_none_iff]
  intro k ⟨hk1, hlast⟩
  have hne : rc.riggings k ≠ [] := by intro h; simp [h] at hlast
  rw [List.getLast?_eq_getLast_of_ne_nil hne, Option.some.injEq] at hlast
  have hle := hadm k hk1 _ (List.getLast_mem hne)
  rw [hlast, vacancy_succ_pos] at hle; omega

/-- At `b = true`, the minimal singular row length of `kkrStep rc x true` at `x + 1` is uniquely
`rc.maxSingularLen x + 1`. -/
theorem minSingularLen_kkrStep_true {rc : RiggedConfig} {x : ℕ} (hadm : rc.IsAdmissibleAt x) :
    (kkrStep rc x true).minSingularLen (x + 1) = some (rc.maxSingularLen x + 1) := by
  rw [RiggedConfig.minSingularLen_eq_some_iff]
  set k := rc.maxSingularLen x
  have hadd := rc.addable_maxSingularLen x
  refine ⟨⟨by omega, ?_⟩, fun l hl ⟨hl1, hlast⟩ ↦ ?_⟩
  · rw [kkrStep_true_riggings hadm (k + 1), kkrStep_true_shape hadm]
    dsimp only; rw [ite_eq_left rfl, List.getLast?_concat]
  · rw [kkrStep_true_riggings hadm l, kkrStep_true_shape hadm] at hlast
    dsimp only at hlast
    change (if l = k + 1 then _ else if 1 ≤ k ∧ l = k then (rc.riggings k).dropLast
      else rc.riggings l).getLast? = some (vacancy (rc.shape.incrementCol k) l (x + 1)) at hlast
    rw [ite_eq_right (by omega : l ≠ k + 1), vacancy_incrementCol hadd l x,
      ite_eq_left (by omega : l ≤ k)] at hlast
    split_ifs at hlast with h2
    · obtain ⟨hk1, hlk_eq⟩ := h2
      have hne : (rc.riggings k).dropLast ≠ [] := by intro h; rw [h] at hlast; simp at hlast
      rw [List.getLast?_eq_getLast_of_ne_nil hne, Option.some.injEq, hlk_eq] at hlast
      have hle := hadm k hk1 _ (List.dropLast_subset _ (List.getLast_mem hne)); omega
    · have hne : rc.riggings l ≠ [] := by intro h; rw [h] at hlast; simp at hlast
      rw [List.getLast?_eq_getLast_of_ne_nil hne, Option.some.injEq] at hlast
      have hle := hadm l hl1 _ (List.getLast_mem hne); omega

/-- **Sequential Kerov-Kirillov-Reshetikhin trajectory** $(\mu(x), \mathbf{J}(x))$ for any
half-line configuration $\eta \in \Omega$, starting at `RiggedConfig.empty` at `x = 0` and
applying `kkrStep` with occupation `η (x + 1)` at each lattice step. -/
def kkrSeq (η : BBSConfig) : ℕ → RiggedConfig
  | 0 => .empty
  | x + 1 => kkrStep (kkrSeq η x) x (η (x + 1))

theorem kkrSeq_def (η : BBSConfig) (x : ℕ) :
    kkrSeq η x =
      match x with
      | 0 => .empty
      | y + 1 => kkrStep (kkrSeq η y) y (η (y + 1)) := by cases x <;> rfl

@[simp, grind =] theorem kkrSeq_zero (η : BBSConfig) : kkrSeq η 0 = .empty := rfl

@[simp, grind =]
theorem kkrSeq_succ (η : BBSConfig) (x : ℕ) :
    kkrSeq η (x + 1) = kkrStep (kkrSeq η x) x (η (x + 1)) := rfl

/-- Every state `kkrSeq η x` along the sequential KKR trajectory is admissible at site `x`. -/
theorem kkrSeq_isAdmissibleAt (η : BBSConfig) (x : ℕ) : (kkrSeq η x).IsAdmissibleAt x := by
  induction x with
  | zero => exact RiggedConfig.isAdmissibleAt_empty 0
  | succ x ih => exact kkrStep_isAdmissibleAt ih (η (x + 1))

/-- Prefix locality of `kkrSeq`: `(μ(x), J(x))` depends only on `η(1), ..., η(x)`. -/
theorem kkrSeq_congr {η₁ η₂ : BBSConfig} {x : ℕ}
    (h : ∀ y, 1 ≤ y → y ≤ x → η₁ y = η₂ y) :
    kkrSeq η₁ x = kkrSeq η₂ x := by
  induction x with
  | zero => rfl
  | succ x ih =>
    rw [kkrSeq_succ, kkrSeq_succ, ih (fun y hy1 hyx ↦ h y hy1 (by omega)),
      h (x + 1) (by omega) le_rfl]

/-- An empty box `η (x + 1) = false` leaves the KKR state unchanged. -/
theorem kkrSeq_eq_of_eta_eq_false {η : BBSConfig} {x : ℕ} (h : η (x + 1) = false) :
    kkrSeq η (x + 1) = kkrSeq η x := by
  rw [kkrSeq_succ, h, kkrStep_false]

/-- Total cell count of `(kkrSeq η x).shape` equals the number of balls in `[1, x]`. -/
theorem card_shape_kkrSeq (η : BBSConfig) (x : ℕ) :
    (kkrSeq η x).shape.card = ∑ y ∈ Finset.Icc 1 x, (η y).toNat := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [Finset.sum_Icc_succ_top (by omega), kkrSeq_succ]
    cases hη : η (x + 1)
    · simp [ih]
    · rw [kkrStep_true_shape (kkrSeq_isAdmissibleAt η x)]
      dsimp only [YoungDiagram.incrementCol]
      rw [PaperLib.YoungDiagram.card_incrementCol ((kkrSeq η x).addable_maxSingularLen x), ih,
        Bool.toNat_true]

/-- Stabilization of `kkrSeq` on $\Omega_{<\infty}$: if all sites strictly beyond `X` are vacant,
then `kkrSeq η x = kkrSeq η X` for all `x ≥ X`. -/
theorem kkrSeq_eq_of_forall_gt_eq_false {η : BBSConfig} {X x : ℕ}
    (hX : ∀ y, X < y → η y = false) (hx : X ≤ x) :
    kkrSeq η x = kkrSeq η X := by
  obtain ⟨d, rfl⟩ : ∃ d, x = X + d := ⟨x - X, by omega⟩
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ, kkrSeq_eq_of_eta_eq_false (hX (X + d + 1) (by omega)), ih (by omega)]

/-- **Asymptotic KKR rigged configuration** $(\mu, \mathbf{J}) = \lim_{x \to \infty} (\mu(x),
\mathbf{J}(x))$ associated to a finite-ball configuration $\eta \in \Omega_{<\infty}$. -/
noncomputable def kkr (η : BBSConfig) (h : η.HasFiniteBalls) : RiggedConfig :=
  kkrSeq η (BBSConfig.HasFiniteBalls.exists_forall_gt_eq_false.mp h).choose

theorem kkr_def (η : BBSConfig) (h : η.HasFiniteBalls) :
    kkr η h = kkrSeq η (BBSConfig.HasFiniteBalls.exists_forall_gt_eq_false.mp h).choose := rfl

/-- Cutoff-independence of `kkr`: for any `X` beyond which `η` has no balls,
`kkr η h = kkrSeq η X`. -/
theorem kkr_eq_kkrSeq_of_forall_gt_eq_false {η : BBSConfig} (h : η.HasFiniteBalls) {X : ℕ}
    (hX : ∀ y, X < y → η y = false) :
    kkr η h = kkrSeq η X := by
  rw [kkr_def]
  set X₀ := (BBSConfig.HasFiniteBalls.exists_forall_gt_eq_false.mp h).choose
  have hX₀ : ∀ y, X₀ < y → η y = false :=
    (BBSConfig.HasFiniteBalls.exists_forall_gt_eq_false.mp h).choose_spec
  have h1 := kkrSeq_eq_of_forall_gt_eq_false hX₀ (le_max_left X₀ X)
  have h2 := kkrSeq_eq_of_forall_gt_eq_false hX (le_max_right X₀ X)
  exact h1.symm.trans h2


/-! ### 5. Crystal Local Energy -/

/-- **Crystal local energy** $\tilde{H}(a, (k, \ell)) = \min\{a, k - \ell\}$ associated to the
tensor product of capacity-$1$ and capacity-$k$ Kirillov-Reshetikhin crystals. -/
def crystalLocalEnergy (a k l : ℕ) : ℕ :=
  min a (k - l)

theorem crystalLocalEnergy_def (a k l : ℕ) :
    crystalLocalEnergy a k l = min a (k - l) := rfl

@[simp, grind =]
theorem crystalLocalEnergy_zero_left (k l : ℕ) : crystalLocalEnergy 0 k l = 0 := by
  simp [crystalLocalEnergy_def]

/-- At carrier capacity `0`, the crystal local energy vanishes. -/
@[grind =] theorem crystalLocalEnergy_zero_cap (a l : ℕ) : crystalLocalEnergy a 0 l = 0 := by
  simp [crystalLocalEnergy_def]

@[simp, grind =]
theorem crystalLocalEnergy_of_le {a k l : ℕ} (hkl : k ≤ l) : crystalLocalEnergy a k l = 0 := by
  rw [crystalLocalEnergy_def, Nat.sub_eq_zero_of_le hkl, min_zero]

/-- **Crystal local energy equals sum of $(l, \uparrow)$-seats**: for every configuration
`η : BBSConfig`, capacity `k : ℕ`, and lattice site `x ≥ 1`,
$\tilde{H}(\eta(x), (k, W_k(x - 1))) = \sum_{\ell = 1}^k \eta_\ell^\uparrow(x)$. -/
theorem crystalLocalEnergy_eq_sum_isSeat_up (η : BBSConfig) (k : ℕ) {x : ℕ} (hx : 1 ≤ x) :
    crystalLocalEnergy (η x).toNat k (carrierLoad (k : ℕ∞) η (x - 1)) =
      ∑ l ∈ Finset.Icc 1 k, (isSeat l .up η x).toNat := by
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le' hx
  simp only [Nat.add_sub_cancel]
  cases hη : η (y + 1)
  · rw [Bool.toNat_false, crystalLocalEnergy_zero_left]
    symm
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    cases hs : isSeat l .up η (y + 1)
    · rfl
    · exact absurd (hη.symm.trans (eta_eq_true_of_isSeat_up hs)) Bool.false_ne_true
  · obtain ⟨l₀, hl₀1, _, hl₀⟩ := exists_isSeat_up_of_eta_eq_true (by omega) hη
    rw [Bool.toNat_true, crystalLocalEnergy_def]
    by_cases hl₀k : l₀ ≤ k
    · have hlt_cap : carrierLoad (k : ℕ∞) η y < k := by
        rw [carrierLoad_coe_eq_sum_seatLoad]
        have hl₀_zero : seatLoad l₀ η y = 0 := by simpa using (isSeat_up_eq_true_iff.mp hl₀).2.2.1
        have hlt_sum : ∑ j ∈ Finset.Icc 1 k, seatLoad j η y < ∑ j ∈ Finset.Icc 1 k, 1 :=
          Finset.sum_lt_sum (fun j _ ↦ seatLoad_le_one j η y)
            ⟨l₀, Finset.mem_Icc.mpr ⟨hl₀1, hl₀k⟩, by omega⟩
        rw [Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Icc] at hlt_sum; omega
      rw [Finset.sum_eq_single l₀]
      · simp only [hl₀, Bool.toNat_true]; omega
      · intro l _ hlne
        cases hs : isSeat l .up η (y + 1)
        · rfl
        · exact absurd (isSeat_unique hs hl₀).1 hlne
      · intro hnotmem; exact absurd (Finset.mem_Icc.mpr ⟨hl₀1, hl₀k⟩) hnotmem
    · have hfull : carrierLoad (k : ℕ∞) η y = k := by
        rw [carrierLoad_coe_eq_sum_seatLoad]
        calc ∑ j ∈ Finset.Icc 1 k, seatLoad j η y
            = ∑ j ∈ Finset.Icc 1 k, 1 := Finset.sum_congr rfl fun j hj ↦ by
              rw [Finset.mem_Icc] at hj
              simpa using seatLoad_pred_eq_one_of_isSeat_up hl₀ hj.1 (by omega)
          _ = (Finset.Icc 1 k).card := by simp
          _ = k := by rw [Nat.card_Icc]; omega
      rw [hfull, Nat.sub_self, min_zero]
      symm
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      rw [Finset.mem_Icc] at hl
      cases hs : isSeat l .up η (y + 1)
      · rfl
      · have heq := (isSeat_unique hs hl₀).1; omega


end Papers.arxiv_2301_00132
