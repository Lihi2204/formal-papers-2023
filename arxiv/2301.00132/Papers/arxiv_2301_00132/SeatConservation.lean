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

public import Papers.arxiv_2301_00132.SeatCounts

/-!
# Seat-Flip Theorem and Conservation Laws

Proves carrier-load complementarity, the
seat-flip theorem `isSeat_up_bbsStep_top`, and global seat conservation.
-/

@[expose] public section

namespace Papers.arxiv_2301_00132

/-! ### 3. Seat-Flip Theorem and Conservation Laws -/

private lemma prod_zero_one {s : Finset ℕ} {f : ℕ → ℤ} (hf : ∀ i ∈ s, f i = 0 ∨ f i = 1) :
    ∏ i ∈ s, f i = 0 ∨ ∏ i ∈ s, f i = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    rcases hf a (Finset.mem_insert_self a s) with hfa | hfa <;>
      rcases ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) with hp | hp <;> simp [hfa, hp]

private lemma prod_zero_one_bounds {s : Finset ℕ} {f g : ℕ → ℤ}
    (hf : ∀ i ∈ s, f i = 0 ∨ f i = 1) (hg : ∀ i ∈ s, g i = 0 ∨ g i = 1)
    (hle : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i = 0 ∨ ∏ i ∈ s, f i = 1) ∧ (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  refine ⟨prod_zero_one hf, ?_⟩
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hf_a := hf a (Finset.mem_insert_self a s)
    have hg_a := hg a (Finset.mem_insert_self a s)
    have hle_a := hle a (Finset.mem_insert_self a s)
    have ih_le := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hle i (Finset.mem_insert_of_mem hi))
    have hp := prod_zero_one (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have hq := prod_zero_one (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    rcases hf_a with hfa | hfa <;> rcases hg_a with hga | hga <;>
      rcases hp with hp0 | hp1 <;> rcases hq with hq0 | hq1 <;> simp_all

private lemma dual_seatLoad_succ_eq_dynamics {k : ℕ} (hk : 1 ≤ k) (η : BBSConfig) (x : ℕ) :
    (1 - (seatLoad k (bbsStep ⊤ η) (x + 1) : ℤ)) =
      (1 - (seatLoad k (bbsStep ⊤ η) x : ℤ)) +
        (1 - ((bbsStep ⊤ η (x + 1)).toNat : ℤ)) *
          (1 - (1 - (seatLoad k (bbsStep ⊤ η) x : ℤ))) *
          (∏ l ∈ Finset.Icc 1 (k - 1), (1 - (seatLoad l (bbsStep ⊤ η) x : ℤ))) -
        (1 - (1 - ((bbsStep ⊤ η (x + 1)).toNat : ℤ))) *
          (1 - (seatLoad k (bbsStep ⊤ η) x : ℤ)) *
          (∏ l ∈ Finset.Icc 1 (k - 1),
            (1 - (1 - (seatLoad l (bbsStep ⊤ η) x : ℤ)))) := by
  have hdyn := seatLoad_succ_eq_dynamics hk (bbsStep ⊤ η) x
  have hprod :
      (∏ l ∈ Finset.Icc 1 (k - 1), (1 - (1 - (seatLoad l (bbsStep ⊤ η) x : ℤ)))) =
        ∏ l ∈ Finset.Icc 1 (k - 1), (seatLoad l (bbsStep ⊤ η) x : ℤ) :=
    Finset.prod_congr rfl fun _ _ ↦ by omega
  rw [hprod, hdyn]
  rcases seatLoad_eq_zero_or_one k (bbsStep ⊤ η) x with hu | hu <;>
    cases bbsStep ⊤ η (x + 1) <;> simp [hu]

private lemma one_sub_bbsStep_top_toNat_of_not_isRecord {η : BBSConfig} {x : ℕ}
    (hrec : isRecord η (x + 1) = false) :
    1 - ((bbsStep ⊤ η (x + 1)).toNat : ℤ) = ((η (x + 1)).toNat : ℤ) := by
  rw [isRecord_succ] at hrec
  rw [bbsStep_top_succ]
  cases hη : η (x + 1)
  · simp only [hη, Bool.not_false, Bool.true_and, decide_eq_false_iff_not] at hrec
    have hpos : 0 < carrierLoad ⊤ η x := by omega
    simp [decide_eq_true hpos]
  · simp

/-- Domination of the seat carrier by the dual evolved carrier: for every seat `k` and site `x`,
$\mathcal{W}_k(x) + T\mathcal{W}_k(x) \le 1$, equivalently $1 - T\mathcal{W}_k(x) \ge
\mathcal{W}_k(x)$. -/
theorem seatLoad_add_seatLoad_bbsStep_top_le_one (k : ℕ) (η : BBSConfig) (x : ℕ) :
    seatLoad k η x + seatLoad k (bbsStep ⊤ η) x ≤ 1 := by
  revert k
  induction x with
  | zero => intro k; simp
  | succ x ih =>
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · cases hrec : isRecord η (x + 1) with
      | true =>
        rw [seatLoad_eq_zero_of_isRecord hrec, zero_add]
        exact seatLoad_le_one k (bbsStep ⊤ η) (x + 1)
      | false =>
        have hη_eq := one_sub_bbsStep_top_toNat_of_not_isRecord hrec
        have hdyn1 := seatLoad_succ_eq_dynamics hk η x
        have hdyn2 := dual_seatLoad_succ_eq_dynamics hk η x
        rw [hη_eq] at hdyn2
        have hle_k := ih k
        have hp_up := prod_zero_one_bounds (s := Finset.Icc 1 (k - 1))
          (f := fun l ↦ (seatLoad l η x : ℤ))
          (g := fun l ↦ 1 - (seatLoad l (bbsStep ⊤ η) x : ℤ))
          (fun l _ ↦ by rcases seatLoad_eq_zero_or_one l η x with h | h <;> simp [h])
          (fun l _ ↦ by rcases seatLoad_eq_zero_or_one l (bbsStep ⊤ η) x with h | h <;> simp [h])
          (fun l _ ↦ by have := ih l; omega)
        have hp_dn := prod_zero_one_bounds (s := Finset.Icc 1 (k - 1))
          (f := fun l ↦ 1 - (1 - (seatLoad l (bbsStep ⊤ η) x : ℤ)))
          (g := fun l ↦ 1 - (seatLoad l η x : ℤ))
          (fun l _ ↦ by rcases seatLoad_eq_zero_or_one l (bbsStep ⊤ η) x with h | h <;> simp [h])
          (fun l _ ↦ by rcases seatLoad_eq_zero_or_one l η x with h | h <;> simp [h])
          (fun l _ ↦ by have := ih l; omega)
        suffices hZ :
            (seatLoad k η (x + 1) : ℤ) ≤ 1 - (seatLoad k (bbsStep ⊤ η) (x + 1) : ℤ) by omega
        rw [hdyn1, hdyn2]
        rcases seatLoad_eq_zero_or_one k η x with hk_l | hk_l <;>
          rcases seatLoad_eq_zero_or_one k (bbsStep ⊤ η) x with htk_l | htk_l <;>
          cases η (x + 1) <;> simp only [hk_l, htk_l, Bool.toNat_false, Bool.toNat_true,
            Nat.cast_zero, Nat.cast_one] <;> omega

/-- Coincidence on record-free intervals after a $(k, \uparrow)$-seat: if `x'` is a
$(k, \uparrow)$-seat and no site in $(x', x]$ is a record, then $\mathcal{W}_l(y) +
T\mathcal{W}_l(y) = 1$ for all $x' \le y \le x$ and $1 \le l \le k$. -/
theorem seatLoad_add_seatLoad_bbsStep_top_eq_one_of_isSeat_up {k x' x y l : ℕ} {η : BBSConfig}
    (hseat : isSeat k .up η x' = true)
    (hrec : ∀ z, x' < z → z ≤ x → isRecord η z = false)
    (hy1 : x' ≤ y) (hy2 : y ≤ x) (hl1 : 1 ≤ l) (hl2 : l ≤ k) :
    seatLoad l η y + seatLoad l (bbsStep ⊤ η) y = 1 := by
  have hall : ∀ w, x' ≤ w → w ≤ x → ∀ j, 1 ≤ j → j ≤ k →
      seatLoad j η w + seatLoad j (bbsStep ⊤ η) w = 1 := by
    intro w hw1
    induction w, hw1 using Nat.le_induction with
    | base =>
      intro _ j hj1 hj2
      have h1 := seatLoad_eq_one_of_isSeat_up hseat hj1 hj2
      have hle := seatLoad_add_seatLoad_bbsStep_top_le_one j η x'; omega
    | succ m hm ih =>
      intro hm_succ j hj1 hj2
      have ihm := ih (by omega)
      have hdyn1 := seatLoad_succ_eq_dynamics hj1 η m
      have hdyn2 := dual_seatLoad_succ_eq_dynamics hj1 η m
      rw [one_sub_bbsStep_top_toNat_of_not_isRecord (hrec (m + 1) (by omega) hm_succ)] at hdyn2
      have hmj : (seatLoad j η m : ℤ) = 1 - (seatLoad j (bbsStep ⊤ η) m : ℤ) := by
        have := ihm j hj1 hj2; omega
      have hp1 : (∏ r ∈ Finset.Icc 1 (j - 1), (seatLoad r η m : ℤ)) =
          ∏ r ∈ Finset.Icc 1 (j - 1), (1 - (seatLoad r (bbsStep ⊤ η) m : ℤ)) :=
        Finset.prod_congr rfl fun r hr ↦ by
          rw [Finset.mem_Icc] at hr; have := ihm r hr.1 (by omega); omega
      have hp2 : (∏ r ∈ Finset.Icc 1 (j - 1), (1 - (seatLoad r η m : ℤ))) =
          ∏ r ∈ Finset.Icc 1 (j - 1), (1 - (1 - (seatLoad r (bbsStep ⊤ η) m : ℤ))) :=
        Finset.prod_congr rfl fun r hr ↦ by
          rw [Finset.mem_Icc] at hr; have := ihm r hr.1 (by omega); omega
      have hZ : (seatLoad j η (m + 1) : ℤ) = 1 - (seatLoad j (bbsStep ⊤ η) (m + 1) : ℤ) := by
        rw [hdyn1, hdyn2, hmj, hp1, hp2]
      have hbd := seatLoad_le_one j (bbsStep ⊤ η) (m + 1); omega
  exact hall y hy1 hy2 l hl1 hl2

private lemma exists_isSeat_up_of_seatLoad_eq_one {k w : ℕ} {η : BBSConfig}
    (hw : seatLoad k η w = 1) :
    ∃ x' ≤ w, isSeat k .up η x' = true ∧ ∀ z, x' < z → z ≤ w → isRecord η z = false := by
  have hk1 : 1 ≤ k := by
    by_contra hk0; obtain rfl : k = 0 := by omega
    simp at hw
  have hex : ∃ x' ≤ w, isSeat k .up η x' = true ∧ ∀ z, x' ≤ z → z ≤ w → seatLoad k η z = 1 := by
    induction w with
    | zero => simp at hw
    | succ u ih =>
      rcases seatLoad_eq_zero_or_one k η u with hu0 | hu1
      · refine ⟨u + 1, le_rfl, isSeat_up_eq_true_iff.mpr ⟨hk1, by omega, by simpa using hu0, hw⟩,
          fun z _ _ ↦ ?_⟩
        obtain rfl : z = u + 1 := by omega
        exact hw
      · obtain ⟨x', hx'u, hseat, hall⟩ := ih hu1
        refine ⟨x', Nat.le_succ_of_le hx'u, hseat, fun z hz1 hz2 ↦ ?_⟩
        rcases eq_or_lt_of_le hz2 with rfl | hlt
        · exact hw
        · exact hall z hz1 (by omega)
  obtain ⟨x', hx'w, hseat, hall⟩ := hex
  refine ⟨x', hx'w, hseat, fun z hz1 hz2 ↦ ?_⟩
  by_contra hne
  have hz0 := seatLoad_eq_zero_of_isRecord (k := k) (Bool.eq_true_of_not_eq_false hne)
  have hz1' := hall z (by omega) hz2
  omega

/-- Exact seat-flip identity under infinite-capacity BBS evolution: $(T\eta)_k^\uparrow(x) =
\eta_k^\downarrow(x)$ for all $k, x \in \mathbb{N}$ and $\eta \in \Omega$. -/
@[simp, grind =]
theorem isSeat_up_bbsStep_top (k : ℕ) (η : BBSConfig) (x : ℕ) :
    isSeat k .up (bbsStep ⊤ η) x = isSeat k .down η x := by
  have hdown_imp : ∀ j, isSeat j .down η x = true → isSeat j .up (bbsStep ⊤ η) x = true := by
    intro j hdown
    obtain ⟨hj1, hx1, hprev, hcur⟩ := isSeat_down_eq_true_iff.mp hdown
    obtain ⟨x', hx'le, hup', hrec0⟩ := exists_isSeat_up_of_seatLoad_eq_one hprev
    have hrec : ∀ z, x' < z → z ≤ x → isRecord η z = false := fun z hz1 hz2 ↦ by
      rcases eq_or_lt_of_le hz2 with rfl | hlt
      · exact not_isRecord_of_isSeat hdown
      · exact hrec0 z hz1 (by omega)
    have heq_prev := seatLoad_add_seatLoad_bbsStep_top_eq_one_of_isSeat_up hup' hrec hx'le
      (by omega : x - 1 ≤ x) hj1 le_rfl
    have heq_cur := seatLoad_add_seatLoad_bbsStep_top_eq_one_of_isSeat_up hup' hrec
      (by omega : x' ≤ x) le_rfl hj1 le_rfl
    exact isSeat_up_eq_true_iff.mpr ⟨hj1, hx1, by omega, by omega⟩
  rw [Bool.eq_iff_iff]
  refine ⟨fun hup ↦ ?_, hdown_imp k⟩
  obtain ⟨j, hj_down⟩ :=
    bbsStep_top_eq_true_iff_exists_isSeat_down.mp (eta_eq_true_of_isSeat_up hup)
  obtain ⟨rfl, _⟩ := isSeat_unique hup (hdown_imp j hj_down)
  exact hj_down

/-- Post-pickup seat partition under $T$: if site `x` is a $(k, \uparrow)$-seat of `η`, then in
`bbsStep ⊤ η` site `x` is exclusively either a record or an $(l, \downarrow)$-seat for a unique
$l \ge k$, so $\sum_{l=k}^K (T\eta)_l^\downarrow(x) + (Tr)(x) = 1$ for every $K \ge x$. -/
theorem sum_isSeat_down_bbsStep_top_add_isRecord_of_isSeat_up {k x K : ℕ} {η : BBSConfig}
    (h : isSeat k .up η x = true) (hK : x ≤ K) :
    (∑ l ∈ Finset.Icc k K, (isSeat l .down (bbsStep ⊤ η) x).toNat) +
      (isRecord (bbsStep ⊤ η) x).toNat = 1 := by
  obtain ⟨hk1, hx1, _, _⟩ := isSeat_up_eq_true_iff.mp h
  have hkx : k ≤ x := by
    by_contra hgt; exact Bool.false_ne_true ((isSeat_eq_false_of_gt (by omega)).symm.trans h)
  have hTx : bbsStep ⊤ η x = false := by
    obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le' hx1
    rw [bbsStep_top_succ, eta_eq_true_of_isSeat_up h]; rfl
  have htot := sum_isSeat_down_add_isRecord (bbsStep ⊤ η) hx1 hK
  rw [hTx, Bool.toNat_false, Nat.sub_zero] at htot
  have hlow : ∑ l ∈ Finset.Icc 1 (k - 1), (isSeat l .down (bbsStep ⊤ η) x).toNat = 0 := by
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    rw [Finset.mem_Icc] at hl
    have hkm1_prev : seatLoad (k - 1) η (x - 1) = 1 :=
      seatLoad_pred_eq_one_of_isSeat_up h (by omega) (by omega)
    obtain ⟨x', hx'le, hup', hrec0⟩ := exists_isSeat_up_of_seatLoad_eq_one hkm1_prev
    have hrec : ∀ z, x' < z → z ≤ x → isRecord η z = false := fun z hz1 hz2 ↦ by
      rcases eq_or_lt_of_le hz2 with rfl | hlt
      · exact not_isRecord_of_isSeat h
      · exact hrec0 z hz1 (by omega)
    have hl_prev := seatLoad_pred_eq_one_of_isSeat_up h hl.1 (by omega)
    have heq_prev := seatLoad_add_seatLoad_bbsStep_top_eq_one_of_isSeat_up hup' hrec hx'le
      (by omega : x - 1 ≤ x) hl.1 hl.2
    cases hs : isSeat l .down (bbsStep ⊤ η) x with
    | false => rfl
    | true => obtain ⟨_, _, hp, _⟩ := isSeat_down_eq_true_iff.mp hs; omega
  have hunion : Finset.Icc 1 K = Finset.Icc 1 (k - 1) ∪ Finset.Icc k K := by
    ext l; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (k - 1)) (Finset.Icc k K) := by
    rw [Finset.disjoint_left]; intro l h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hunion, Finset.sum_union hdisj, hlow, zero_add] at htot
  exact htot

@[simp, grind =]
theorem seatCount_up_bbsStep_top (k : ℕ) (η : BBSConfig) (x : ℕ) :
    seatCount k .up (bbsStep ⊤ η) x = seatCount k .down η x := by simp [seatCount_def]

/-- Prefix polarity balance at a record: if `isRecord η x = true`, then `seatCount k .up η x =
seatCount k .down η x` for every seat `k`. -/
theorem seatCount_up_eq_down_of_isRecord (k : ℕ) {x : ℕ} {η : BBSConfig}
    (h : isRecord η x = true) :
    seatCount k .up η x = seatCount k .down η x := by
  have hbal := seatCount_up_sub_down_eq_seatLoad k η x
  rw [seatLoad_eq_zero_of_isRecord h, Nat.cast_zero] at hbal; omega

/-- Prefix conservation of $(k, \uparrow)$-seat counts under $T$ up to any record site `x` of
`η`. -/
theorem seatCount_up_bbsStep_top_eq_of_isRecord (k : ℕ) {x : ℕ} {η : BBSConfig}
    (h : isRecord η x = true) :
    seatCount k .up (bbsStep ⊤ η) x = seatCount k .up η x := by
  rw [seatCount_up_bbsStep_top, seatCount_up_eq_down_of_isRecord k h]

/-- Beyond the support of a finite-ball configuration, every site is a record. -/
theorem isRecord_of_forall_gt_eq_false {η : BBSConfig} {X x : ℕ}
    (hX : ∀ y, X < y → η y = false) (hx : 2 * X < x) :
    isRecord η x = true := by
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ x)
  rw [isRecord_succ, hX (y + 1) (by omega),
    carrierLoad_eq_zero_of_forall_gt_eq_false ⊤ hX (by omega : 2 * X ≤ y)]
  rfl

/-- Every finite-ball configuration $\eta \in \Omega_{<\infty}$ has only finitely many
$(k, \sigma)$-seat sites. -/
theorem BBSConfig.HasFiniteBalls.finite_isSeat {η : BBSConfig} (h : η.HasFiniteBalls) (k : ℕ)
    (σ : SeatPolarity) : {x : ℕ | isSeat k σ η x = true}.Finite := by
  obtain ⟨X, hX⟩ := BBSConfig.HasFiniteBalls.exists_forall_gt_eq_false.mp h
  refine (Finset.Icc 1 (2 * X)).finite_toSet.subset fun x hx ↦ ?_
  change isSeat k σ η x = true at hx
  rw [Finset.mem_coe, Finset.mem_Icc]
  refine ⟨by cases x with | zero => simp at hx | succ _ => omega, ?_⟩
  by_contra hgt
  exact Bool.false_ne_true
    ((not_isRecord_of_isSeat hx).symm.trans (isRecord_of_forall_gt_eq_false hX (by omega)))

/-- Total number $\sum_{x \ge 1} \eta_k^\sigma(x)$ of $(k, \sigma)$-seats in a finite-ball
configuration $\eta \in \Omega_{<\infty}$. -/
noncomputable def totalSeats (k : ℕ) (σ : SeatPolarity) (η : BBSConfig)
    (h : η.HasFiniteBalls) : ℕ :=
  (h.finite_isSeat k σ).toFinset.card

theorem totalSeats_def (k : ℕ) (σ : SeatPolarity) (η : BBSConfig) (h : η.HasFiniteBalls) :
    totalSeats k σ η h = (h.finite_isSeat k σ).toFinset.card := rfl

/-- Characterization of `totalSeats` via `Set.ncard` on the finite set of $(k, \sigma)$-seat
sites. -/
theorem totalSeats_eq_ncard (k : ℕ) (σ : SeatPolarity) (η : BBSConfig) (h : η.HasFiniteBalls) :
    totalSeats k σ η h = {x : ℕ | isSeat k σ η x = true}.ncard := by
  rw [totalSeats_def, ← Set.ncard_eq_toFinset_card _ (h.finite_isSeat k σ)]

private lemma totalSeats_eq_seatCount_of_forall_gt_eq_false (k : ℕ) (σ : SeatPolarity)
    {η : BBSConfig} (h : η.HasFiniteBalls) {X N : ℕ} (hX : ∀ y, X < y → η y = false)
    (hN : 2 * X ≤ N) :
    totalSeats k σ η h = seatCount k σ η N := by
  rw [totalSeats_def, seatCount_def]
  have hfin := h.finite_isSeat k σ
  have hsub : hfin.toFinset = (Finset.Icc 1 N).filter (fun x ↦ isSeat k σ η x = true) := by
    ext x; rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun hx ↦ ⟨⟨by cases x with | zero => simp at hx | succ _ => omega, ?_⟩, hx⟩,
      fun ⟨_, hx⟩ ↦ hx⟩
    by_contra hgt
    exact Bool.false_ne_true
      ((not_isRecord_of_isSeat hx).symm.trans (isRecord_of_forall_gt_eq_false hX (by omega)))
  change hfin.toFinset.card = _
  rw [hsub, Finset.card_filter]
  exact Finset.sum_congr rfl fun x _ ↦ by cases isSeat k σ η x <;> simp

/-- Global polarity balance on $\Omega_{<\infty}$: the total number of $(k, \uparrow)$-seats equals
the total number of $(k, \downarrow)$-seats. -/
theorem totalSeats_up_eq_down (k : ℕ) {η : BBSConfig} (h : η.HasFiniteBalls) :
    totalSeats k .up η h = totalSeats k .down η h := by
  obtain ⟨X, hX⟩ := BBSConfig.HasFiniteBalls.exists_forall_gt_eq_false.mp h
  rw [totalSeats_eq_seatCount_of_forall_gt_eq_false k .up h hX (Nat.le_succ (2 * X)),
    totalSeats_eq_seatCount_of_forall_gt_eq_false k .down h hX (Nat.le_succ (2 * X))]
  exact seatCount_up_eq_down_of_isRecord k (isRecord_of_forall_gt_eq_false hX (by omega))

/-- Global conservation of total $(k, \sigma)$-seat counts under infinite-capacity BBS evolution on
$\Omega_{<\infty}$. -/
theorem totalSeats_bbsStep_top (k : ℕ) (σ : SeatPolarity) {η : BBSConfig}
    (h : η.HasFiniteBalls) :
    totalSeats k σ (bbsStep ⊤ η) (h.bbsStep ⊤) = totalSeats k σ η h := by
  obtain ⟨X, hX⟩ := BBSConfig.HasFiniteBalls.exists_forall_gt_eq_false.mp h
  have hTX : ∀ y, 2 * X < y → bbsStep ⊤ η y = false :=
    fun y hy ↦ bbsStep_eq_false_of_forall_gt_eq_false ⊤ hX hy
  have hup : totalSeats k .up (bbsStep ⊤ η) (h.bbsStep ⊤) = totalSeats k .up η h := by
    rw [totalSeats_eq_seatCount_of_forall_gt_eq_false k .up (h.bbsStep ⊤) hTX (N := 4 * X)
      (by omega), seatCount_up_bbsStep_top,
      ← totalSeats_eq_seatCount_of_forall_gt_eq_false k .down h hX (by omega),
      totalSeats_up_eq_down]
  cases σ <;> [exact hup; rw [← totalSeats_up_eq_down k (h.bbsStep ⊤), hup, totalSeats_up_eq_down]]

/-- Sharpness of the finite-ball assumption for seat conservation: on `fullConfig`
($\eta \equiv 1 \notin \Omega_{<\infty}$), site `1` is the unique $(1, \uparrow)$-seat. -/
theorem isSeat_one_up_fullConfig_set :
    {x : ℕ | isSeat 1 .up fullConfig x = true} = {1} := by
  have hload : ∀ y : ℕ, seatLoad 1 fullConfig (y + 1) = 1 := fun y ↦ by
    rw [seatLoad_of_pos le_rfl, ENat.natCast_one, carrierLoad_one_succ, fullConfig_apply,
      Nat.sub_self, ENat.natCast_zero, carrierLoad_zero_cap]; rfl
  ext (_ | _ | z) <;> simp [isSeat_up_eq_true_iff, hload]

/-- Sharpness counterpart on `fullConfig`: there are zero $(1, \downarrow)$-seats, refuting global
polarity balance $\sum_x \eta_1^\uparrow(x) = \sum_x \eta_1^\downarrow(x)$ outside
$\Omega_{<\infty}$. -/
theorem isSeat_one_down_fullConfig_set :
    {x : ℕ | isSeat 1 .down fullConfig x = true} = ∅ := by
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  exact fun hs ↦ Bool.false_ne_true ((eta_eq_false_of_isSeat_down hs).symm.trans rfl)


end Papers.arxiv_2301_00132
