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

public import Papers.arxiv_2301_00132.SeatPartition

/-!
# Finite-Ball Preservation, Ball Conservation, and Running Examples

Proves finite-ball and infinite-record preservation under `bbsStep`, ball conservation
`BBSConfig.totalBalls_bbsStep`, prefix congruence, right-shift identities, and concrete witnesses
including `paperExampleConfig`.
-/

@[expose] public section

namespace Papers.arxiv_2301_00132

/-! ### 5. Finite-Ball Preservation, Ball Conservation, Locality, and Right-Shift -/

/-- When `η` is empty strictly beyond `X`, the carrier load decreases by `1` at each step beyond
`X` until reaching `0`, so $W_\ell(X + d) = W_\ell(X) - d$ in `ℕ`. -/
theorem carrierLoad_add_of_forall_gt_eq_false (ℓ : ℕ∞) {η : BBSConfig} {X : ℕ}
    (hX : ∀ x, X < x → η x = false) (d : ℕ) :
    carrierLoad ℓ η (X + d) = carrierLoad ℓ η X - d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ, carrierLoad_succ]; simp [hX (X + d + 1) (by omega), ih]; omega

/-- For $\eta \in \Omega_{<\infty}$ with support inside $[1, X]$, the carrier empties completely by
site $2X$: $W_\ell(x) = 0$ for all $x \ge 2X$. -/
theorem carrierLoad_eq_zero_of_forall_gt_eq_false (ℓ : ℕ∞) {η : BBSConfig} {X x : ℕ}
    (hX : ∀ y, X < y → η y = false) (hx : 2 * X ≤ x) :
    carrierLoad ℓ η x = 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, x = X + d := ⟨x - X, by omega⟩
  rw [carrierLoad_add_of_forall_gt_eq_false ℓ hX d]
  have hbd := carrierLoad_le_pos ℓ η X; omega

/-- Every finite-ball configuration $\eta \in \Omega_{<\infty}$ has infinitely many records:
$\Omega_{<\infty} \subseteq \Omega_r$. -/
theorem BBSConfig.HasFiniteBalls.hasInfinitelyManyRecords {η : BBSConfig}
    (h : η.HasFiniteBalls) : η.HasInfinitelyManyRecords := by
  obtain ⟨X, hX⟩ := BBSConfig.HasFiniteBalls.exists_forall_gt_eq_false.mp h
  rw [BBSConfig.hasInfinitelyManyRecords_iff]
  refine Set.infinite_of_forall_exists_gt fun n ↦ ?_
  refine ⟨max (2 * X + 1) (n + 1), ⟨by omega, ?_⟩, by omega⟩
  set y := max (2 * X + 1) (n + 1) - 1
  have hy_succ : max (2 * X + 1) (n + 1) = y + 1 := by omega
  rw [hy_succ, isRecord_succ]
  have hη0 : η (y + 1) = false := hX (y + 1) (by omega)
  have hW0 := carrierLoad_eq_zero_of_forall_gt_eq_false ⊤ hX (x := y) (by omega)
  simp [hη0, hW0]

/-- If `η` has no balls strictly beyond `X`, then `bbsStep ℓ η` has no balls strictly beyond
`2 * X`. -/
theorem bbsStep_eq_false_of_forall_gt_eq_false (ℓ : ℕ∞) {η : BBSConfig} {X x : ℕ}
    (hX : ∀ y, X < y → η y = false) (hx : 2 * X < x) :
    bbsStep ℓ η x = false := by
  have hx1 : 1 ≤ x := by omega
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le' hx1
  rw [bbsStep_succ]; simp [hX (y + 1) (by omega)]
  have hW0 := carrierLoad_eq_zero_of_forall_gt_eq_false ℓ hX (x := y) (by omega)
  simp [hW0]

/-- Time evolution $T_\ell$ preserves $\Omega_{<\infty}$ for all $\ell \in \mathbb{N} \cup
\{\infty\}$. -/
theorem BBSConfig.HasFiniteBalls.bbsStep (ℓ : ℕ∞) {η : BBSConfig} (h : η.HasFiniteBalls) :
    (Papers.arxiv_2301_00132.bbsStep ℓ η).HasFiniteBalls := by
  obtain ⟨X, hX⟩ := BBSConfig.HasFiniteBalls.exists_forall_gt_eq_false.mp h
  exact BBSConfig.HasFiniteBalls.exists_forall_gt_eq_false.mpr
    ⟨2 * X, fun x hx ↦ bbsStep_eq_false_of_forall_gt_eq_false ℓ hX hx⟩

/-- Prefix sum conservation: $\sum_{y=1}^x (T_\ell\eta)(y) + W_\ell(x) = \sum_{y=1}^x \eta(y)$ for
all $x \ge 0$ and $\ell \in \mathbb{N} \cup \{\infty\}$. -/
theorem sum_bbsStep_add_carrierLoad_eq (ℓ : ℕ∞) (η : BBSConfig) (x : ℕ) :
    (∑ y ∈ Finset.Icc 1 x, (bbsStep ℓ η y).toNat) + carrierLoad ℓ η x =
      ∑ y ∈ Finset.Icc 1 x, (η y).toNat := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
    have hstep := bbsStep_add_carrierLoad_eq ℓ η (x := x + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hstep
    have ihZ : ((∑ y ∈ Finset.Icc 1 x, (bbsStep ℓ η y).toNat : ℕ) : ℤ) +
        (carrierLoad ℓ η x : ℤ) = ((∑ y ∈ Finset.Icc 1 x, (η y).toNat : ℕ) : ℤ) := by
      exact_mod_cast ih
    omega

/-- Conservation of total ball number under $T_\ell$ on $\Omega_{<\infty}$. -/
theorem BBSConfig.totalBalls_bbsStep (ℓ : ℕ∞) {η : BBSConfig} (h : η.HasFiniteBalls) :
    (Papers.arxiv_2301_00132.bbsStep ℓ η).totalBalls (h.bbsStep ℓ) = η.totalBalls h := by
  obtain ⟨X, hX⟩ := BBSConfig.HasFiniteBalls.exists_forall_gt_eq_false.mp h
  have hX_step : ∀ x, 2 * X < x → Papers.arxiv_2301_00132.bbsStep ℓ η x = false :=
    fun x hx ↦ bbsStep_eq_false_of_forall_gt_eq_false ℓ hX hx
  have hX2 : ∀ x, 2 * X < x → η x = false := fun x hx ↦ hX x (by omega)
  rw [BBSConfig.totalBalls_eq_sum_Icc (h.bbsStep ℓ) hX_step,
    BBSConfig.totalBalls_eq_sum_Icc h hX2]
  have hsum := sum_bbsStep_add_carrierLoad_eq ℓ η (2 * X)
  have hW0 := carrierLoad_eq_zero_of_forall_gt_eq_false ℓ hX (x := 2 * X) le_rfl
  omega

/-- Prefix locality of `carrierLoad`: `W_ℓ(x)` depends only on `η(1), ..., η(x)`. -/
theorem carrierLoad_congr {η₁ η₂ : BBSConfig} {x : ℕ}
    (h : ∀ y, 1 ≤ y → y ≤ x → η₁ y = η₂ y) (ℓ : ℕ∞) :
    carrierLoad ℓ η₁ x = carrierLoad ℓ η₂ x := by
  induction x with
  | zero => rfl
  | succ x ih =>
    have ih' := ih (fun y hy1 hyx ↦ h y hy1 (by omega))
    have hx1 := h (x + 1) (by omega) le_rfl
    rw [carrierLoad_succ, carrierLoad_succ, ih', hx1]

/-- Prefix locality of `bbsStep`: `(T_ℓ η)(x)` depends only on `η(1), ..., η(x)`. -/
theorem bbsStep_congr {η₁ η₂ : BBSConfig} {x : ℕ}
    (h : ∀ y, 1 ≤ y → y ≤ x → η₁ y = η₂ y) (ℓ : ℕ∞) :
    bbsStep ℓ η₁ x = bbsStep ℓ η₂ x := by
  cases x with
  | zero => rfl
  | succ x =>
    have hW := carrierLoad_congr (η₁ := η₁) (η₂ := η₂) (x := x)
      (fun y hy1 hyx ↦ h y hy1 (by omega)) ℓ
    rw [bbsStep_succ, bbsStep_succ, hW, h (x + 1) (by omega) le_rfl]

/-- Prefix locality of `seatLoad`: `𝒲_k(x)` depends only on `η(1), ..., η(x)`. -/
theorem seatLoad_congr {η₁ η₂ : BBSConfig} {x : ℕ}
    (h : ∀ y, 1 ≤ y → y ≤ x → η₁ y = η₂ y) (k : ℕ) :
    seatLoad k η₁ x = seatLoad k η₂ x := by
  rw [seatLoad_def, seatLoad_def, carrierLoad_congr h, carrierLoad_congr h]

/-- Prefix locality of `isSeat`: `η_k^σ(x)` depends only on `η(1), ..., η(x)`. -/
theorem isSeat_congr {η₁ η₂ : BBSConfig} {x : ℕ}
    (h : ∀ y, 1 ≤ y → y ≤ x → η₁ y = η₂ y) (k : ℕ) (σ : SeatPolarity) :
    isSeat k σ η₁ x = isSeat k σ η₂ x := by
  have hprev : seatLoad k η₁ (x - 1) = seatLoad k η₂ (x - 1) :=
    seatLoad_congr (fun y hy1 hyx ↦ h y hy1 (by omega)) k
  have hcur : seatLoad k η₁ x = seatLoad k η₂ x := seatLoad_congr h k
  rw [isSeat_def, isSeat_def, hprev, hcur]

/-- Prefix locality of `isRecord`: `r(x)` depends only on `η(1), ..., η(x)`. -/
theorem isRecord_congr {η₁ η₂ : BBSConfig} {x : ℕ}
    (h : ∀ y, 1 ≤ y → y ≤ x → η₁ y = η₂ y) :
    isRecord η₁ x = isRecord η₂ x := by
  cases x with
  | zero => rfl
  | succ x =>
    have hW := carrierLoad_congr (η₁ := η₁) (η₂ := η₂) (x := x)
      (fun y hy1 hyx ↦ h y hy1 (by omega)) ⊤
    rw [isRecord_succ, isRecord_succ, hW, h (x + 1) (by omega) le_rfl]

/-- Under the right-shift operator $R$, the carrier load shifts by one lattice step:
$W_\ell(R\eta, x + 1) = W_\ell(\eta, x)$, with $W_\ell(R\eta, 1) = 0$. -/
@[grind =]
theorem carrierLoad_rightShift_succ (ℓ : ℕ∞) (η : BBSConfig) (x : ℕ) :
    carrierLoad ℓ η.rightShift (x + 1) = carrierLoad ℓ η x := by
  induction x with
  | zero => simp [carrierLoad_succ]
  | succ x ih => rw [carrierLoad_succ, BBSConfig.rightShift_add_two, ih, ← carrierLoad_succ]

/-- Under the right-shift operator $R$, seat occupancy shifts by one lattice step:
$\mathcal{W}_k(R\eta, x + 1) = \mathcal{W}_k(\eta, x)$. -/
@[simp, grind =]
theorem seatLoad_rightShift_succ (k : ℕ) (η : BBSConfig) (x : ℕ) :
    seatLoad k η.rightShift (x + 1) = seatLoad k η x := by
  rw [seatLoad_def, seatLoad_def, carrierLoad_rightShift_succ, carrierLoad_rightShift_succ]

/-- At site `1`, every seat of `R η` is empty. -/
@[grind =]
theorem seatLoad_rightShift_one (k : ℕ) (η : BBSConfig) : seatLoad k η.rightShift 1 = 0 := by simp

/-- At site `1`, `R η` has no `(k, σ)`-seats. -/
@[grind =]
theorem isSeat_rightShift_one (k : ℕ) (σ : SeatPolarity) (η : BBSConfig) :
    isSeat k σ η.rightShift 1 = false := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [isSeat_def]
    simp [hk]
    cases σ <;> simp

/-- Under the right-shift operator $R$, `(k, σ)`-seats shift one step to the right:
$(R\eta)_k^\sigma(x + 1) = \eta_k^\sigma(x)$ for all $x \ge 0$. -/
@[simp, grind =]
theorem isSeat_rightShift_succ (k : ℕ) (σ : SeatPolarity) (η : BBSConfig) (x : ℕ) :
    isSeat k σ η.rightShift (x + 1) = isSeat k σ η x := by
  cases x with
  | zero => simp [isSeat_rightShift_one]
  | succ y =>
    by_cases hk : k = 0
    · subst hk; simp
    · rw [isSeat_def, isSeat_def]
      simp [hk, seatLoad_rightShift_succ]

/-- Site `1` of `R η` is always a record. -/
@[grind =]
theorem isRecord_rightShift_one (η : BBSConfig) : isRecord η.rightShift 1 = true := by
  simp [isRecord_succ]

/-- Under the right-shift operator $R$, positive records shift one step to the right:
$r(R\eta, x + 1) = r(\eta, x)$ for all $x \ge 1$. -/
theorem isRecord_rightShift_succ_of_pos (η : BBSConfig) {x : ℕ} (hx : 1 ≤ x) :
    isRecord η.rightShift (x + 1) = isRecord η x := by
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le' hx
  rw [isRecord_succ, isRecord_succ, BBSConfig.rightShift_add_two, carrierLoad_rightShift_succ]

/-- Right-shift commutes with capacity-$\ell$ BBS evolution on all sites:
$T_\ell(R\eta)(x + 1) = (T_\ell \eta)(x)$ and $T_\ell(R\eta) = R(T_\ell \eta)$. -/
theorem bbsStep_rightShift (ℓ : ℕ∞) (η : BBSConfig) :
    bbsStep ℓ η.rightShift = (bbsStep ℓ η).rightShift := by
  funext x
  cases x with
  | zero => rfl
  | succ x =>
    cases x with
    | zero => simp [bbsStep_succ]
    | succ y =>
      rw [BBSConfig.rightShift_add_two, bbsStep_succ, bbsStep_succ,
        BBSConfig.rightShift_add_two, carrierLoad_rightShift_succ]

/-! ### 6. Concrete Non-Vacuity Witnesses and Running Paper Example -/

/-- All-empty configuration $\eta \equiv 0$. -/
def emptyConfig : BBSConfig := fun _ ↦ false

theorem emptyConfig_def : emptyConfig = fun _ ↦ false := rfl

@[simp, grind =] theorem emptyConfig_apply (x : ℕ) : emptyConfig x = false := rfl

/-- Positive witness: `emptyConfig` has finitely many balls (`0` balls). -/
theorem hasFiniteBalls_emptyConfig : emptyConfig.HasFiniteBalls :=
  BBSConfig.HasFiniteBalls.exists_forall_gt_eq_false.mpr ⟨0, fun _ _ ↦ rfl⟩

/-- All-occupied configuration $\eta \equiv 1$. -/
def fullConfig : BBSConfig := fun _ ↦ true

theorem fullConfig_def : fullConfig = fun _ ↦ true := rfl

@[simp, grind =] theorem fullConfig_apply (x : ℕ) : fullConfig x = true := rfl

/-- Negative witness: `fullConfig` does not have finitely many balls (`fullConfig ∉ Ω_{<∞}`). -/
theorem not_hasFiniteBalls_fullConfig : ¬ fullConfig.HasFiniteBalls := by
  rw [BBSConfig.HasFiniteBalls.exists_forall_gt_eq_false]
  rintro ⟨X, hX⟩
  exact Bool.false_ne_true (hX (X + 1) (by omega)).symm

/-- Negative witness: `fullConfig` has zero positive records, hence does not belong to
$\Omega_r$. -/
theorem not_hasInfinitelyManyRecords_fullConfig : ¬ fullConfig.HasInfinitelyManyRecords := by
  rw [BBSConfig.hasInfinitelyManyRecords_iff]
  have hempty : {x : ℕ | 1 ≤ x ∧ isRecord fullConfig x = true} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx
    obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le' hx
    simp [isRecord_succ]
  rw [hempty]
  exact Set.finite_empty.not_infinite

/-- Nine-ball benchmark configuration $\eta = 1100111011000110000\dots \in \Omega_{<\infty}$
with balls at sites `{1, 2, 5, 6, 7, 9, 10, 14, 15}`. -/
def paperExampleConfig : BBSConfig :=
  fun x ↦ decide (x ∈ ({1, 2, 5, 6, 7, 9, 10, 14, 15} : Finset ℕ))

theorem paperExampleConfig_def (x : ℕ) :
    paperExampleConfig x = decide (x ∈ ({1, 2, 5, 6, 7, 9, 10, 14, 15} : Finset ℕ)) := rfl

/-- Positive witness: `paperExampleConfig` belongs to $\Omega_{<\infty}$. -/
theorem hasFiniteBalls_paperExampleConfig : paperExampleConfig.HasFiniteBalls := by
  refine BBSConfig.HasFiniteBalls.exists_forall_gt_eq_false.mpr ⟨15, fun x hx ↦ ?_⟩
  rw [paperExampleConfig_def, decide_eq_false_iff_not]
  simp only [Finset.mem_insert, Finset.mem_singleton]; omega

/-- Positive witness: `paperExampleConfig` has infinitely many records ($\eta \in \Omega_r$). -/
theorem hasInfinitelyManyRecords_paperExampleConfig :
    paperExampleConfig.HasInfinitelyManyRecords :=
  hasFiniteBalls_paperExampleConfig.hasInfinitelyManyRecords

/-- Seat and record check on `paperExampleConfig`: its unique $(4, \uparrow)$-seat occurs at
$x = 10$, its unique $(4, \downarrow)$-seat occurs at $x = 18$, and its first post-soliton record
occurs at $x = 19$. -/
theorem paperExampleConfig_figure1_checks :
    isSeat 4 .up paperExampleConfig 10 = true ∧
      isSeat 4 .down paperExampleConfig 18 = true ∧
      isRecord paperExampleConfig 18 = false ∧
      isRecord paperExampleConfig 19 = true := by
  decide


end Papers.arxiv_2301_00132
