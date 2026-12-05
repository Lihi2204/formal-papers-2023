module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Abolpour, MohammadJavad Salehi, Antti
   Tölli, "Cache-Aided Communications in MISO Networks with Dynamic User Behavior: A Universal
   Solution", arXiv:2304.11623 (v1), https://arxiv.org/abs/2304.11623. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11623.StrategyBCounting

/-!
# Strategy B Degrees of Freedom (DoF) Theorems

Transmission and slot counting (`N_M`, `J_M`, `α'`, `J_U`, `N_U`) and the main slot-count and
subpacket-rate Degrees-of-Freedom theorems (`thm_dof_strategyB_slot`, `thm_dof_strategyB_rate`)
for Transmission Strategy B (`α > η̂` with non-integer `α / η̂`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2304_11623.strategyBNM`, `strategyBJM`, `strategyBAlphaPrime`,
  `strategyBJU`, `strategyBNU`: Strategy B transmission and missing-subpacket counts.
- `Papers.arxiv_2304_11623.strategyBDoFSlot`, `strategyBDoFRate`,
  `strategyBDoFRate_eq_slot_of_eq`: slot-count and subpacket-rate Strategy B DoF expressions.
- `Papers.arxiv_2304_11623.thm_dof_strategyB_slot`,
  `Papers.arxiv_2304_11623.thm_dof_strategyB_rate`: main Strategy B DoF theorems.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2304.11623v1`):
- Theorem `\label{thm: DoF}` (Strategy B) and Appendix `\label{subsection: proof B}`:
  `strategyBNM`, `strategyBJM`, `strategyBAlphaPrime`, `strategyBJU`, `strategyBNU`,
  `strategyBDoFSlot`, `strategyBDoFRate`, `thm_dof_strategyB_slot`, `thm_dof_strategyB_rate`.
-/

namespace Papers.arxiv_2304_11623

public section

section StrategyBDoF

/-- Total active transmission count `N_M` for Strategy B. -/
def strategyBNM {P : ℕ} (Q t etaHat alpha : ℕ) (eta : Fin P → ℕ) : ℕ :=
  if h : 2 ≤ Q ∧ Q ≤ P then
    ∑ r : Fin P, ∑ c : Fin (P - Q + 1), ∑ m : Fin etaHat,
      ∑ _s : Fin (nu2 Q t),
        (P - c.1 - 2).choose (Q - 2) *
          strategyBActive etaHat (theta alpha etaHat) eta r (Fin.castLE (by omega) c) m
  else 0

theorem strategyBNM_def {P : ℕ} (Q t etaHat alpha : ℕ) (eta : Fin P → ℕ) :
    strategyBNM Q t etaHat alpha eta =
      if h : 2 ≤ Q ∧ Q ≤ P then
        ∑ r : Fin P, ∑ c : Fin (P - Q + 1), ∑ m : Fin etaHat,
          ∑ _s : Fin (nu2 Q t),
            (P - c.1 - 2).choose (Q - 2) *
              strategyBActive etaHat (theta alpha etaHat) eta r (Fin.castLE (by omega) c) m
      else 0 := by
  rfl

theorem strategyBNM_eq_sum_quintuples {P : ℕ} {Q t etaHat alpha : ℕ}
    (hQ : 2 ≤ Q) (hQP : Q ≤ P) (eta : Fin P → ℕ) :
    strategyBNM Q t etaHat alpha eta =
      ∑ r : Fin P, ∑ c : Fin (P - Q + 1),
        ∑ _I ∈ strategyBI P Q (Fin.castLE (by omega) c),
          ∑ m : Fin etaHat, ∑ _s : Fin (nu2 Q t),
            strategyBActive etaHat (theta alpha etaHat) eta r (Fin.castLE (by omega) c) m := by
  rw [strategyBNM_def, dite_eq_left ⟨hQ, hQP⟩]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_const, card_strategyBI, Fin.val_castLE, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]

theorem strategyBNM_eq_of_forall_pos {P : ℕ} {Q t etaHat alpha : ℕ}
    (hQ : 2 ≤ Q) (hQP : Q ≤ P) (hpos : 0 < etaHat) (eta : Fin P → ℕ)
    (heta : ∀ p : Fin P, 0 < eta p) :
    strategyBNM Q t etaHat alpha eta = P * etaHat * (P - 1).choose (Q - 1) * nu2 Q t := by
  rw [strategyBNM_def, dite_eq_left ⟨hQ, hQP⟩]
  have hact :
      ∀ (r : Fin P) (c : Fin (P - Q + 1)) (m : Fin etaHat),
        strategyBActive etaHat (theta alpha etaHat) eta r (Fin.castLE (by omega) c) m = 1 := by
    intro r c m
    rw [strategyBActive_eq_one_iff]
    right
    rw [delta_apply]
    exact lt_min hpos (heta _)
  have hinner :
      ∀ (r : Fin P) (c : Fin (P - Q + 1)),
        (∑ m : Fin etaHat, ∑ _s : Fin (nu2 Q t),
          (P - c.1 - 2).choose (Q - 2) *
            strategyBActive etaHat (theta alpha etaHat) eta r (Fin.castLE (by omega) c) m) =
          etaHat * nu2 Q t * (P - c.1 - 2).choose (Q - 2) := by
    intro r c
    have h1 : ∀ m : Fin etaHat,
        (∑ _s : Fin (nu2 Q t),
          (P - c.1 - 2).choose (Q - 2) *
            strategyBActive etaHat (theta alpha etaHat) eta r (Fin.castLE (by omega) c) m) =
          nu2 Q t * (P - c.1 - 2).choose (Q - 2) := by
      intro m
      simp only [hact r c m, mul_one, Finset.sum_const, Finset.card_fin, smul_eq_mul]
    rw [Finset.sum_congr rfl (fun m _ ↦ h1 m), Finset.sum_const, Finset.card_fin,
      smul_eq_mul, mul_assoc]
  have hsumc :
      ∑ c : Fin (P - Q + 1), (P - c.1 - 2).choose (Q - 2) = (P - 1).choose (Q - 1) := by
    have hs := sum_fin_choose_sub_eq (P := P - 1) (Q := Q - 1) (by omega) (by omega)
    have h1 : (P - 1) - (Q - 1) + 1 = P - Q + 1 := by omega
    rw [h1] at hs
    rw [← hs]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    congr 1
    omega
  calc
    ∑ r : Fin P, ∑ c : Fin (P - Q + 1), ∑ m : Fin etaHat, ∑ _s : Fin (nu2 Q t),
        (P - c.1 - 2).choose (Q - 2) *
          strategyBActive etaHat (theta alpha etaHat) eta r (Fin.castLE (by omega) c) m
      = ∑ _r : Fin P, ∑ c : Fin (P - Q + 1),
          etaHat * nu2 Q t * (P - c.1 - 2).choose (Q - 2) :=
          Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ hinner r c
    _ = ∑ _r : Fin P,
          (etaHat * nu2 Q t * ∑ c : Fin (P - Q + 1), (P - c.1 - 2).choose (Q - 2)) :=
          Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    _ = P * (etaHat * nu2 Q t * (P - 1).choose (Q - 1)) := by
          rw [hsumc, Finset.sum_const, Finset.card_fin, smul_eq_mul]
    _ = P * etaHat * (P - 1).choose (Q - 1) * nu2 Q t := by ring

/-- CC served user-transmission slot count
`J_M = K_M * (P - 1).choose (Q - 1) * (η̂ t + α) * ν₂`. -/
def strategyBJM {P : ℕ} (Q t etaHat alpha : ℕ) (eta : Fin P → ℕ) : ℕ :=
  ccCount etaHat eta * (P - 1).choose (Q - 1) * (etaHat * t + alpha) * nu2 Q t

theorem strategyBJM_def {P : ℕ} (Q t etaHat alpha : ℕ) (eta : Fin P → ℕ) :
    strategyBJM Q t etaHat alpha eta =
      ccCount etaHat eta * (P - 1).choose (Q - 1) * (etaHat * t + alpha) * nu2 Q t := by
  rfl

/-- Per-mini-file subpacketization multiplier
`α' = (η̂ t + α) * ν₁ * (P - t - 1).choose (Q - t - 1)`. -/
def strategyBAlphaPrime (P Q t etaHat alpha : ℕ) : ℕ :=
  (etaHat * t + alpha) * nu1 Q t * (P - t - 1).choose (Q - t - 1)

theorem strategyBAlphaPrime_def (P Q t etaHat alpha : ℕ) :
    strategyBAlphaPrime P Q t etaHat alpha =
      (etaHat * t + alpha) * nu1 Q t * (P - t - 1).choose (Q - t - 1) := by
  rfl

/-- UC missing subpacket count `J_U = K_U * (1 - γ) * P.choose t * α'`. -/
noncomputable def strategyBJU {P : ℕ} (Q t etaHat alpha : ℕ) (eta : Fin P → ℕ) : ℝ :=
  (ucCount etaHat eta : ℝ) * (1 - cacheRatio t P) * (P.choose t : ℝ) *
    (strategyBAlphaPrime P Q t etaHat alpha : ℝ)

theorem strategyBJU_def {P : ℕ} (Q t etaHat alpha : ℕ) (eta : Fin P → ℕ) :
    strategyBJU Q t etaHat alpha eta =
      (ucCount etaHat eta : ℝ) * (1 - cacheRatio t P) * (P.choose t : ℝ) *
        (strategyBAlphaPrime P Q t etaHat alpha : ℝ) := by
  rfl

theorem strategyBJU_eq_natCast {P t : ℕ} (hP : 1 ≤ P) (htP : t ≤ P) (Q etaHat alpha : ℕ)
    (eta : Fin P → ℕ) :
    strategyBJU Q t etaHat alpha eta =
      ((ucCount etaHat eta * ((P - 1).choose t * strategyBAlphaPrime P Q t etaHat alpha) : ℕ) :
        ℝ) := by
  rw [strategyBJU_def]
  have hunc := card_uncachedMiniFiles_real hP htP ⟨0, hP⟩
  rw [card_uncachedMiniFiles] at hunc
  rw [mul_assoc (ucCount etaHat eta : ℝ) (1 - cacheRatio t P), ← hunc]
  push_cast
  ring

/-- UC transmission count `N_U = ⌈J_U / min(K_U, α)⌉₊`. -/
noncomputable def strategyBNU {P : ℕ} (Q t etaHat alpha : ℕ) (eta : Fin P → ℕ) : ℕ :=
  ⌈strategyBJU Q t etaHat alpha eta / min (ucCount etaHat eta : ℝ) (alpha : ℝ)⌉₊

theorem strategyBNU_def {P : ℕ} (Q t etaHat alpha : ℕ) (eta : Fin P → ℕ) :
    strategyBNU Q t etaHat alpha eta =
      ⌈strategyBJU Q t etaHat alpha eta / min (ucCount etaHat eta : ℝ) (alpha : ℝ)⌉₊ := by
  rfl

theorem strategyBNU_eq_zero_of_ucCount_eq_zero {P : ℕ} {Q t etaHat alpha : ℕ}
    {eta : Fin P → ℕ} (h : ucCount etaHat eta = 0) :
    strategyBNU Q t etaHat alpha eta = 0 := by
  rw [strategyBNU_def, strategyBJU_def, h]
  simp

/-- Slot-count DoF expression `(J_M + J_U) / (N_M + N_U)`. -/
noncomputable def strategyBDoFSlot {P : ℕ} (Q t etaHat alpha : ℕ) (eta : Fin P → ℕ) : ℝ :=
  ((strategyBJM Q t etaHat alpha eta : ℝ) + strategyBJU Q t etaHat alpha eta) /
    ((strategyBNM Q t etaHat alpha eta : ℝ) + (strategyBNU Q t etaHat alpha eta : ℝ))

theorem strategyBDoFSlot_def {P : ℕ} (Q t etaHat alpha : ℕ) (eta : Fin P → ℕ) :
    strategyBDoFSlot Q t etaHat alpha eta =
      ((strategyBJM Q t etaHat alpha eta : ℝ) + strategyBJU Q t etaHat alpha eta) /
        ((strategyBNM Q t etaHat alpha eta : ℝ) + (strategyBNU Q t etaHat alpha eta : ℝ)) := by
  rfl

/-- Subpacket-rate DoF expression `(ν₁ J_M + J_U) / (ν₁ N_M + N_U)`. -/
noncomputable def strategyBDoFRate {P : ℕ} (Q t etaHat alpha : ℕ) (eta : Fin P → ℕ) : ℝ :=
  ((nu1 Q t : ℝ) * (strategyBJM Q t etaHat alpha eta : ℝ) +
      strategyBJU Q t etaHat alpha eta) /
    ((nu1 Q t : ℝ) * (strategyBNM Q t etaHat alpha eta : ℝ) +
      (strategyBNU Q t etaHat alpha eta : ℝ))

theorem strategyBDoFRate_def {P : ℕ} (Q t etaHat alpha : ℕ) (eta : Fin P → ℕ) :
    strategyBDoFRate Q t etaHat alpha eta =
      ((nu1 Q t : ℝ) * (strategyBJM Q t etaHat alpha eta : ℝ) +
          strategyBJU Q t etaHat alpha eta) /
        ((nu1 Q t : ℝ) * (strategyBNM Q t etaHat alpha eta : ℝ) +
          (strategyBNU Q t etaHat alpha eta : ℝ)) := by
  rfl

/-- Equality of slot-count and subpacket-rate Strategy B DoF when `K_U = 0` or `nu1 Q t = 1`. -/
theorem strategyBDoFRate_eq_slot_of_eq {P : ℕ} (Q t etaHat alpha : ℕ) (eta : Fin P → ℕ)
    (h : ucCount etaHat eta = 0 ∨ nu1 Q t = 1) :
    strategyBDoFRate Q t etaHat alpha eta = strategyBDoFSlot Q t etaHat alpha eta := by
  rw [strategyBDoFRate_def, strategyBDoFSlot_def]
  rcases h with hKU | hnu
  · have hJU : strategyBJU Q t etaHat alpha eta = 0 := by
      rw [strategyBJU_def, hKU]
      simp
    have hNU : strategyBNU Q t etaHat alpha eta = 0 :=
      strategyBNU_eq_zero_of_ucCount_eq_zero hKU
    rw [hJU, hNU, Nat.cast_zero, add_zero, add_zero, add_zero, add_zero]
    have hnu_ne : (nu1 Q t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (nu1_pos Q t).ne'
    exact mul_div_mul_left _ _ hnu_ne
  · rw [hnu, Nat.cast_one, one_mul, one_mul]

/-- Slot-count DoF theorem for Strategy B across both `K_U = 0` and `K_U ≠ 0`, together with
the per-user transmission summation matching `strategyBJM` and greedy UC round count
`strategyBNU`. -/
theorem thm_dof_strategyB_slot {P : ℕ} (Q t etaHat alpha : ℕ) (eta : Fin P → ℕ)
    (hQ : 2 ≤ Q) (hQP : Q ≤ P) (hpos : 0 < etaHat)
    (hQeq : Q = t + alpha / etaHat + 1) (hanti : Antitone eta) :
    (∑ u ∈ ccUserSet etaHat eta,
      ∑ r : Fin P,
        ∑ c : Fin (P - Q + 1),
          ∑ I ∈ strategyBI P Q (Fin.castLE (by omega) c),
            ∑ m : Fin etaHat, ∑ _s : Fin (nu2 Q t),
              (if strategyBServesUser etaHat (theta alpha etaHat) eta r
                  (Fin.castLE (by omega) c) I m u then 1 else 0)) =
      strategyBJM Q t etaHat alpha eta ∧
    (ucCount etaHat eta = 0 →
      strategyBDoFSlot Q t etaHat alpha eta =
        ((totalUsers eta : ℝ) * ((P - 1).choose (Q - 1) : ℝ) *
            ((etaHat * t + alpha : ℕ) : ℝ) * (nu2 Q t : ℝ)) /
          (strategyBNM Q t etaHat alpha eta : ℝ)) ∧
    (ucCount etaHat eta ≠ 0 →
      strategyBDoFSlot Q t etaHat alpha eta =
        ((ccCount etaHat eta : ℝ) * ((P - 1).choose (Q - 1) : ℝ) *
            ((etaHat * t + alpha : ℕ) : ℝ) * (nu2 Q t : ℝ) +
          (ucCount etaHat eta : ℝ) * (1 - cacheRatio t P) * (P.choose t : ℝ) *
            (strategyBAlphaPrime P Q t etaHat alpha : ℝ)) /
          ((strategyBNM Q t etaHat alpha eta : ℝ) +
            (⌈((ucCount etaHat eta : ℝ) * (1 - cacheRatio t P) * (P.choose t : ℝ) *
              (strategyBAlphaPrime P Q t etaHat alpha : ℝ)) /
                min (ucCount etaHat eta : ℝ) (alpha : ℝ)⌉₊ : ℝ))) := by
  refine ⟨?_, ?_, ?_⟩
  · have hsum :
        ∀ u ∈ ccUserSet etaHat eta,
          (∑ r : Fin P,
            ∑ c : Fin (P - Q + 1),
              ∑ I ∈ strategyBI P Q (Fin.castLE (by omega) c),
                ∑ m : Fin etaHat, ∑ _s : Fin (nu2 Q t),
                  if strategyBServesUser etaHat (theta alpha etaHat) eta r
                      (Fin.castLE (by omega) c) I m u then 1 else 0) =
            (P - 1).choose (Q - 1) * nu2 Q t * (etaHat * t + alpha) :=
      fun u hu ↦ strategyB_user_count_total hQ hQP hpos hQeq eta hanti hu
    rw [Finset.sum_congr rfl hsum, Finset.sum_const, card_ccUserSet, smul_eq_mul,
      strategyBJM_def]
    ring
  · intro hKU
    have hK : ccCount etaHat eta = totalUsers eta := by
      have h := ccCount_add_ucCount etaHat eta
      omega
    have hJU : strategyBJU Q t etaHat alpha eta = 0 := by
      rw [strategyBJU_def, hKU]
      simp
    have hNU : strategyBNU Q t etaHat alpha eta = 0 :=
      strategyBNU_eq_zero_of_ucCount_eq_zero hKU
    rw [strategyBDoFSlot_def, hJU, hNU, Nat.cast_zero, add_zero, add_zero, strategyBJM_def, hK]
    push_cast
    ring
  · intro _
    rw [strategyBDoFSlot_def, strategyBJM_def, strategyBNU_def, strategyBJU_def]
    push_cast
    ring

/-- Subpacket-rate DoF theorem for Strategy B: total delivered subpackets across CC and UC
equal the exact total missing subpackets `totalUsers eta * (1 - cacheRatio t P) * P.choose t * α'`,
while `strategyBNU` matches the optimal greedy unicast round count `ucRounds_eq_ceil`. -/
theorem thm_dof_strategyB_rate {P : ℕ} (Q t etaHat alpha : ℕ) (eta : Fin P → ℕ)
    (hP : 1 ≤ P) (htP : t ≤ P) (htQ : t + 2 ≤ Q) (hQP : Q ≤ P)
    (hpos : 0 < etaHat) (hQeq : Q = t + alpha / etaHat + 1) (hanti : Antitone eta) :
    (∑ u ∈ ccUserSet etaHat eta, ∑ Θ ∈ miniFiles P t \ cacheSet t u.1,
      ∑ r : Fin P,
        ∑ c : Fin (P - Q + 1),
          ∑ I ∈ strategyBI P Q (Fin.castLE (by omega) c),
            ∑ m : Fin etaHat, ∑ s : Fin (nu2 Q t), ∑ n : Fin (nu2 Q t),
              (if strategyBActive etaHat (theta alpha etaHat) eta r
                    (Fin.castLE (by omega) c) m = 1 ∧
                  u ∈ strategyBSentUsers Q t etaHat (theta alpha etaHat) (nu1 Q t) eta r m s
                    (strategyBB r (Fin.castLE (by omega) c) I) n ∧
                  strategyBTheta Q t (strategyBB r (Fin.castLE (by omega) c) I) n = Θ
                then 1 else 0)) =
      nu1 Q t * strategyBJM Q t etaHat alpha eta ∧
    ((nu1 Q t : ℝ) * (strategyBJM Q t etaHat alpha eta : ℝ) +
      strategyBJU Q t etaHat alpha eta =
        (totalUsers eta : ℝ) * (1 - cacheRatio t P) * (P.choose t : ℝ) *
          (strategyBAlphaPrime P Q t etaHat alpha : ℝ)) ∧
    (0 < ucCount etaHat eta → 0 < alpha →
      let M := (P - 1).choose t * strategyBAlphaPrime P Q t etaHat alpha
      (Nat.iterate (ucStep alpha) (strategyBNU Q t etaHat alpha eta)
        (List.replicate (ucCount etaHat eta) M)).sum = 0 ∧
      ∀ k < strategyBNU Q t etaHat alpha eta,
        0 < (Nat.iterate (ucStep alpha) k (List.replicate (ucCount etaHat eta) M)).sum) := by
  refine ⟨?_, ?_, ?_⟩
  · have hinner :
        ∀ u ∈ ccUserSet etaHat eta, ∀ Θ ∈ miniFiles P t \ cacheSet t u.1,
          (∑ r : Fin P,
            ∑ c : Fin (P - Q + 1),
              ∑ I ∈ strategyBI P Q (Fin.castLE (by omega) c),
                ∑ m : Fin etaHat, ∑ s : Fin (nu2 Q t), ∑ n : Fin (nu2 Q t),
                  if strategyBActive etaHat (theta alpha etaHat) eta r
                        (Fin.castLE (by omega) c) m = 1 ∧
                      u ∈ strategyBSentUsers Q t etaHat (theta alpha etaHat) (nu1 Q t) eta r m s
                        (strategyBB r (Fin.castLE (by omega) c) I) n ∧
                      strategyBTheta Q t (strategyBB r (Fin.castLE (by omega) c) I) n = Θ
                    then 1 else 0) =
            strategyBAlphaPrime P Q t etaHat alpha := by
      intro u hu Θ hΘ
      rw [strategyBAlphaPrime_def]
      exact strategyB_uncached_minifile_count htQ hQP hpos hQeq eta hanti hu hΘ
    have hsum_u :
        ∀ u ∈ ccUserSet etaHat eta,
          (∑ Θ ∈ miniFiles P t \ cacheSet t u.1,
            ∑ r : Fin P,
              ∑ c : Fin (P - Q + 1),
                ∑ I ∈ strategyBI P Q (Fin.castLE (by omega) c),
                  ∑ m : Fin etaHat, ∑ s : Fin (nu2 Q t), ∑ n : Fin (nu2 Q t),
                    if strategyBActive etaHat (theta alpha etaHat) eta r
                          (Fin.castLE (by omega) c) m = 1 ∧
                        u ∈ strategyBSentUsers Q t etaHat (theta alpha etaHat) (nu1 Q t) eta r m s
                          (strategyBB r (Fin.castLE (by omega) c) I) n ∧
                        strategyBTheta Q t (strategyBB r (Fin.castLE (by omega) c) I) n = Θ
                      then 1 else 0) =
            (P - 1).choose t * strategyBAlphaPrime P Q t etaHat alpha := by
      intro u hu
      rw [Finset.sum_congr rfl (fun Θ hΘ ↦ hinner u hu Θ hΘ), Finset.sum_const,
        card_uncachedMiniFiles, smul_eq_mul]
    rw [Finset.sum_congr rfl hsum_u, Finset.sum_const, card_ccUserSet, smul_eq_mul,
      strategyBJM_def, strategyBAlphaPrime_def]
    have hid := strategyB_subpackets_identity (P := P) (Q := Q) (t := t)
      (etaHat := etaHat) (alpha := alpha) (by omega)
    calc
      ccCount etaHat eta *
          ((P - 1).choose t * ((etaHat * t + alpha) * nu1 Q t * (P - t - 1).choose (Q - t - 1)))
        = ccCount etaHat eta *
            ((P - 1).choose (Q - 1) * nu1 Q t * nu2 Q t * (etaHat * t + alpha)) := by
          rw [hid]
      _ = nu1 Q t *
            (ccCount etaHat eta * (P - 1).choose (Q - 1) * (etaHat * t + alpha) * nu2 Q t) := by
          ring
  · have hidR := strategyB_subpackets_identity_real (P := P) (Q := Q) (t := t)
      (etaHat := etaHat) (alpha := alpha) hP htP (by omega)
    have hK : ((ccCount etaHat eta + ucCount etaHat eta : ℕ) : ℝ) = (totalUsers eta : ℝ) := by
      rw [ccCount_add_ucCount]
    rw [strategyBJM_def, strategyBJU_def, strategyBAlphaPrime_def]
    calc
      (nu1 Q t : ℝ) * ((ccCount etaHat eta * (P - 1).choose (Q - 1) *
            (etaHat * t + alpha) * nu2 Q t : ℕ) : ℝ) +
          (ucCount etaHat eta : ℝ) * (1 - cacheRatio t P) * (P.choose t : ℝ) *
            (((etaHat * t + alpha) * nu1 Q t * (P - t - 1).choose (Q - t - 1) : ℕ) : ℝ)
        = (ccCount etaHat eta : ℝ) *
            ((P - 1).choose (Q - 1) * nu1 Q t * nu2 Q t * (etaHat * t + alpha) : ℝ) +
          (ucCount etaHat eta : ℝ) * (1 - cacheRatio t P) * (P.choose t : ℝ) *
            (((etaHat * t + alpha) * nu1 Q t * (P - t - 1).choose (Q - t - 1) : ℕ) : ℝ) := by
          push_cast; ring
      _ = ((ccCount etaHat eta : ℝ) + (ucCount etaHat eta : ℝ)) *
            (1 - cacheRatio t P) * (P.choose t : ℝ) *
            (((etaHat * t + alpha) * nu1 Q t * (P - t - 1).choose (Q - t - 1) : ℕ) : ℝ) := by
          rw [hidR]; ring
      _ = (totalUsers eta : ℝ) * (1 - cacheRatio t P) * (P.choose t : ℝ) *
            (((etaHat * t + alpha) * nu1 Q t * (P - t - 1).choose (Q - t - 1) : ℕ) : ℝ) := by
          push_cast at hK ⊢
          rw [hK]
  · intro hKU ha M
    have hNU : strategyBNU Q t etaHat alpha eta =
        ⌈((ucCount etaHat eta * M : ℕ) : ℝ) /
          min (ucCount etaHat eta : ℝ) (alpha : ℝ)⌉₊ := by
      rw [strategyBNU_def, strategyBJU_eq_natCast hP htP]
    rw [hNU]
    exact ucRounds_eq_ceil hKU ha

end StrategyBDoF

end

end Papers.arxiv_2304_11623
