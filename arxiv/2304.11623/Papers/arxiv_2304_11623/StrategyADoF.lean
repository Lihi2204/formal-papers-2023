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

public import Papers.arxiv_2304_11623.StrategyACounting

/-!
# Strategy A Unicast Scheduling and Achievable Degrees of Freedom

Formalization of the Strategy A per-mini-file subpacket split `β'`, coded caching (CC)
transmission count `T_M`, CC user-transmission service count `J_M`, unicast (UC) missing subpacket
count `J_U` and greedy unicast transmission count `T_U`, total uncached mini-file delivery
accounting, and closed-form achievable degrees-of-freedom (DoF) characterizations (both slot-count
and subpacket-rate normalized) from `arXiv:2304.11623v1`, verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2304_11623.strategyABetaPrime`: per-mini-file subpacket split `β'`.
- `Papers.arxiv_2304_11623.strategyA_subpackets_received_real_eq`: real-valued equivalence
  between per-user received subpackets and `(1 - γ) * P.choose t * β'`.
- `Papers.arxiv_2304_11623.strategyATM`, `Papers.arxiv_2304_11623.strategyAJM`: total CC
  transmission count `T_M` and CC user-transmission service count `J_M`.
- `Papers.arxiv_2304_11623.strategyAJU`, `Papers.arxiv_2304_11623.strategyATU`: UC missing
  subpacket count `J_U` and greedy unicast transmission count `T_U`.
- `Papers.arxiv_2304_11623.strategyA_total_uncached_deliveries`: total `(u, Λ)` uncached
  mini-file delivery identity matching `(Q - 1).choose (Q - t - 1) * J_M` and combining with
  `J_U` to `totalUsers * (1 - γ) * P.choose t * β'`.
- `Papers.arxiv_2304_11623.strategyADoFSlot`, `Papers.arxiv_2304_11623.strategyADoFRate`:
  slot-count and subpacket-rate normalized DoF of Strategy A.
- `Papers.arxiv_2304_11623.thm_dof_strategyA_slot`,
  `Papers.arxiv_2304_11623.thm_dof_strategyA_rate`,
  `Papers.arxiv_2304_11623.strategyADoFRate_eq_slot_of_eq`: closed-form DoF theorems and
  regime equality condition.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2304.11623v1`):
- Unicast (UC) delivery (Section `\label{section: UC}`): `strategyAJU`, `strategyATU`,
  `strategyATU_ucRounds`.
- Theorem `\label{thm: DoF}`, Equation `\label{eq: DoF thm}`, and Appendix
  `\label{subsection: proof A}`: `strategyABetaPrime`, `strategyATM`, `strategyAJM`,
  `strategyA_total_uncached_deliveries`, `strategyADoFSlot`, `strategyADoFRate`,
  `thm_dof_strategyA_slot`, `thm_dof_strategyA_rate`, `strategyADoFRate_eq_slot_of_eq`.

## Formalization Notes

- In `\label{eq: DoF thm}` for `K_U ≠ 0`, `J_M` counts CC user-transmission services while `J_U`
  counts UC subpackets, differing by `m = (Q - 1).choose (Q - t - 1)` when `K_U ≠ 0` and
  `Q > t + 1`; both `strategyADoFSlot` (the literal theorem formula) and `strategyADoFRate`
  (the subpacket-rate normalized formula) are formalized, with equality proven in
  `strategyADoFRate_eq_slot_of_eq` whenever `K_U = 0 ∨ Q = t + 1`.
-/

namespace Papers.arxiv_2304_11623

public section

section StrategyADoF

/-- Per-minifile subpacket split `β' = β * (P - t - 1).choose (Q - t - 1)` in Strategy A. -/
def strategyABetaPrime (P t Q beta : ℕ) : ℕ :=
  beta * (P - t - 1).choose (Q - t - 1)

theorem strategyABetaPrime_def (P t Q beta : ℕ) :
    strategyABetaPrime P t Q beta = beta * (P - t - 1).choose (Q - t - 1) := by rfl

@[simp]
theorem strategyABetaPrime_apply (P t Q beta : ℕ) :
    strategyABetaPrime P t Q beta = beta * (P - t - 1).choose (Q - t - 1) := by rfl

/-- Real-valued form of `strategyA_subpackets_received_eq`: total received subpackets per CC user
equal `(1 - γ) * P.choose t * β'`. -/
theorem strategyA_subpackets_received_real_eq {P Q t : ℕ} (beta : ℕ) (htQ : t + 1 ≤ Q)
    (hQP : Q ≤ P) :
    ((P - 1).choose (Q - 1) * beta * (Q - 1).choose (Q - t - 1) : ℝ) =
      (1 - cacheRatio t P) * (P.choose t : ℝ) * (strategyABetaPrime P t Q beta : ℝ) := by
  have hP : 1 ≤ P := by omega
  have htP : t ≤ P := by omega
  have hnat := strategyA_subpackets_received_eq (P := P) beta htQ
  have hreal : (((P - 1).choose (Q - 1) * beta * (Q - 1).choose (Q - t - 1) : ℕ) : ℝ) =
      (((P - 1).choose t * (beta * (P - t - 1).choose (Q - t - 1)) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hunc := card_uncachedMiniFiles_real hP htP ⟨0, hP⟩
  rw [card_uncachedMiniFiles] at hunc
  push_cast at hreal ⊢
  rw [hreal, strategyABetaPrime_apply, Nat.cast_mul, hunc]

/-- Total CC transmission count `T_M` of Strategy A, defined as the cardinality of
`strategyAActiveTriples`. -/
def strategyATM {P : ℕ} (beta etaHat Q : ℕ) (eta : Fin P → ℕ) (hQ : 1 ≤ Q)
    (hQP : Q ≤ P) : ℕ :=
  (strategyAActiveTriples beta etaHat Q eta hQ hQP).card

theorem strategyATM_def {P : ℕ} (beta etaHat Q : ℕ) (eta : Fin P → ℕ) (hQ : 1 ≤ Q)
    (hQP : Q ≤ P) :
    strategyATM beta etaHat Q eta hQ hQP =
      (strategyAActiveTriples beta etaHat Q eta hQ hQP).card := by rfl

/-- Closed-form expression `T_M = ∑ r : Fin (P - Q + 1), D(δ_r) * (P - r - 1).choose (Q - 1)`. -/
theorem strategyATM_eq {P : ℕ} (beta etaHat Q : ℕ) (eta : Fin P → ℕ) (hQ : 1 ≤ Q)
    (hQP : Q ≤ P) :
    strategyATM beta etaHat Q eta hQ hQP =
      ∑ r : Fin (P - Q + 1),
        strategyAD beta etaHat eta ⟨r.1, by omega⟩ * (P - r.1 - 1).choose (Q - 1) := by
  rw [strategyATM_def, strategyAActiveTriples_def]
  rw [Finset.card_biUnion (fun r₁ _ r₂ _ hne ↦ by
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_image] at hx₁ hx₂
    rcases hx₁ with ⟨_, _, rfl⟩
    rcases hx₂ with ⟨_, _, hEq⟩
    exact hne (congrArg Prod.fst hEq).symm)]
  have hcard :
      ∀ r : Fin (P - Q + 1),
        ((Finset.range (phiA beta etaHat eta ⟨r.1, by omega⟩) ×ˢ
            strategyATailProfiles Q (⟨r.1, by omega⟩ : Fin P)).image
            (fun p ↦ (r, p.1, p.2))).card =
          phiA beta etaHat eta ⟨r.1, by omega⟩ * (P - r.1 - 1).choose (Q - 1) := by
    intro r
    have hinj : Function.Injective (fun p : ℕ × Finset (Fin P) ↦ (r, p.1, p.2)) := by
      intro p₁ p₂ hEq
      exact Prod.ext (congrArg (fun t ↦ t.2.1) hEq) (congrArg (fun t ↦ t.2.2) hEq)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_product, Finset.card_range,
      card_strategyATailProfiles]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hdr : delta etaHat eta ⟨r.1, by omega⟩ = 0
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h hdr)), strategyAD_apply,
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hdr)), zero_mul]
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hdr)), strategyAD_apply,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hdr h)), hcard r]

/-- Positivity of `T_M` whenever `1 ≤ β`, `1 ≤ η̂`, `1 ≤ Q ≤ P`, and `η 0 ≥ 1`. -/
theorem strategyATM_pos {P : ℕ} {beta etaHat Q : ℕ} {eta : Fin P → ℕ}
    (hbeta : 1 ≤ beta) (hetaHat : 1 ≤ etaHat) (hQ : 1 ≤ Q) (hQP : Q ≤ P)
    (heta0 : 1 ≤ eta ⟨0, by omega⟩) :
    0 < strategyATM beta etaHat Q eta hQ hQP := by
  rw [strategyATM_eq]
  have h0_mem : (⟨0, Nat.succ_pos _⟩ : Fin (P - Q + 1)) ∈ Finset.univ := Finset.mem_univ _
  refine Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨⟨0, Nat.succ_pos _⟩, h0_mem, ?_⟩
  have hdelta0 : delta etaHat eta ⟨0, by omega⟩ ≠ 0 := by
    rw [delta_apply]
    omega
  have hphi0 : 0 < strategyAD beta etaHat eta ⟨0, by omega⟩ := by
    rw [strategyAD_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hdelta0)]
    exact lt_of_lt_of_le hbeta (beta_le_phiA _ _ _ _)
  have hchoose0 : 0 < (P - 0 - 1).choose (Q - 1) := Nat.choose_pos (by omega)
  exact Nat.mul_pos hphi0 hchoose0

/-- Total CC user-transmission services `J_M = ∑ x ∈ activeTriples, #(servedUsers x)`. -/
def strategyAJM {P : ℕ} (beta etaHat Q : ℕ) (eta : Fin P → ℕ) (hQ : 1 ≤ Q)
    (hQP : Q ≤ P) : ℕ :=
  ∑ x ∈ strategyAActiveTriples beta etaHat Q eta hQ hQP,
    (strategyAServedUsers beta etaHat eta ⟨x.1.1, by omega⟩ x.2.1 x.2.2).card

theorem strategyAJM_def {P : ℕ} (beta etaHat Q : ℕ) (eta : Fin P → ℕ) (hQ : 1 ≤ Q)
    (hQP : Q ≤ P) :
    strategyAJM beta etaHat Q eta hQ hQP =
      ∑ x ∈ strategyAActiveTriples beta etaHat Q eta hQ hQP,
        (strategyAServedUsers beta etaHat eta ⟨x.1.1, by omega⟩ x.2.1 x.2.2).card := by rfl

/-- Closed-form identity `J_M = K_M * (P - 1).choose (Q - 1) * β`. -/
theorem strategyAJM_eq {P : ℕ} (beta etaHat Q : ℕ) {eta : Fin P → ℕ}
    (hAnt : Antitone eta) (hQ : 1 ≤ Q) (hQP : Q ≤ P) :
    strategyAJM beta etaHat Q eta hQ hQP =
      ccCount etaHat eta * (P - 1).choose (Q - 1) * beta := by
  rw [strategyAJM_def]
  have hfilt :
      (∑ x ∈ strategyAActiveTriples beta etaHat Q eta hQ hQP,
          (strategyAServedUsers beta etaHat eta ⟨x.1.1, by omega⟩ x.2.1 x.2.2).card) =
        ∑ x ∈ strategyAActiveTriples beta etaHat Q eta hQ hQP,
          ((ccUserSet etaHat eta).filter (fun u ↦
            u ∈ strategyAServedUsers beta etaHat eta ⟨x.1.1, by omega⟩ x.2.1 x.2.2)).card := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    congr 1
    ext u
    simp only [Finset.mem_filter]
    exact ⟨fun hu ↦ ⟨strategyAServedUsers_subset_ccUserSet _ _ _ _ _ _ hu, hu⟩, fun h ↦ h.2⟩
  rw [hfilt]
  simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  have huser :
      ∀ u ∈ ccUserSet etaHat eta,
        (∑ x ∈ strategyAActiveTriples beta etaHat Q eta hQ hQP,
          if u ∈ strategyAServedUsers beta etaHat eta ⟨x.1.1, by omega⟩ x.2.1 x.2.2
          then 1 else 0) =
          beta * (P - 1).choose (Q - 1) := by
    intro u hu
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    exact strategyA_user_service_count beta etaHat Q hAnt hQ hQP hu
  rw [Finset.sum_congr rfl huser, Finset.sum_const, card_ccUserSet, smul_eq_mul]
  ring

/-- Total UC missing subpackets `J_U` across all users excluded from the CC delivery step. -/
def strategyAJU (P t Q beta etaHat : ℕ) (eta : Fin P → ℕ) : ℕ :=
  ∑ p : Fin P,
    (eta p - delta etaHat eta p) *
      ((miniFiles P t \ cacheSet t p).card * strategyABetaPrime P t Q beta)

theorem strategyAJU_def (P t Q beta etaHat : ℕ) (eta : Fin P → ℕ) :
    strategyAJU P t Q beta etaHat eta =
      ∑ p : Fin P,
        (eta p - delta etaHat eta p) *
          ((miniFiles P t \ cacheSet t p).card * strategyABetaPrime P t Q beta) := by rfl

theorem strategyAJU_eq (P t Q beta etaHat : ℕ) (eta : Fin P → ℕ) :
    strategyAJU P t Q beta etaHat eta =
      ucCount etaHat eta * (P - 1).choose t * strategyABetaPrime P t Q beta := by
  rw [strategyAJU_def, ucCount_def]
  simp_rw [card_uncachedMiniFiles]
  rw [← Finset.sum_mul, mul_assoc]

theorem strategyAJU_eq_zero_of_ucCount_eq_zero {P t Q beta etaHat : ℕ} {eta : Fin P → ℕ}
    (hKU : ucCount etaHat eta = 0) :
    strategyAJU P t Q beta etaHat eta = 0 := by
  rw [strategyAJU_eq, hKU, zero_mul, zero_mul]

theorem strategyAJU_real_eq {P : ℕ} (t Q beta etaHat : ℕ) (eta : Fin P → ℕ)
    (hP : 1 ≤ P) (htP : t ≤ P) :
    (strategyAJU P t Q beta etaHat eta : ℝ) =
      (ucCount etaHat eta : ℝ) * (1 - cacheRatio t P) * (P.choose t : ℝ) *
        (strategyABetaPrime P t Q beta : ℝ) := by
  rw [strategyAJU_eq]
  have hunc := card_uncachedMiniFiles_real hP htP ⟨0, hP⟩
  rw [card_uncachedMiniFiles] at hunc
  push_cast
  rw [hunc]
  ring

/-- Total count of `(u, Λ)` uncached mini-file deliveries across all CC users
`u ∈ ccUserSet etaHat eta` and uncached mini-files `Λ ∈ miniFiles P t \ cacheSet t u.1` equals
`(Q - 1).choose (Q - t - 1) * strategyAJM`, and combines with `strategyAJU` to match the total
missing subpackets `totalUsers * (1 - γ) * P.choose t * β'`. -/
theorem strategyA_total_uncached_deliveries {P : ℕ} (beta etaHat t Q : ℕ) {eta : Fin P → ℕ}
    (hAnt : Antitone eta) (htQ : t + 1 ≤ Q) (hQP : Q ≤ P) :
    (∑ u ∈ ccUserSet etaHat eta, ∑ Λ ∈ miniFiles P t \ cacheSet t u.1,
      ((strategyAActiveTriples beta etaHat Q eta (by omega) hQP).filter (fun x ↦
        u ∈ strategyAServedUsers beta etaHat eta ⟨x.1.1, by omega⟩ x.2.1 x.2.2 ∧
        Λ ∈ ((strategyAProfileGroup ⟨x.1.1, by omega⟩ x.2.2).erase u.1).powersetCard t)).card) =
      (Q - 1).choose (Q - t - 1) * strategyAJM beta etaHat Q eta (by omega) hQP ∧
    ((∑ u ∈ ccUserSet etaHat eta, ∑ Λ ∈ miniFiles P t \ cacheSet t u.1,
        ((strategyAActiveTriples beta etaHat Q eta (by omega) hQP).filter (fun x ↦
          u ∈ strategyAServedUsers beta etaHat eta ⟨x.1.1, by omega⟩ x.2.1 x.2.2 ∧
          Λ ∈ ((strategyAProfileGroup ⟨x.1.1, by omega⟩ x.2.2).erase u.1).powersetCard t)).card +
        strategyAJU P t Q beta etaHat eta : ℕ) : ℝ) =
      (totalUsers eta : ℝ) * (1 - cacheRatio t P) * (P.choose t : ℝ) *
        (strategyABetaPrime P t Q beta : ℝ) := by
  have hP : 1 ≤ P := by omega
  have htP : t ≤ P := by omega
  have hS_eq :
      (∑ u ∈ ccUserSet etaHat eta, ∑ Λ ∈ miniFiles P t \ cacheSet t u.1,
        ((strategyAActiveTriples beta etaHat Q eta (by omega) hQP).filter (fun x ↦
          u ∈ strategyAServedUsers beta etaHat eta ⟨x.1.1, by omega⟩ x.2.1 x.2.2 ∧
          Λ ∈ ((strategyAProfileGroup ⟨x.1.1, by omega⟩ x.2.2).erase u.1).powersetCard t)).card) =
        ccCount etaHat eta * ((P - 1).choose t * (beta * (P - t - 1).choose (Q - t - 1))) := by
    have hinner :
      ∀ u ∈ ccUserSet etaHat eta,
        (∑ Λ ∈ miniFiles P t \ cacheSet t u.1,
          ((strategyAActiveTriples beta etaHat Q eta (by omega) hQP).filter (fun x ↦
            u ∈ strategyAServedUsers beta etaHat eta ⟨x.1.1, by omega⟩ x.2.1 x.2.2 ∧
            Λ ∈ ((strategyAProfileGroup ⟨x.1.1, by omega⟩ x.2.2).erase u.1).powersetCard
              t)).card) =
          (P - 1).choose t * (beta * (P - t - 1).choose (Q - t - 1)) := by
      intro u hu
      have hterm :
          ∀ Λ ∈ miniFiles P t \ cacheSet t u.1,
            ((strategyAActiveTriples beta etaHat Q eta (by omega) hQP).filter (fun x ↦
              u ∈ strategyAServedUsers beta etaHat eta ⟨x.1.1, by omega⟩ x.2.1 x.2.2 ∧
              Λ ∈ ((strategyAProfileGroup ⟨x.1.1, by omega⟩ x.2.2).erase u.1).powersetCard
                t)).card =
              beta * (P - t - 1).choose (Q - t - 1) :=
        fun Λ hΛ ↦ strategyA_uncached_minifile_count beta etaHat t Q hAnt htQ hQP hu hΛ
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_uncachedMiniFiles, smul_eq_mul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, card_ccUserSet, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · rw [hS_eq, strategyAJM_eq beta etaHat Q hAnt (by omega) hQP]
    have hsub := strategyA_subpackets_received_eq (P := P) beta htQ
    calc ccCount etaHat eta * ((P - 1).choose t * (beta * (P - t - 1).choose (Q - t - 1)))
        = ccCount etaHat eta *
            ((P - 1).choose (Q - 1) * beta * (Q - 1).choose (Q - t - 1)) := by
          rw [hsub]
      _ = (Q - 1).choose (Q - t - 1) *
            (ccCount etaHat eta * (P - 1).choose (Q - 1) * beta) := by
          ring
  · rw [hS_eq, ← strategyABetaPrime_apply P t Q beta]
    have hunc := card_uncachedMiniFiles_real hP htP ⟨0, hP⟩
    rw [card_uncachedMiniFiles] at hunc
    have hJU := strategyAJU_real_eq t Q beta etaHat eta hP htP
    have htot : (ccCount etaHat eta : ℝ) + (ucCount etaHat eta : ℝ) = (totalUsers eta : ℝ) := by
      exact_mod_cast ccCount_add_ucCount etaHat eta
    push_cast
    rw [hJU, hunc]
    calc (ccCount etaHat eta : ℝ) *
            ((1 - cacheRatio t P) * (P.choose t : ℝ) * (strategyABetaPrime P t Q beta : ℝ)) +
          (ucCount etaHat eta : ℝ) * (1 - cacheRatio t P) * (P.choose t : ℝ) *
            (strategyABetaPrime P t Q beta : ℝ)
        = ((ccCount etaHat eta : ℝ) + (ucCount etaHat eta : ℝ)) *
            (1 - cacheRatio t P) * (P.choose t : ℝ) * (strategyABetaPrime P t Q beta : ℝ) := by
          ring
      _ = (totalUsers eta : ℝ) * (1 - cacheRatio t P) * (P.choose t : ℝ) *
            (strategyABetaPrime P t Q beta : ℝ) := by
          rw [htot]

/-- Total UC transmissions `T_U` executed by the greedy unicast scheduler. -/
noncomputable def strategyATU (P alpha beta etaHat t Q : ℕ) (eta : Fin P → ℕ) : ℕ :=
  if ucCount etaHat eta = 0 then 0
  else
    ⌈((ucCount etaHat eta * ((P - 1).choose t * strategyABetaPrime P t Q beta) : ℕ) : ℝ) /
      min (ucCount etaHat eta : ℝ) (alpha : ℝ)⌉₊

theorem strategyATU_def (P alpha beta etaHat t Q : ℕ) (eta : Fin P → ℕ) :
    strategyATU P alpha beta etaHat t Q eta =
      if ucCount etaHat eta = 0 then 0
      else
        ⌈((ucCount etaHat eta * ((P - 1).choose t * strategyABetaPrime P t Q beta) : ℕ) : ℝ) /
          min (ucCount etaHat eta : ℝ) (alpha : ℝ)⌉₊ := by rfl

theorem strategyATU_eq_zero_of_ucCount_eq_zero {P alpha beta etaHat t Q : ℕ} {eta : Fin P → ℕ}
    (hKU : ucCount etaHat eta = 0) :
    strategyATU P alpha beta etaHat t Q eta = 0 := by
  rw [strategyATU_def, ite_eq_left_iff.mpr (fun h ↦ absurd hKU h)]

theorem strategyATU_real_eq {P : ℕ} (alpha beta etaHat t Q : ℕ) (eta : Fin P → ℕ)
    (hP : 1 ≤ P) (htP : t ≤ P) (hKU : ucCount etaHat eta ≠ 0) :
    strategyATU P alpha beta etaHat t Q eta =
      ⌈((ucCount etaHat eta : ℝ) * (1 - cacheRatio t P) * (P.choose t : ℝ) *
          (strategyABetaPrime P t Q beta : ℝ)) /
        min (ucCount etaHat eta : ℝ) (alpha : ℝ)⌉₊ := by
  rw [strategyATU_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hKU)]
  have hunc := card_uncachedMiniFiles_real hP htP ⟨0, hP⟩
  rw [card_uncachedMiniFiles] at hunc
  congr 2
  push_cast
  rw [hunc]
  ring

/-- Greedy unicast delivery empties all `ucCount` excluded users' `(P - 1).choose t * β'` missing
subpackets in exact `strategyATU` transmissions, and no fewer. -/
theorem strategyATU_ucRounds {P : ℕ} (alpha beta etaHat t Q : ℕ) (eta : Fin P → ℕ)
    (hKU : 0 < ucCount etaHat eta) (ha : 0 < alpha) :
    (Nat.iterate (ucStep alpha) (strategyATU P alpha beta etaHat t Q eta)
        (List.replicate (ucCount etaHat eta)
          ((P - 1).choose t * strategyABetaPrime P t Q beta))).sum = 0 ∧
      ∀ s < strategyATU P alpha beta etaHat t Q eta,
        0 < (Nat.iterate (ucStep alpha) s
          (List.replicate (ucCount etaHat eta)
            ((P - 1).choose t * strategyABetaPrime P t Q beta))).sum := by
  have hne : ucCount etaHat eta ≠ 0 := Nat.ne_of_gt hKU
  rw [strategyATU_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
  exact ucRounds_eq_ceil hKU ha

/-- Slot-count DoF `(J_M + J_U) / (T_M + T_U)` of Strategy A. -/
noncomputable def strategyADoFSlot {P : ℕ} (alpha beta etaHat t Q : ℕ) (eta : Fin P → ℕ)
    (hQ : 1 ≤ Q) (hQP : Q ≤ P) : ℝ :=
  ((strategyAJM beta etaHat Q eta hQ hQP + strategyAJU P t Q beta etaHat eta : ℕ) : ℝ) /
    ((strategyATM beta etaHat Q eta hQ hQP + strategyATU P alpha beta etaHat t Q eta : ℕ) : ℝ)

theorem strategyADoFSlot_def {P : ℕ} (alpha beta etaHat t Q : ℕ) (eta : Fin P → ℕ)
    (hQ : 1 ≤ Q) (hQP : Q ≤ P) :
    strategyADoFSlot alpha beta etaHat t Q eta hQ hQP =
      ((strategyAJM beta etaHat Q eta hQ hQP + strategyAJU P t Q beta etaHat eta : ℕ) : ℝ) /
        ((strategyATM beta etaHat Q eta hQ hQP +
          strategyATU P alpha beta etaHat t Q eta : ℕ) : ℝ) := by rfl

/-- Subpacket-rate normalized DoF `(m * J_M + J_U) / (m * T_M + T_U)` of Strategy A, where
`m = (Q - 1).choose (Q - t - 1)` is the number of subpackets per served CC user per slot. -/
noncomputable def strategyADoFRate {P : ℕ} (alpha beta etaHat t Q : ℕ) (eta : Fin P → ℕ)
    (hQ : 1 ≤ Q) (hQP : Q ≤ P) : ℝ :=
  (((Q - 1).choose (Q - t - 1) * strategyAJM beta etaHat Q eta hQ hQP +
      strategyAJU P t Q beta etaHat eta : ℕ) : ℝ) /
    (((Q - 1).choose (Q - t - 1) * strategyATM beta etaHat Q eta hQ hQP +
      strategyATU P alpha beta etaHat t Q eta : ℕ) : ℝ)

theorem strategyADoFRate_def {P : ℕ} (alpha beta etaHat t Q : ℕ) (eta : Fin P → ℕ)
    (hQ : 1 ≤ Q) (hQP : Q ≤ P) :
    strategyADoFRate alpha beta etaHat t Q eta hQ hQP =
      (((Q - 1).choose (Q - t - 1) * strategyAJM beta etaHat Q eta hQ hQP +
          strategyAJU P t Q beta etaHat eta : ℕ) : ℝ) /
        (((Q - 1).choose (Q - t - 1) * strategyATM beta etaHat Q eta hQ hQP +
          strategyATU P alpha beta etaHat t Q eta : ℕ) : ℝ) := by rfl

/-- Closed-form slot-count DoF of Strategy A when `K_U = 0`. -/
theorem thm_dof_strategyA_slot_of_ucCount_eq_zero {P : ℕ} (alpha beta etaHat t Q : ℕ)
    {eta : Fin P → ℕ} (hAnt : Antitone eta) (hQ : 1 ≤ Q) (hQP : Q ≤ P)
    (hKU : ucCount etaHat eta = 0) :
    strategyADoFSlot alpha beta etaHat t Q eta hQ hQP =
      ((totalUsers eta : ℝ) * ((P - 1).choose (Q - 1) : ℝ) * (beta : ℝ)) /
        (∑ r : Fin (P - Q + 1),
          (strategyAD beta etaHat eta ⟨r.1, by omega⟩ : ℝ) *
            ((P - r.1 - 1).choose (Q - 1) : ℝ)) := by
  have hKeq : ccCount etaHat eta = totalUsers eta := by
    have hsum := ccCount_add_ucCount etaHat eta
    rw [hKU, add_zero] at hsum
    exact hsum
  rw [strategyADoFSlot_def, strategyAJM_eq beta etaHat Q hAnt hQ hQP, hKeq,
    strategyAJU_eq_zero_of_ucCount_eq_zero hKU,
    strategyATU_eq_zero_of_ucCount_eq_zero hKU, strategyATM_eq]
  push_cast
  simp

/-- Closed-form slot-count DoF of Strategy A when `K_U ≠ 0`. -/
theorem thm_dof_strategyA_slot_of_ucCount_ne_zero {P : ℕ} (alpha beta etaHat t Q : ℕ)
    {eta : Fin P → ℕ} (hAnt : Antitone eta) (htQ : t + 1 ≤ Q) (hQP : Q ≤ P)
    (hKU : ucCount etaHat eta ≠ 0) :
    strategyADoFSlot alpha beta etaHat t Q eta (by omega) hQP =
      ((ccCount etaHat eta : ℝ) * ((P - 1).choose (Q - 1) : ℝ) * (beta : ℝ) +
          (ucCount etaHat eta : ℝ) * (1 - cacheRatio t P) * (P.choose t : ℝ) *
            (strategyABetaPrime P t Q beta : ℝ)) /
        ((∑ r : Fin (P - Q + 1),
            (strategyAD beta etaHat eta ⟨r.1, by omega⟩ : ℝ) *
              ((P - r.1 - 1).choose (Q - 1) : ℝ)) +
          (⌈((ucCount etaHat eta : ℝ) * (1 - cacheRatio t P) * (P.choose t : ℝ) *
              (strategyABetaPrime P t Q beta : ℝ)) /
            min (ucCount etaHat eta : ℝ) (alpha : ℝ)⌉₊ : ℝ)) := by
  have hQ : 1 ≤ Q := by omega
  have hP : 1 ≤ P := by omega
  have htP : t ≤ P := by omega
  rw [strategyADoFSlot_def]
  push_cast
  rw [strategyAJM_eq beta etaHat Q hAnt hQ hQP, strategyAJU_real_eq t Q beta etaHat eta hP htP,
    strategyATM_eq, strategyATU_real_eq alpha beta etaHat t Q eta hP htP hKU]
  push_cast
  rfl

/-- Achievable slot-count DoF of Strategy A across both `K_U = 0` and `K_U ≠ 0` branches. -/
theorem thm_dof_strategyA_slot {P : ℕ} (alpha beta etaHat t Q : ℕ) {eta : Fin P → ℕ}
    (hAnt : Antitone eta) (htQ : t + 1 ≤ Q) (hQP : Q ≤ P) :
    strategyADoFSlot alpha beta etaHat t Q eta (by omega) hQP =
      if ucCount etaHat eta = 0 then
        ((totalUsers eta : ℝ) * ((P - 1).choose (Q - 1) : ℝ) * (beta : ℝ)) /
          (∑ r : Fin (P - Q + 1),
            (strategyAD beta etaHat eta ⟨r.1, by omega⟩ : ℝ) *
              ((P - r.1 - 1).choose (Q - 1) : ℝ))
      else
        ((ccCount etaHat eta : ℝ) * ((P - 1).choose (Q - 1) : ℝ) * (beta : ℝ) +
            (ucCount etaHat eta : ℝ) * (1 - cacheRatio t P) * (P.choose t : ℝ) *
              (strategyABetaPrime P t Q beta : ℝ)) /
          ((∑ r : Fin (P - Q + 1),
              (strategyAD beta etaHat eta ⟨r.1, by omega⟩ : ℝ) *
                ((P - r.1 - 1).choose (Q - 1) : ℝ)) +
            (⌈((ucCount etaHat eta : ℝ) * (1 - cacheRatio t P) * (P.choose t : ℝ) *
                (strategyABetaPrime P t Q beta : ℝ)) /
              min (ucCount etaHat eta : ℝ) (alpha : ℝ)⌉₊ : ℝ)) := by
  have hQ : 1 ≤ Q := by omega
  split_ifs with hKU
  · exact thm_dof_strategyA_slot_of_ucCount_eq_zero alpha beta etaHat t Q hAnt hQ hQP hKU
  · exact thm_dof_strategyA_slot_of_ucCount_ne_zero alpha beta etaHat t Q hAnt htQ hQP hKU

/-- Subpacket-rate normalized DoF of Strategy A across both `K_U = 0` and `K_U ≠ 0` branches. -/
theorem thm_dof_strategyA_rate {P : ℕ} (alpha beta etaHat t Q : ℕ) {eta : Fin P → ℕ}
    (hAnt : Antitone eta) (htQ : t + 1 ≤ Q) (hQP : Q ≤ P) :
    strategyADoFRate alpha beta etaHat t Q eta (by omega) hQP =
      if ucCount etaHat eta = 0 then
        ((totalUsers eta : ℝ) * ((P - 1).choose (Q - 1) : ℝ) * (beta : ℝ)) /
          (∑ r : Fin (P - Q + 1),
            (strategyAD beta etaHat eta ⟨r.1, by omega⟩ : ℝ) *
              ((P - r.1 - 1).choose (Q - 1) : ℝ))
      else
        ((totalUsers eta : ℝ) * (1 - cacheRatio t P) * (P.choose t : ℝ) *
            (strategyABetaPrime P t Q beta : ℝ)) /
          (((Q - 1).choose (Q - t - 1) : ℝ) *
              (∑ r : Fin (P - Q + 1),
                (strategyAD beta etaHat eta ⟨r.1, by omega⟩ : ℝ) *
                  ((P - r.1 - 1).choose (Q - 1) : ℝ)) +
            (⌈((ucCount etaHat eta : ℝ) * (1 - cacheRatio t P) * (P.choose t : ℝ) *
                (strategyABetaPrime P t Q beta : ℝ)) /
              min (ucCount etaHat eta : ℝ) (alpha : ℝ)⌉₊ : ℝ)) := by
  have hQ : 1 ≤ Q := by omega
  have hP : 1 ≤ P := by omega
  have htP : t ≤ P := by omega
  have hm_pos : 0 < (Q - 1).choose (Q - t - 1) := Nat.choose_pos (by omega)
  have hm_ne : ((Q - 1).choose (Q - t - 1) : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm_pos
  split_ifs with hKU
  · have hKeq : ccCount etaHat eta = totalUsers eta := by
      have hsum := ccCount_add_ucCount etaHat eta
      rw [hKU, add_zero] at hsum
      exact hsum
    rw [strategyADoFRate_def, strategyAJM_eq beta etaHat Q hAnt hQ hQP, hKeq,
      strategyAJU_eq_zero_of_ucCount_eq_zero hKU,
      strategyATU_eq_zero_of_ucCount_eq_zero hKU, strategyATM_eq]
    push_cast
    simp only [add_zero]
    rw [mul_div_mul_left _ _ hm_ne]
  · have hdeliv := strategyA_total_uncached_deliveries beta etaHat t Q hAnt htQ hQP
    rw [strategyADoFRate_def, ← hdeliv.1, hdeliv.2, strategyATM_eq,
      strategyATU_real_eq alpha beta etaHat t Q eta hP htP hKU]
    push_cast
    rfl

/-- Agreement between the subpacket-rate normalized DoF and slot-count DoF whenever `K_U = 0` or
`Q = t + 1`. -/
theorem strategyADoFRate_eq_slot_of_eq {P : ℕ} (alpha beta etaHat t Q : ℕ) (eta : Fin P → ℕ)
    (htQ : t + 1 ≤ Q) (hQP : Q ≤ P) (h : ucCount etaHat eta = 0 ∨ Q = t + 1) :
    strategyADoFRate alpha beta etaHat t Q eta (by omega) hQP =
      strategyADoFSlot alpha beta etaHat t Q eta (by omega) hQP := by
  rw [strategyADoFRate_def, strategyADoFSlot_def]
  rcases h with hKU | rfl
  · have hm_pos : 0 < (Q - 1).choose (Q - t - 1) := Nat.choose_pos (by omega)
    have hm_ne : ((Q - 1).choose (Q - t - 1) : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm_pos
    rw [strategyAJU_eq_zero_of_ucCount_eq_zero hKU, strategyATU_eq_zero_of_ucCount_eq_zero hKU]
    push_cast
    simp only [add_zero]
    exact mul_div_mul_left _ _ hm_ne
  · have hsub : t + 1 - t - 1 = 0 := by omega
    rw [hsub, Nat.choose_zero_right, one_mul, one_mul]

end StrategyADoF

end

end Papers.arxiv_2304_11623
