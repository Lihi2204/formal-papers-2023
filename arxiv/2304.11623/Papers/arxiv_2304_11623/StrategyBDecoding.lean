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

public import Papers.arxiv_2304_11623.StrategyBElevation

/-!
# Strategy B Profile Selection and Zero-Forcing Signal Decoding

Profile subset indexing (`𝒞(n)`, `Θ_n`), transmission activity indicator `I^+(δ̄_c, ℰ_r^m)`,
active and transmitted user sets, and MISO zero-forcing signal construction and decoding for
Transmission Strategy B (`α > η̂` with non-integer `α / η̂`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2304_11623.strategyBC`, `strategyBTheta`, `strategyBActive`: `(Q - 1 - t)`-subset
  enumeration `𝒞(n)`, complementary mini-file index `Θ_n = B \ 𝒞(n)`, and active transmission
  indicator `I^+(δ̄_c, ℰ_r^m)`.
- `Papers.arxiv_2304_11623.strategyBActiveUsers`, `card_strategyBActiveUsers_le`,
  `strategyBSentUsers`: active zero-forcing user set (of size `≤ α`) and transmitted user set
  excluding phantom users.
- `Papers.arxiv_2304_11623.strategyBSignal`, `strategyB_received_signal_eq`: MISO zero-forcing
  transmission vector and interference-free recovery of `ν₁` uncached desired subpackets after
  cache subtraction.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2304.11623v1`):
- Strategy B profile indexing, activity indicator, and transmission vector
  (Section `\label{subsection: strategy B}`): `strategyBC`, `strategyBTheta`, `strategyBActive`,
  `strategyBActiveUsers`, `strategyBSentUsers`, `strategyBSignal`.
- Zero-forcing feasibility and subpacket decoding (Section `\label{subsection: strategy B}` and
  Appendix `\label{subsection: proof B}`): `card_strategyBActiveUsers_le`,
  `strategyB_received_signal_eq`.
-/

namespace Papers.arxiv_2304_11623

public section

section StrategyBProfileSelection

/-- `(Q - 1 - t)`-subset `𝒞(n)` of `B` indexed over `n : Fin (nu2 Q t)` via `Finset.equivFin`
whenever `B.card = Q - 1`. -/
noncomputable def strategyBC {P : ℕ} (Q t : ℕ) (B : Finset (Fin P))
    (n : Fin (nu2 Q t)) : Finset (Fin P) :=
  if hB : (B.powersetCard (Q - 1 - t)).card = nu2 Q t then
    ((Finset.equivFin (B.powersetCard (Q - 1 - t))).symm (Fin.cast hB.symm n)).1
  else ∅

theorem strategyBC_def {P : ℕ} (Q t : ℕ) (B : Finset (Fin P)) (n : Fin (nu2 Q t)) :
    strategyBC Q t B n =
      if hB : (B.powersetCard (Q - 1 - t)).card = nu2 Q t then
        ((Finset.equivFin (B.powersetCard (Q - 1 - t))).symm (Fin.cast hB.symm n)).1
      else ∅ := by
  rfl

private theorem card_powersetCard_eq_nu2 {P : ℕ} {Q t : ℕ} {B : Finset (Fin P)}
    (hB : B.card = Q - 1) :
    (B.powersetCard (Q - 1 - t)).card = nu2 Q t := by
  rw [Finset.card_powersetCard, hB, nu2_apply, Nat.sub_right_comm]

theorem strategyBC_mem_powersetCard {P : ℕ} {Q t : ℕ} {B : Finset (Fin P)}
    (hB : B.card = Q - 1) (n : Fin (nu2 Q t)) :
    strategyBC Q t B n ∈ B.powersetCard (Q - 1 - t) := by
  have hcard : (B.powersetCard (Q - 1 - t)).card = nu2 Q t := card_powersetCard_eq_nu2 hB
  rw [strategyBC_def, dite_eq_left_of_eq_true (eq_true hcard)]
  exact ((Finset.equivFin (B.powersetCard (Q - 1 - t))).symm (Fin.cast hcard.symm n)).2

theorem strategyBC_subset {P : ℕ} {Q t : ℕ} {B : Finset (Fin P)}
    (hB : B.card = Q - 1) (n : Fin (nu2 Q t)) :
    strategyBC Q t B n ⊆ B :=
  (Finset.mem_powersetCard.mp (strategyBC_mem_powersetCard hB n)).1

theorem card_strategyBC {P : ℕ} {Q t : ℕ} {B : Finset (Fin P)}
    (hB : B.card = Q - 1) (n : Fin (nu2 Q t)) :
    (strategyBC Q t B n).card = Q - 1 - t :=
  (Finset.mem_powersetCard.mp (strategyBC_mem_powersetCard hB n)).2

theorem strategyBC_injective {P : ℕ} {Q t : ℕ} {B : Finset (Fin P)}
    (hB : B.card = Q - 1) : Function.Injective (strategyBC Q t B) := by
  intro n₁ n₂ hEq
  have hcard : (B.powersetCard (Q - 1 - t)).card = nu2 Q t := card_powersetCard_eq_nu2 hB
  simp only [strategyBC_def, dite_eq_left_of_eq_true (eq_true hcard)] at hEq
  have hsub :
      (Finset.equivFin (B.powersetCard (Q - 1 - t))).symm (Fin.cast hcard.symm n₁) =
        (Finset.equivFin (B.powersetCard (Q - 1 - t))).symm (Fin.cast hcard.symm n₂) :=
    Subtype.ext hEq
  have hcast : Fin.cast hcard.symm n₁ = Fin.cast hcard.symm n₂ :=
    (Finset.equivFin (B.powersetCard (Q - 1 - t))).symm.injective hsub
  exact Fin.cast_injective _ hcast

theorem exists_strategyBC_eq {P : ℕ} {Q t : ℕ} {B : Finset (Fin P)}
    (hB : B.card = Q - 1) {C : Finset (Fin P)} (hC : C ∈ B.powersetCard (Q - 1 - t)) :
    ∃! n : Fin (nu2 Q t), strategyBC Q t B n = C := by
  have hcard : (B.powersetCard (Q - 1 - t)).card = nu2 Q t := card_powersetCard_eq_nu2 hB
  refine ⟨Fin.cast hcard (Finset.equivFin (B.powersetCard (Q - 1 - t)) ⟨C, hC⟩), ?_, ?_⟩
  · dsimp only
    rw [strategyBC_def, dite_eq_left_of_eq_true (eq_true hcard)]
    simp
  · intro n hn
    apply strategyBC_injective hB
    rw [hn, strategyBC_def, dite_eq_left_of_eq_true (eq_true hcard)]
    simp

/-- Complementary mini-file index `Θ_n = B \ 𝒞(n)` of size `t`. -/
noncomputable def strategyBTheta {P : ℕ} (Q t : ℕ) (B : Finset (Fin P))
    (n : Fin (nu2 Q t)) : Finset (Fin P) :=
  B \ strategyBC Q t B n

theorem strategyBTheta_def {P : ℕ} (Q t : ℕ) (B : Finset (Fin P)) (n : Fin (nu2 Q t)) :
    strategyBTheta Q t B n = B \ strategyBC Q t B n := by
  rfl

theorem card_strategyBTheta {P : ℕ} {Q t : ℕ} {B : Finset (Fin P)}
    (htQ : t + 1 ≤ Q) (hB : B.card = Q - 1) (n : Fin (nu2 Q t)) :
    (strategyBTheta Q t B n).card = t := by
  rw [strategyBTheta_def, Finset.card_sdiff_of_subset (strategyBC_subset hB n), hB,
    card_strategyBC hB n]
  omega

theorem strategyBTheta_mem_miniFiles {P : ℕ} {Q t : ℕ} {B : Finset (Fin P)}
    (htQ : t + 1 ≤ Q) (hB : B.card = Q - 1) (n : Fin (nu2 Q t)) :
    strategyBTheta Q t B n ∈ miniFiles P t :=
  (mem_miniFiles_iff _).mpr (card_strategyBTheta htQ hB n)

theorem strategyBTheta_mem_cacheSet_iff {P : ℕ} {Q t : ℕ} {B : Finset (Fin P)}
    (htQ : t + 1 ≤ Q) (hB : B.card = Q - 1) (n : Fin (nu2 Q t)) (p : Fin P) :
    strategyBTheta Q t B n ∈ cacheSet t p ↔ p ∈ B ∧ p ∉ strategyBC Q t B n := by
  rw [mem_cacheSet_iff, card_strategyBTheta htQ hB n, strategyBTheta_def, Finset.mem_sdiff,
    and_iff_right rfl]

theorem strategyBTheta_injective {P : ℕ} {Q t : ℕ} {B : Finset (Fin P)}
    (hB : B.card = Q - 1) : Function.Injective (strategyBTheta Q t B) := by
  intro n₁ n₂ hEq
  apply strategyBC_injective hB
  have h1 := strategyBC_subset hB n₁
  have h2 := strategyBC_subset hB n₂
  rw [strategyBTheta_def, strategyBTheta_def] at hEq
  calc
    strategyBC Q t B n₁ = B \ (B \ strategyBC Q t B n₁) := (Finset.sdiff_sdiff_eq_self h1).symm
    _ = B \ (B \ strategyBC Q t B n₂) := by rw [hEq]
    _ = strategyBC Q t B n₂ := Finset.sdiff_sdiff_eq_self h2

theorem card_filter_mem_strategyBC {P : ℕ} {Q t : ℕ} {B : Finset (Fin P)}
    (htQ : t + 2 ≤ Q) (hB : B.card = Q - 1) {p : Fin P} (hp : p ∈ B) :
    (Finset.univ.filter fun n : Fin (nu2 Q t) ↦ p ∈ strategyBC Q t B n).card = nu1 Q t := by
  let S : Finset (Finset (Fin P)) := (B.erase p).powersetCard (Q - t - 2)
  have hScard : S.card = nu1 Q t := by
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem hp, hB, nu1_apply]
    congr 1
  have himg :
      (Finset.univ.filter fun n : Fin (nu2 Q t) ↦ p ∈ strategyBC Q t B n).image
          (fun n ↦ (strategyBC Q t B n).erase p) = S := by
    ext A
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨n, hpn, rfl⟩
      refine ⟨Finset.erase_subset_erase p (strategyBC_subset hB n), ?_⟩
      rw [Finset.card_erase_of_mem hpn, card_strategyBC hB n]
      omega
    · rintro ⟨hAsub, hAcard⟩
      have hpA : p ∉ A := fun h ↦ (Finset.mem_erase.mp (hAsub h)).1 rfl
      have hins_mem : insert p A ∈ B.powersetCard (Q - 1 - t) := by
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.insert_subset_iff.mpr ⟨hp, hAsub.trans (Finset.erase_subset p B)⟩, ?_⟩
        rw [Finset.card_insert_of_notMem hpA, hAcard]
        omega
      rcases (exists_strategyBC_eq hB hins_mem).exists with ⟨n, hn⟩
      refine ⟨n, ?_, ?_⟩
      · rw [hn]
        exact Finset.mem_insert_self p A
      · rw [hn]
        exact Finset.erase_insert hpA
  have hinj :
      (↑(Finset.univ.filter fun n : Fin (nu2 Q t) ↦ p ∈ strategyBC Q t B n) :
        Set (Fin (nu2 Q t))).InjOn (fun n ↦ (strategyBC Q t B n).erase p) := by
    intro n₁ hn₁ n₂ hn₂ hEq
    rw [Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
    dsimp only at hEq
    apply strategyBC_injective hB
    have he₁ := Finset.insert_erase hn₁.2
    have he₂ := Finset.insert_erase hn₂.2
    rw [← he₁, ← he₂, hEq]
  rw [← hScard, ← himg, Finset.card_image_of_injOn hinj]

/-- Transmission activity indicator `I^+(δ̄_c, ℰ_r^m)`: `0` when both `ℰ_r^m` is empty (all
phantom) and `δ_{r.succAbove c} = 0`; otherwise `1`. -/
def strategyBActive {P : ℕ} (etaHat theta : ℕ) (eta : Fin P → ℕ) (r : Fin P)
    (c : Fin (P - 1)) (m : Fin etaHat) : ℕ :=
  if strategyBERealUsers etaHat theta eta r m = ∅ ∧
      delta etaHat eta (skipProfile r c) = 0 then 0 else 1

theorem strategyBActive_def {P : ℕ} (etaHat theta : ℕ) (eta : Fin P → ℕ) (r : Fin P)
    (c : Fin (P - 1)) (m : Fin etaHat) :
    strategyBActive etaHat theta eta r c m =
      if strategyBERealUsers etaHat theta eta r m = ∅ ∧
          delta etaHat eta (skipProfile r c) = 0 then 0 else 1 := by
  rfl

theorem strategyBActive_eq_zero_iff {P : ℕ} (etaHat theta : ℕ) (eta : Fin P → ℕ) (r : Fin P)
    (c : Fin (P - 1)) (m : Fin etaHat) :
    strategyBActive etaHat theta eta r c m = 0 ↔
      strategyBERealUsers etaHat theta eta r m = ∅ ∧
        delta etaHat eta (skipProfile r c) = 0 := by
  rw [strategyBActive_def]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨False.elim, fun h0 ↦ absurd h0 h⟩

theorem strategyBActive_eq_one_iff {P : ℕ} (etaHat theta : ℕ) (eta : Fin P → ℕ) (r : Fin P)
    (c : Fin (P - 1)) (m : Fin etaHat) :
    strategyBActive etaHat theta eta r c m = 1 ↔
      (strategyBERealUsers etaHat theta eta r m).Nonempty ∨
        0 < delta etaHat eta (skipProfile r c) := by
  rw [strategyBActive_def]
  split_ifs with h
  · simp only [false_iff, not_or, Finset.not_nonempty_iff_eq_empty, not_lt, Nat.le_zero]
    exact h
  · simp only [true_iff]
    simp only [not_and_or, ← ne_eq, ← Finset.nonempty_iff_ne_empty, ← Nat.pos_iff_ne_zero] at h
    exact h

theorem strategyBActive_eq_one_of_mem_realUsers {P : ℕ} {etaHat theta : ℕ} {eta : Fin P → ℕ}
    {r : Fin P} (c : Fin (P - 1)) {m : Fin etaHat} {u : User eta}
    (hu : u ∈ strategyBERealUsers etaHat theta eta r m) :
    strategyBActive etaHat theta eta r c m = 1 :=
  (strategyBActive_eq_one_iff etaHat theta eta r c m).mpr (Or.inl ⟨u, hu⟩)

theorem strategyBActive_eq_one_of_mem_strategyBB {P Q : ℕ} {etaHat theta : ℕ}
    {eta : Fin P → ℕ} (hanti : Antitone eta) {r : Fin P} {c : Fin (P - 1)}
    {I : Finset (Fin (P - 1))} (hI : I ∈ strategyBI P Q c) (m : Fin etaHat)
    {u : User eta} (hu_cc : u ∈ ccUserSet etaHat eta) (huB : u.1 ∈ strategyBB r c I) :
    strategyBActive etaHat theta eta r c m = 1 := by
  rw [strategyBActive_eq_one_iff]
  right
  rw [mem_ccUserSet_iff] at hu_cc
  have hpos_u : 0 < delta etaHat eta u.1 := lt_of_le_of_lt (Nat.zero_le _) hu_cc
  have hle : skipProfile r c ≤ u.1 := by
    rw [strategyBB_def, Finset.mem_insert, Finset.mem_image] at huB
    rcases huB with hEq | ⟨q, hqI, hqEq⟩
    · rw [hEq]
    · rw [← hqEq]
      rw [strategyBI_def] at hI
      have hcq : c < q :=
        (mem_tailProfiles_iff c q).mp ((Finset.mem_powersetCard.mp hI).1 hqI)
      exact le_of_lt (strictMono_skipProfile r hcq)
  exact lt_of_lt_of_le hpos_u (antitone_delta etaHat hanti hle)

end StrategyBProfileSelection

section StrategyBSignalDecoding

/-- Active real users `ℰ_r^m ∪ ⋃_{p ∈ 𝒞(n)} 𝒱_p` served and zero-forced for sub-index
`n : Fin (nu2 Q t)`. -/
noncomputable def strategyBActiveUsers {P : ℕ} (Q t etaHat theta : ℕ) (eta : Fin P → ℕ)
    (r : Fin P) (m : Fin etaHat) (B : Finset (Fin P)) (n : Fin (nu2 Q t)) :
    Finset (User eta) :=
  strategyBERealUsers etaHat theta eta r m ∪
    (strategyBC Q t B n).biUnion (ccProfileUsers etaHat eta)

theorem strategyBActiveUsers_def {P : ℕ} (Q t etaHat theta : ℕ) (eta : Fin P → ℕ)
    (r : Fin P) (m : Fin etaHat) (B : Finset (Fin P)) (n : Fin (nu2 Q t)) :
    strategyBActiveUsers Q t etaHat theta eta r m B n =
      strategyBERealUsers etaHat theta eta r m ∪
        (strategyBC Q t B n).biUnion (ccProfileUsers etaHat eta) := by
  rfl

theorem card_strategyBActiveUsers_le_add {P : ℕ} (Q t etaHat theta : ℕ) (eta : Fin P → ℕ)
    (r : Fin P) (m : Fin etaHat) (B : Finset (Fin P)) (n : Fin (nu2 Q t)) :
    (strategyBActiveUsers Q t etaHat theta eta r m B n).card ≤
      theta + (Q - 1 - t) * etaHat := by
  rw [strategyBActiveUsers_def]
  have hCcard : (strategyBC Q t B n).card ≤ Q - 1 - t := by
    rw [strategyBC_def]
    split_ifs with hB
    · have hmem :=
        ((Finset.equivFin (B.powersetCard (Q - 1 - t))).symm (Fin.cast hB.symm n)).2
      exact (Finset.mem_powersetCard.mp hmem).2.le
    · simp
  calc
    (strategyBERealUsers etaHat theta eta r m ∪
        (strategyBC Q t B n).biUnion (ccProfileUsers etaHat eta)).card
      ≤ (strategyBERealUsers etaHat theta eta r m).card +
          ((strategyBC Q t B n).biUnion (ccProfileUsers etaHat eta)).card :=
        Finset.card_union_le _ _
    _ ≤ theta + ∑ p ∈ strategyBC Q t B n, (ccProfileUsers etaHat eta p).card :=
        Nat.add_le_add (card_strategyBERealUsers_le etaHat theta eta r m)
          Finset.card_biUnion_le
    _ ≤ theta + ∑ _p ∈ strategyBC Q t B n, etaHat := by
        refine Nat.add_le_add_left (Finset.sum_le_sum fun p _ ↦ ?_) theta
        rw [card_ccProfileUsers]
        exact delta_le_etaHat etaHat eta p
    _ = theta + (strategyBC Q t B n).card * etaHat := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ theta + (Q - 1 - t) * etaHat :=
        Nat.add_le_add_left (Nat.mul_le_mul_right etaHat hCcard) theta

/-- Active user count per sub-index `n` never exceeds the spatial multiplexing gain `alpha`. -/
theorem card_strategyBActiveUsers_le {P : ℕ} {Q t etaHat alpha : ℕ}
    (hQ : Q = t + alpha / etaHat + 1) (eta : Fin P → ℕ) (r : Fin P) (m : Fin etaHat)
    (B : Finset (Fin P)) (n : Fin (nu2 Q t)) :
    (strategyBActiveUsers Q t etaHat (theta alpha etaHat) eta r m B n).card ≤ alpha := by
  have h := card_strategyBActiveUsers_le_add Q t etaHat (theta alpha etaHat) eta r m B n
  have hsub : Q - 1 - t = alpha / etaHat := by
    rw [hQ, Nat.add_sub_cancel, Nat.add_sub_cancel_left]
  rw [hsub, mul_comm (alpha / etaHat) etaHat, add_comm] at h
  rwa [etaHat_mul_div_add_theta] at h

/-- Users whose subpackets `W_{Θ_n,q}^k` are actually transmitted in the `n`-th summand of
`strategyBSignal`, omitting phantom users `f*` from profile `r` whenever `strategyBKShift` is
`false`. -/
noncomputable def strategyBSentUsers {P : ℕ} (Q t etaHat theta nu1 : ℕ) (eta : Fin P → ℕ)
    (r : Fin P) (m : Fin etaHat) (s : Fin (nu2 Q t)) (B : Finset (Fin P))
    (n : Fin (nu2 Q t)) : Finset (User eta) :=
  (if strategyBKShift nu1 (nu2 Q t) s n then
      strategyBERealUsers etaHat theta eta r m else ∅) ∪
    (strategyBC Q t B n).biUnion (ccProfileUsers etaHat eta)

theorem strategyBSentUsers_def {P : ℕ} (Q t etaHat theta nu1 : ℕ) (eta : Fin P → ℕ)
    (r : Fin P) (m : Fin etaHat) (s : Fin (nu2 Q t)) (B : Finset (Fin P))
    (n : Fin (nu2 Q t)) :
    strategyBSentUsers Q t etaHat theta nu1 eta r m s B n =
      (if strategyBKShift nu1 (nu2 Q t) s n then
          strategyBERealUsers etaHat theta eta r m else ∅) ∪
        (strategyBC Q t B n).biUnion (ccProfileUsers etaHat eta) := by
  rfl

theorem strategyBSentUsers_subset_activeUsers {P : ℕ} (Q t etaHat theta nu1 : ℕ)
    (eta : Fin P → ℕ) (r : Fin P) (m : Fin etaHat) (s : Fin (nu2 Q t))
    (B : Finset (Fin P)) (n : Fin (nu2 Q t)) :
    strategyBSentUsers Q t etaHat theta nu1 eta r m s B n ⊆
      strategyBActiveUsers Q t etaHat theta eta r m B n := by
  rw [strategyBSentUsers_def, strategyBActiveUsers_def]
  apply Finset.union_subset_union_left
  split_ifs
  · exact Finset.Subset.rfl
  · exact Finset.empty_subset _

theorem mem_strategyBSentUsers_of_real {P : ℕ} {Q t etaHat theta nu1 : ℕ}
    {eta : Fin P → ℕ} {r : Fin P} {m : Fin etaHat} {s : Fin (nu2 Q t)}
    {B : Finset (Fin P)} (hrB : r ∉ B) (hB : B.card = Q - 1) {u : User eta}
    (hu : u ∈ strategyBERealUsers etaHat theta eta r m) (n : Fin (nu2 Q t)) :
    u ∈ strategyBSentUsers Q t etaHat theta nu1 eta r m s B n ↔
      strategyBKShift nu1 (nu2 Q t) s n = true := by
  rw [strategyBSentUsers_def, Finset.mem_union]
  have hur : u.1 = r := strategyBERealUsers_fst_eq hu
  have hnot : u ∉ (strategyBC Q t B n).biUnion (ccProfileUsers etaHat eta) := by
    rw [Finset.mem_biUnion]
    rintro ⟨p, hpC, hup⟩
    rw [mem_ccProfileUsers_iff] at hup
    have hp_mem : p ∈ B := strategyBC_subset hB n hpC
    rw [← hup.1, hur] at hp_mem
    exact hrB hp_mem
  simp only [hnot, or_false]
  split_ifs with hs
  · simp [hs, hu]
  · simp [hs]

theorem mem_strategyBSentUsers_of_cc {P : ℕ} {Q t etaHat theta nu1 : ℕ}
    {eta : Fin P → ℕ} {r : Fin P} {m : Fin etaHat} {s : Fin (nu2 Q t)}
    {B : Finset (Fin P)} (hrB : r ∉ B) {u : User eta}
    (hu_cc : u ∈ ccUserSet etaHat eta) (huB : u.1 ∈ B) (n : Fin (nu2 Q t)) :
    u ∈ strategyBSentUsers Q t etaHat theta nu1 eta r m s B n ↔
      u.1 ∈ strategyBC Q t B n := by
  rw [strategyBSentUsers_def, Finset.mem_union]
  have hnot_real : u ∉ strategyBERealUsers etaHat theta eta r m := by
    intro hu
    exact hrB (strategyBERealUsers_fst_eq hu ▸ huB)
  have hnot_ite :
      u ∉ (if strategyBKShift nu1 (nu2 Q t) s n then
          strategyBERealUsers etaHat theta eta r m else ∅) := by
    split_ifs <;> simp [hnot_real]
  simp only [hnot_ite, false_or, Finset.mem_biUnion]
  constructor
  · rintro ⟨p, hpC, hup⟩
    rw [mem_ccProfileUsers_iff] at hup
    exact hup.1 ▸ hpC
  · intro huC
    refine ⟨u.1, huC, ?_⟩
    rw [mem_ccProfileUsers_iff]
    exact ⟨rfl, (mem_ccUserSet_iff etaHat eta u).mp hu_cc⟩

/-- MISO zero-forcing transmission vector `x_{r,c,l}^{m,s} ∈ ℂ^L` for Strategy B. -/
noncomputable def strategyBSignal {L P : ℕ} (Q t etaHat theta : ℕ) (eta : Fin P → ℕ)
    (r : Fin P) (m : Fin etaHat) (s : Fin (nu2 Q t)) (B : Finset (Fin P))
    (h : User eta → EuclideanSpace ℂ (Fin L)) (W : Finset (Fin P) → User eta → ℂ) :
    EuclideanSpace ℂ (Fin L) :=
  ∑ n : Fin (nu2 Q t),
    ∑ k ∈ strategyBSentUsers Q t etaHat theta (nu1 Q t) eta r m s B n,
      W (strategyBTheta Q t B n) k •
        zfPrecoder h (strategyBActiveUsers Q t etaHat theta eta r m B n) k

theorem strategyBSignal_def {L P : ℕ} (Q t etaHat theta : ℕ) (eta : Fin P → ℕ)
    (r : Fin P) (m : Fin etaHat) (s : Fin (nu2 Q t)) (B : Finset (Fin P))
    (h : User eta → EuclideanSpace ℂ (Fin L)) (W : Finset (Fin P) → User eta → ℂ) :
    strategyBSignal Q t etaHat theta eta r m s B h W =
      ∑ n : Fin (nu2 Q t),
        ∑ k ∈ strategyBSentUsers Q t etaHat theta (nu1 Q t) eta r m s B n,
          W (strategyBTheta Q t B n) k •
            zfPrecoder h (strategyBActiveUsers Q t etaHat theta eta r m B n) k := by
  rfl

/-- Zero-forcing decoding for Strategy B: under channel linear independence on each
`strategyBActiveUsers ... n`, after subtracting cache-known terms
(`strategyBTheta ... n ∈ cacheSet t u.1`), every active real user `u` recovers exactly `nu1 Q t`
distinct uncached desired subpackets with zero residual interference. -/
theorem strategyB_received_signal_eq {L P : ℕ} {Q t etaHat theta : ℕ}
    (htQ : t + 2 ≤ Q) (eta : Fin P → ℕ) (r : Fin P) (m : Fin etaHat) (s : Fin (nu2 Q t))
    {B : Finset (Fin P)} (hB : B.card = Q - 1) (hrB : r ∉ B)
    (h : User eta → EuclideanSpace ℂ (Fin L))
    (W : Finset (Fin P) → User eta → ℂ)
    (hlin : ∀ n : Fin (nu2 Q t),
      LinearIndepOn ℂ h (strategyBActiveUsers Q t etaHat theta eta r m B n : Set (User eta)))
    {u : User eta}
    (hu : u ∈ strategyBERealUsers etaHat theta eta r m ∨
      (u ∈ ccUserSet etaHat eta ∧ u.1 ∈ B)) :
    inner ℂ (h u) (strategyBSignal Q t etaHat theta eta r m s B h W) -
        ∑ n ∈ Finset.univ.filter (fun n ↦ strategyBTheta Q t B n ∈ cacheSet t u.1),
          ∑ k ∈ strategyBSentUsers Q t etaHat theta (nu1 Q t) eta r m s B n,
            W (strategyBTheta Q t B n) k *
              inner ℂ (h u)
                (zfPrecoder h (strategyBActiveUsers Q t etaHat theta eta r m B n) k) =
      ∑ n ∈ Finset.univ.filter
          (fun n ↦ u ∈ strategyBSentUsers Q t etaHat theta (nu1 Q t) eta r m s B n),
        W (strategyBTheta Q t B n) u ∧
    (Finset.univ.filter
      (fun n ↦ u ∈ strategyBSentUsers Q t etaHat theta (nu1 Q t) eta r m s B n)).card =
      nu1 Q t ∧
    ∀ n ∈ Finset.univ.filter
      (fun n ↦ u ∈ strategyBSentUsers Q t etaHat theta (nu1 Q t) eta r m s B n),
      strategyBTheta Q t B n ∈ miniFiles P t \ cacheSet t u.1 := by
  have hQ1 : t + 1 ≤ Q := by omega
  have hsig :
      inner ℂ (h u) (strategyBSignal Q t etaHat theta eta r m s B h W) =
        ∑ n : Fin (nu2 Q t),
          ∑ k ∈ strategyBSentUsers Q t etaHat theta (nu1 Q t) eta r m s B n,
            W (strategyBTheta Q t B n) k *
              inner ℂ (h u)
                (zfPrecoder h (strategyBActiveUsers Q t etaHat theta eta r m B n) k) := by
    rw [strategyBSignal_def, inner_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_right]
  let f : Fin (nu2 Q t) → ℂ := fun n ↦
    ∑ k ∈ strategyBSentUsers Q t etaHat theta (nu1 Q t) eta r m s B n,
      W (strategyBTheta Q t B n) k *
        inner ℂ (h u)
          (zfPrecoder h (strategyBActiveUsers Q t etaHat theta eta r m B n) k)
  let pCache : Fin (nu2 Q t) → Prop := fun n ↦ strategyBTheta Q t B n ∈ cacheSet t u.1
  have hsplit :
      (∑ n : Fin (nu2 Q t), f n) - ∑ n ∈ Finset.univ.filter pCache, f n =
        ∑ n ∈ Finset.univ.filter (fun n ↦ ¬ pCache n), f n := by
    have hadd := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (nu2 Q t)))
      pCache f
    exact (eq_sub_of_add_eq' hadd).symm
  have hterm :
      ∀ n : Fin (nu2 Q t), ¬ pCache n →
        u ∈ strategyBActiveUsers Q t etaHat theta eta r m B n := by
    intro n hn
    rcases hu with hu_real | ⟨hu_cc, huB⟩
    · rw [strategyBActiveUsers_def, Finset.mem_union]
      exact Or.inl hu_real
    · have huC : u.1 ∈ strategyBC Q t B n := by
        by_contra hnot
        exact hn ((strategyBTheta_mem_cacheSet_iff hQ1 hB n u.1).mpr ⟨huB, hnot⟩)
      rw [strategyBActiveUsers_def, Finset.mem_union, Finset.mem_biUnion]
      right
      refine ⟨u.1, huC, ?_⟩
      rw [mem_ccProfileUsers_iff]
      exact ⟨rfl, (mem_ccUserSet_iff etaHat eta u).mp hu_cc⟩
  have hf_eq :
      ∀ n : Fin (nu2 Q t), ¬ pCache n →
        f n = if u ∈ strategyBSentUsers Q t etaHat theta (nu1 Q t) eta r m s B n
          then W (strategyBTheta Q t B n) u else 0 := by
    classical
    intro n hn
    have hu_act : u ∈ strategyBActiveUsers Q t etaHat theta eta r m B n := hterm n hn
    have hsub := strategyBSentUsers_subset_activeUsers Q t etaHat theta (nu1 Q t) eta r m s B n
    dsimp only [f]
    have hcollapse :
        ∀ k ∈ strategyBSentUsers Q t etaHat theta (nu1 Q t) eta r m s B n,
          W (strategyBTheta Q t B n) k *
            inner ℂ (h u)
              (zfPrecoder h (strategyBActiveUsers Q t etaHat theta eta r m B n) k) =
            if k = u then W (strategyBTheta Q t B n) u else 0 := by
      intro k hk
      split_ifs with hku
      · subst hku
        rw [inner_zfPrecoder_self (hlin n) hu_act, mul_one]
      · rw [inner_zfPrecoder_ne (hlin n) (hsub hk) hu_act (Ne.symm hku), mul_zero]
    rw [Finset.sum_congr rfl hcollapse, Finset.sum_ite_eq']
  have hsent_not_cache :
      ∀ n : Fin (nu2 Q t),
        u ∈ strategyBSentUsers Q t etaHat theta (nu1 Q t) eta r m s B n → ¬ pCache n := by
    intro n hsent hpc
    have hbc := (strategyBTheta_mem_cacheSet_iff hQ1 hB n u.1).mp hpc
    rcases hu with hu_real | ⟨hu_cc, huB⟩
    · exact hrB (strategyBERealUsers_fst_eq hu_real ▸ hbc.1)
    · have := (mem_strategyBSentUsers_of_cc hrB hu_cc huB n).mp hsent
      exact hbc.2 this
  have hsum_main :
      inner ℂ (h u) (strategyBSignal Q t etaHat theta eta r m s B h W) -
          ∑ n ∈ Finset.univ.filter pCache, f n =
        ∑ n ∈ Finset.univ.filter
            (fun n ↦ u ∈ strategyBSentUsers Q t etaHat theta (nu1 Q t) eta r m s B n),
          W (strategyBTheta Q t B n) u := by
    rw [hsig, hsplit]
    have hcongr :
        ∑ n ∈ Finset.univ.filter (fun n ↦ ¬ pCache n), f n =
          ∑ n ∈ Finset.univ.filter (fun n ↦ ¬ pCache n),
            if u ∈ strategyBSentUsers Q t etaHat theta (nu1 Q t) eta r m s B n
              then W (strategyBTheta Q t B n) u else 0 :=
      Finset.sum_congr rfl fun n hn ↦ hf_eq n (Finset.mem_filter.mp hn).2
    rw [hcongr]
    classical
    rw [← Finset.sum_filter]
    congr 1
    ext n
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsent_not_cache n h, h⟩⟩
  refine ⟨hsum_main, ?_, ?_⟩
  · rcases hu with hu_real | ⟨hu_cc, huB⟩
    · have heq :
          (Finset.univ.filter
            (fun n ↦ u ∈ strategyBSentUsers Q t etaHat theta (nu1 Q t) eta r m s B n)) =
          Finset.univ.filter (fun n ↦ strategyBKShift (nu1 Q t) (nu2 Q t) s n = true) := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact mem_strategyBSentUsers_of_real hrB hB hu_real n
      rw [heq]
      exact card_filter_strategyBKShift_n (nu1_le_nu2 htQ) s
    · have heq :
          (Finset.univ.filter
            (fun n ↦ u ∈ strategyBSentUsers Q t etaHat theta (nu1 Q t) eta r m s B n)) =
          Finset.univ.filter (fun n ↦ u.1 ∈ strategyBC Q t B n) := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact mem_strategyBSentUsers_of_cc hrB hu_cc huB n
      rw [heq]
      exact card_filter_mem_strategyBC htQ hB huB
  · intro n hn
    rw [Finset.mem_filter] at hn
    rw [Finset.mem_sdiff]
    exact ⟨strategyBTheta_mem_miniFiles hQ1 hB n, hsent_not_cache n hn.2⟩

end StrategyBSignalDecoding

end

end Papers.arxiv_2304_11623
