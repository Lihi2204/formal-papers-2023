module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Abolpour, MohammadJavad Salehi, Antti
   Tölli, "Cache-Aided Communications in MISO Networks with Dynamic User Behavior",
   arXiv:2310.13298 (v1), https://arxiv.org/abs/2310.13298. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13298.DoFAnalysis

/-!
# Decoding Completeness, SIC-Free Splitting, Unicast Scheduling, and Strategy Comparison

Formalizes Strategy B window counts, physical-layer decoding, SIC-free splitting and canonical
bijections, greedy unicast round counts, and Remark 4 $\mathrm{DoF}$ comparison under standard
Lean axioms.

## Main declarations (`Papers.«arxiv-2310.13298»`)

* `card_realUsersE`, `card_shifts_containing_realUserE`, `indicatorIPlus_eq_zero_iff`,
  `indicatorIPlus_eq_one_iff`, `remainingProfilesSorted_bijOn`, `card_profileSubsetsI_containing`,
  `strategyB_secondary_profiles_count`, `servedUsersB`, `strategyB_secondary_cache_and_zf_decoding`,
  `strategyB_primary_zf_decoding`, `desiredSubpacketProfilesBPrimary`, `strategyBDesiredProfiles`,
  `card_desiredSubpacketProfilesBPrimary`, `sum_transmissionVectorBSicFree_eq_transmissionVectorB`,
  `strategyB_sicFree_secondary_decoding`, `strategyB_sicFree_primary_decoding`,
  `exists_bijOn_Icc_of_card_eq`, `exists_strategyA_sicFree_Λchoice`,
  `exists_strategyB_sicFree_Λchoice`, `ucGreedyStep`, `ucGreedyRounds`,
  `uc_greedy_rounds_eq_ceilDiv`, `cor_dof_strategyA_lt_strategyB_all_cc`.

## Source correspondence

* Section III-B (`\label{subsection: strategy B}`), equations (7)–(11), and Appendix B-B
  (`\label{subsection: proof B}`): `card_realUsersE`, `card_shifts_containing_realUserE`,
  `indicatorIPlus_eq_zero_iff`, `indicatorIPlus_eq_one_iff`, `remainingProfilesSorted_bijOn`,
  `card_profileSubsetsI_containing`, `strategyB_secondary_profiles_count`, `servedUsersB`,
  `strategyB_secondary_cache_and_zf_decoding`, `strategyB_primary_zf_decoding`.
* Section III-C (`\label{section: UC}`): `ucGreedyStep`, `ucGreedyRounds`,
  `uc_greedy_rounds_eq_ceilDiv`.
* Section IV (`\label{sec: sic-free}`), equations (12)–(13) (`\label{eq: x B sic-free}`):
  `desiredSubpacketProfilesBPrimary`, `card_desiredSubpacketProfilesBPrimary`,
  `strategyBDesiredProfiles`, `sum_transmissionVectorBSicFree_eq_transmissionVectorB`,
  `strategyB_sicFree_secondary_decoding`, `strategyB_sicFree_primary_decoding`,
  `exists_bijOn_Icc_of_card_eq`, `exists_strategyA_sicFree_Λchoice`,
  `exists_strategyB_sicFree_Λchoice`.
* Section V, Remark 4: `cor_dof_strategyA_lt_strategyB_all_cc`.
-/

@[expose] public section

namespace Papers.arxiv_2310_13298

/-! ### Strategy B Window Counts and Remaining-Profile Enumeration -/

/-- Exact cardinality $\theta$ of `realUsersE v δ ηHat θ m` when `v` is injective on `[1, δ]`
and $\hat{\eta} \le \delta$ (`hη : ηHat ≤ δ`). -/
theorem card_realUsersE {User : Type*} [DecidableEq User] {v : ℕ → User} {δ ηHat θ : ℕ}
    (hinj : Set.InjOn v (Finset.Icc 1 δ : Set ℕ)) (hη : ηHat ≤ δ) (hθ : θ ≤ ηHat) (m : ℕ) :
    (realUsersE v δ ηHat θ m).card = θ := by
  rcases Nat.eq_zero_or_pos ηHat with rfl | hη_pos
  · rw [show θ = 0 by omega]; simp [realUsersE_def, windowIndicesE_def]
  · have hsub : windowIndicesE ηHat θ m ⊆ Finset.Icc 1 δ := fun _ hi ↦
      have hw := Finset.mem_Icc.mp (windowIndicesE_subset_Icc hη_pos hi)
      Finset.mem_Icc.mpr ⟨hw.1, hw.2.trans hη⟩
    rw [realUsersE_def, Finset.filter_eq_self.mpr fun _ hi ↦ (Finset.mem_Icc.mp (hsub hi)).2,
      Finset.card_image_of_injOn (hinj.mono hsub), card_windowIndicesE hθ m]

/-- Number of shifts $m \in \{1, \dots, \hat{\eta}\}$ with $v(l) \in \mathcal{E}_r^m$. -/
theorem card_shifts_containing_realUserE {User : Type*} [DecidableEq User]
    {v : ℕ → User} {δ ηHat θ l : ℕ} (hinj : Set.InjOn v (Finset.Icc 1 δ : Set ℕ))
    (hl : l ∈ Finset.Icc 1 δ) (hδ : δ ≤ ηHat) (hθ : θ ≤ ηHat) :
    ((Finset.Icc 1 ηHat).filter (fun m ↦ v l ∈ realUsersE v δ ηHat θ m)).card = θ := by
  have hlb := Finset.mem_Icc.mp hl; have hη_pos : 0 < ηHat := lt_of_lt_of_le (by omega) hδ
  rw [Finset.filter_congr (q := fun m ↦ l ∈ windowIndicesE ηHat θ m) fun m _ ↦ by
      rw [realUsersE_def, Finset.mem_image]
      exact ⟨fun ⟨i, hi, hvi⟩ ↦ by rw [Finset.mem_filter] at hi; exact (hinj (Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp (windowIndicesE_subset_Icc hη_pos hi.1)).1, hi.2⟩) hl hvi) ▸ hi.1,
        fun hlW ↦ ⟨l, Finset.mem_filter.mpr ⟨hlW, hlb.2⟩, rfl⟩⟩,
    card_shifts_containing_indexE hθ (Finset.mem_Icc.mpr ⟨hlb.1, hlb.2.trans hδ⟩)]

/-- `indicatorIPlus barDeltaLen realE` equals $0$ iff `realE = ∅` and `barDeltaLen = 0`. -/
lemma indicatorIPlus_eq_zero_iff {User : Type*} (barDeltaLen : ℕ) (realE : Finset User) :
    indicatorIPlus barDeltaLen realE = 0 ↔ realE = ∅ ∧ barDeltaLen = 0 := by
  rw [indicatorIPlus_def]; split_ifs <;> simp_all [Finset.card_eq_zero]

/-- `indicatorIPlus barDeltaLen realE` equals $1$ iff `realE.Nonempty` or `0 < barDeltaLen`. -/
lemma indicatorIPlus_eq_one_iff {User : Type*} (barDeltaLen : ℕ) (realE : Finset User) :
    indicatorIPlus barDeltaLen realE = 1 ↔ realE.Nonempty ∨ 0 < barDeltaLen := by
  rw [indicatorIPlus_def]; split_ifs with h
  · simp [Finset.card_eq_zero.mp h.1, h.2]
  · simp only [true_iff, Finset.nonempty_iff_ne_empty]; contrapose! h
    exact ⟨Finset.card_eq_zero.mpr h.1, Nat.eq_zero_of_le_zero h.2⟩

/-- Bijection of `remainingProfilesSorted` from $\{1, \dots, P - 1\}$ onto $[P] \setminus \{r\}$. -/
theorem remainingProfilesSorted_bijOn {P ηHat : ℕ} {η : ℕ → ℕ} {r : ℕ}
    (hr : r ∈ Finset.Icc 1 P) : Set.BijOn (remainingProfilesSorted P ηHat η r)
      (Finset.Icc 1 (P - 1) : Set ℕ) (((Finset.Icc 1 P).erase r) : Set ℕ) := by
  have hinj := remainingProfilesSorted_injOn (P := P) (ηHat := ηHat) (η := η) hr
  have himg := Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun _ hc ↦
    remainingProfilesSorted_mem hr hc) (by rw [Finset.card_image_of_injOn hinj,
    Finset.card_erase_of_mem hr, Nat.card_Icc, Nat.card_Icc]; omega)
  exact ⟨fun _ hc ↦ remainingProfilesSorted_mem hr hc, hinj,
    fun _ hx ↦ by rwa [Finset.mem_coe, ← himg, Finset.mem_image] at hx⟩

/-- Count of subsets in `profileSubsetsI P Q c Pbar` containing `Pbar j`. -/
theorem card_profileSubsetsI_containing {P Q c j : ℕ} {Pbar : ℕ → ℕ} (hQ : 3 ≤ Q) (hc : 1 ≤ c)
    (hinj : Set.InjOn Pbar (Finset.Icc (c + 1) (P - 1) : Set ℕ))
    (hj : j ∈ Finset.Icc (c + 1) (P - 1)) :
    ((profileSubsetsI P Q c Pbar).filter (fun D ↦ Pbar j ∈ D)).card =
      (P - c - 2).choose (Q - 3) := by
  let S := (Finset.Icc (c + 1) (P - 1)).image Pbar
  have hjS : Pbar j ∈ S := Finset.mem_image_of_mem Pbar hj
  trans (Finset.powersetCard (Q - 3) (S.erase (Pbar j))).card
  · refine Finset.card_bij (fun D _ ↦ D.erase (Pbar j)) (fun D hD ↦ by
      rw [Finset.mem_filter, profileSubsetsI_def, Finset.mem_powersetCard] at hD
      exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase _ hD.1.1,
        by rw [Finset.card_erase_of_mem hD.2, hD.1.2]; omega⟩) (fun _ h₁ _ h₂ hEq ↦ by
      rw [Finset.mem_filter] at h₁ h₂
      rw [← Finset.insert_erase h₁.2, ← Finset.insert_erase h₂.2, hEq]) fun T hT ↦ by
      rw [Finset.mem_powersetCard, Finset.subset_erase] at hT
      refine ⟨insert (Pbar j) T, Finset.mem_filter.mpr ⟨?_, Finset.mem_insert_self _ T⟩,
        Finset.erase_insert hT.1.2⟩
      rw [profileSubsetsI_def, Finset.mem_powersetCard, Finset.insert_subset_iff,
        Finset.card_insert_of_notMem hT.1.2]; exact ⟨⟨hjS, hT.1.1⟩, by omega⟩
  · rw [Finset.card_powersetCard, Finset.card_erase_of_mem hjS, Finset.card_image_of_injOn hinj,
      Nat.card_Icc, show P - 1 + 1 - (c + 1) - 1 = P - c - 2 by omega]

/-- Secondary profile multiplicity $\binom{P - 2}{Q - 2}$ across $(c, \mathcal{D})$. -/
theorem strategyB_secondary_profiles_count {P Q r p₀ : ℕ} {Pbar : ℕ → ℕ} (hQ : 3 ≤ Q) (hQP : Q ≤ P)
    (hp₀ : p₀ ∈ (Finset.Icc 1 P).erase r) (hbij : Set.BijOn Pbar (Finset.Icc 1 (P - 1) : Set ℕ)
      (((Finset.Icc 1 P).erase r) : Set ℕ)) :
    (∑ c ∈ Finset.Icc 1 (P - Q + 1),
      ((profileSubsetsI P Q c Pbar).filter (fun D ↦ p₀ ∈ insert (Pbar c) D)).card) =
      (P - 2).choose (Q - 2) := by
  rcases hbij.surjOn hp₀ with ⟨j₀, hj₀, rfl⟩; have hj₀_b := Finset.mem_Icc.mp hj₀
  have hne : ∀ c ∈ Finset.Icc 1 (P - 1), c ≠ j₀ → Pbar c ≠ Pbar j₀ :=
    fun c hc h1 h2 ↦ h1 (hbij.injOn hc hj₀ h2)
  have hinj : ∀ c, Set.InjOn Pbar (Finset.Icc (c + 1) (P - 1) : Set ℕ) := fun c ↦
    hbij.injOn.mono (Finset.coe_subset.mpr (Finset.Icc_subset_Icc_left (by omega)))
  have hlt : ∀ c ∈ Finset.Icc 1 (P - Q + 1), c < j₀ → ((profileSubsetsI P Q c Pbar).filter
      (fun D ↦ Pbar j₀ ∈ insert (Pbar c) D)).card = (P - c - 2).choose (Q - 3) := fun c hc hcj ↦ by
    have hcb := Finset.mem_Icc.mp hc
    rw [Finset.filter_congr (q := fun D ↦ Pbar j₀ ∈ D) fun _ _ ↦ by simp [Finset.mem_insert,
      (hne c (Finset.mem_Icc.mpr ⟨hcb.1, by omega⟩) (by omega)).symm]]
    exact card_profileSubsetsI_containing hQ hcb.1 (hinj c) (Finset.mem_Icc.mpr ⟨hcj, hj₀_b.2⟩)
  by_cases hlim : P - Q + 1 < j₀
  · rw [Finset.sum_congr rfl fun c hc ↦ by rw [hlt c hc (lt_of_le_of_lt
          (Finset.mem_Icc.mp hc).2 hlim), show P - c - 2 = (P - 2) - c by omega,
          show Q - 3 = (Q - 2) - 1 by omega], show P - Q + 1 = (P - 2) - (Q - 2) + 1 by omega]
    exact sum_choose_sub_eq_choose (P - 2) (Q - 2) (by omega) (by omega)
  · rw [← Finset.sum_subset (show insert j₀ (Finset.Icc 1 (j₀ - 1)) ⊆ Finset.Icc 1 (P - Q + 1)
        from fun c hc ↦ by simp only [Finset.mem_insert, Finset.mem_Icc] at hc ⊢; omega)
        fun c hc hnot ↦ Finset.card_eq_zero.mpr <| Finset.filter_eq_empty_iff.mpr fun D hD hm ↦ by
        have hcb := Finset.mem_Icc.mp hc; simp only [Finset.mem_insert, Finset.mem_Icc] at hnot
        rw [profileSubsetsI_def, Finset.mem_powersetCard] at hD
        rcases Finset.mem_insert.mp hm with heq | hmem
        · exact hne c (Finset.mem_Icc.mpr ⟨hcb.1, by omega⟩) (by omega) heq.symm
        · rcases Finset.mem_image.mp (hD.1 hmem) with ⟨i, hi, heq⟩; have := Finset.mem_Icc.mp hi
          exact hne i (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega) heq,
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
      Finset.filter_eq_self.mpr fun _ _ ↦ Finset.mem_insert_self _ _,
      card_profileSubsetsI hj₀_b.1 (hinj j₀), Finset.sum_congr rfl fun c hc ↦ by
        have hcb := Finset.mem_Icc.mp hc; rw [hlt c (Finset.mem_Icc.mpr ⟨hcb.1, by omega⟩)
          (by omega), show P - c - 2 = (P - 1) - c - 1 by omega, show Q - 3 = (Q - 1) - 2 by omega]]
    simpa [show (P - 1) - j₀ = P - j₀ - 1 by omega, show (Q - 1) - 1 = Q - 2 by omega,
      show (P - 1) - 1 = P - 2 by omega] using
      strategyA_triples_per_user_eq (P - 1) (Q - 1) j₀ 1 (by omega) hj₀_b.1 hj₀_b.2

/-! ### Strategy B Physical-Layer Decoding and SIC-Free Splitting -/

/-- Set of real users $\tilde{\mathcal{T}}_{\mathsf{B}}$ served in Strategy B. -/
def servedUsersB {User : Type*} [DecidableEq User]
    (realE : Finset User) (V : ℕ → Finset User) (Ssec : Finset ℕ) : Finset User :=
  realE ∪ Ssec.biUnion V

/-- Definitional unfolding of `servedUsersB`. -/
lemma servedUsersB_def {User : Type*} [DecidableEq User] (realE : Finset User)
    (V : ℕ → Finset User) (Ssec : Finset ℕ) :
    servedUsersB realE V Ssec = realE ∪ Ssec.biUnion V := rfl

private lemma misoReceivedSignal_transmissionVectorB {L : ℕ} {User : Type*} (Ssec : Finset ℕ)
    (B : ℕ → Finset ℕ) (C : ℕ → Finset User) (ν2 : ℕ)
    (w : Finset ℕ → User → EuclideanSpace ℂ (Fin L)) (W : Finset ℕ → User → ℂ)
    (h : EuclideanSpace ℂ (Fin L)) (noise : ℂ) :
    misoReceivedSignal h (transmissionVectorB Ssec B C ν2 w W) noise = (∑ n ∈ Finset.Icc 1 ν2,
      ∑ k ∈ C n, W (Ssec \ B n) k * inner ℂ h (w (Ssec \ B n) k)) + noise := by
  rw [misoReceivedSignal_def, transmissionVectorB_def, inner_sum]
  exact congrArg (· + noise) (Finset.sum_congr rfl fun _ _ ↦ by simp [inner_sum, inner_smul_right])

private lemma activeSlotIndicesK_subset_Icc {ν1 ν2 s : ℕ} (hν2 : 0 < ν2) :
    activeSlotIndicesK ν1 ν2 s ⊆ Finset.Icc 1 ν2 := fun _ hn ↦ by
  rw [activeSlotIndicesK_def] at hn; rcases Finset.mem_image.mp hn with ⟨_, _, rfl⟩
  exact oneMod_mem_Icc hν2

private lemma mem_interferingUsersB_left {User : Type*} [DecidableEq User] {realE : Finset User}
    {V : ℕ → Finset User} {Bn : Finset ℕ} {k k₀ : User} (hk₀ : k₀ ∈ realE) (hne : k ≠ k₀) :
    k₀ ∈ interferingUsersB realE V Bn k := by
  rw [interferingUsersB_def]; exact Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_union_left _ hk₀⟩

private lemma mem_interferingUsersB_right {User : Type*} [DecidableEq User] {realE : Finset User}
    {V : ℕ → Finset User} {Bn : Finset ℕ} {p₀ : ℕ} {k k₀ : User} (hp₀ : p₀ ∈ Bn)
    (hk₀ : k₀ ∈ V p₀) (hne : k ≠ k₀) : k₀ ∈ interferingUsersB realE V Bn k := by
  rw [interferingUsersB_def]; exact Finset.mem_erase.mpr
    ⟨hne.symm, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p₀, hp₀, hk₀⟩)⟩

/-- Cache cancellation and zero-forcing decoding for a secondary-profile user in Strategy B. -/
theorem strategyB_secondary_cache_and_zf_decoding {L : ℕ} {User : Type*} [DecidableEq User]
    (realE : Finset User) (V : ℕ → Finset User) (Ssec : Finset ℕ) (B : ℕ → Finset ℕ) (ν1 ν2 s : ℕ)
    (w : Finset ℕ → User → EuclideanSpace ℂ (Fin L)) (W : Finset ℕ → User → ℂ)
    (h : EuclideanSpace ℂ (Fin L)) (noise : ℂ) {p₀ : ℕ} {k₀ : User} (hp₀ : p₀ ∈ Ssec)
    (hk₀ : k₀ ∈ V p₀) (hzf : ∀ n ∈ Finset.Icc 1 ν2, ∀ k ∈ activeUsersC realE V ν1 ν2 s n (B n),
      k₀ ∈ interferingUsersB realE V (B n) k → inner ℂ h (w (Ssec \ B n) k) = 0) :
    misoReceivedSignal h (transmissionVectorB Ssec B
        (fun n ↦ activeUsersC realE V ν1 ν2 s n (B n)) ν2 w W) noise -
        (∑ n ∈ (Finset.Icc 1 ν2).filter (fun n ↦ p₀ ∈ Ssec \ B n), ∑ k ∈ activeUsersC realE V ν1
          ν2 s n (B n), W (Ssec \ B n) k * inner ℂ h (w (Ssec \ B n) k)) =
      (∑ n ∈ (Finset.Icc 1 ν2).filter (fun n ↦ p₀ ∈ B n),
        W (Ssec \ B n) k₀ * inner ℂ h (w (Ssec \ B n) k₀)) + noise := by
  rw [misoReceivedSignal_transmissionVectorB, ← Finset.sum_filter_add_sum_filter_not
      (Finset.Icc 1 ν2) (fun n ↦ p₀ ∈ Ssec \ B n), Finset.filter_congr (p := fun n ↦
      p₀ ∉ Ssec \ B n) (q := fun n ↦ p₀ ∈ B n) (fun _ _ ↦ by simp [Finset.mem_sdiff, hp₀]),
    add_assoc, add_sub_cancel_left]
  refine congrArg (· + noise) (Finset.sum_congr rfl fun n hn ↦ ?_); rw [Finset.mem_filter] at hn
  refine Finset.sum_eq_single k₀ (fun k hk hne ↦ ?_) fun hnot ↦ (hnot ?_).elim
  · rw [hzf n hn.1 k hk (mem_interferingUsersB_right hn.2 hk₀ hne), mul_zero]
  · rw [activeUsersC_def]; exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p₀, hn.2, hk₀⟩)

/-- Zero-forcing decoding for a primary-profile user in Strategy B. -/
theorem strategyB_primary_zf_decoding {L : ℕ} {User : Type*} [DecidableEq User]
    (realE : Finset User) (V : ℕ → Finset User) (Ssec : Finset ℕ) (B : ℕ → Finset ℕ) (ν1 ν2 s : ℕ)
    (w : Finset ℕ → User → EuclideanSpace ℂ (Fin L)) (W : Finset ℕ → User → ℂ)
    (h : EuclideanSpace ℂ (Fin L)) (noise : ℂ) {k₀ : User} (hν2 : 0 < ν2)
    (hBsub : ∀ n ∈ Finset.Icc 1 ν2, B n ⊆ Ssec) (hk₀ : k₀ ∈ realE) (hk₀_not : k₀ ∉ Ssec.biUnion V)
    (hzf : ∀ n ∈ Finset.Icc 1 ν2, ∀ k ∈ activeUsersC realE V ν1 ν2 s n (B n),
      k₀ ∈ interferingUsersB realE V (B n) k → inner ℂ h (w (Ssec \ B n) k) = 0) :
    misoReceivedSignal h (transmissionVectorB Ssec B
        (fun n ↦ activeUsersC realE V ν1 ν2 s n (B n)) ν2 w W) noise =
      (∑ n ∈ activeSlotIndicesK ν1 ν2 s,
        W (Ssec \ B n) k₀ * inner ℂ h (w (Ssec \ B n) k₀)) + noise := by
  have hK_sub := activeSlotIndicesK_subset_Icc (ν1 := ν1) (s := s) hν2
  have hz : ∀ n ∈ Finset.Icc 1 ν2, ∀ k ∈ activeUsersC realE V ν1 ν2 s n (B n), k ≠ k₀ →
      W (Ssec \ B n) k * inner ℂ h (w (Ssec \ B n) k) = 0 := fun n hn k hk hne ↦ by
    rw [hzf n hn k hk (mem_interferingUsersB_left hk₀ hne), mul_zero]
  rw [misoReceivedSignal_transmissionVectorB, ← Finset.sum_sdiff hK_sub, Finset.sum_eq_zero
      fun n hn ↦ Finset.sum_eq_zero fun k hk ↦ hz n (Finset.mem_sdiff.mp hn).1 k hk fun heq ↦
        hk₀_not (heq ▸ by
          rw [Finset.mem_sdiff] at hn
          rw [activeUsersC_def, ite_eq_right hn.2, Finset.empty_union, Finset.mem_biUnion] at hk
          exact let ⟨p, hpB, hkp⟩ := hk; Finset.mem_biUnion.mpr ⟨p, hBsub n hn.1 hpB, hkp⟩),
    zero_add]
  exact congrArg (· + noise) (Finset.sum_congr rfl fun n hn ↦ Finset.sum_eq_single k₀
    (hz n (hK_sub hn)) fun hnot ↦ (hnot <| by
      rw [activeUsersC_def, ite_eq_left hn]; exact Finset.mem_union_left _ hk₀).elim)

/-- Desired subpacket profile family for a primary-profile user in Strategy B. -/
def desiredSubpacketProfilesBPrimary (Ssec : Finset ℕ) (B : ℕ → Finset ℕ) (ν1 ν2 s : ℕ) :
    Finset (Finset ℕ) := (activeSlotIndicesK ν1 ν2 s).image (fun n ↦ Ssec \ B n)

/-- Definitional unfolding of `desiredSubpacketProfilesBPrimary`. -/
lemma desiredSubpacketProfilesBPrimary_def (Ssec : Finset ℕ) (B : ℕ → Finset ℕ) (ν1 ν2 s : ℕ) :
    desiredSubpacketProfilesBPrimary Ssec B ν1 ν2 s =
      (activeSlotIndicesK ν1 ν2 s).image (fun n ↦ Ssec \ B n) := rfl

private lemma nu2_pos {Q tBar : ℕ} (htQ : tBar + 1 ≤ Q) : 0 < nu2 Q tBar :=
  nu2_def Q tBar ▸ Nat.choose_pos (by omega)

/-- Each primary-profile user in Strategy B receives $\nu_1$ desired subpackets. -/
theorem card_desiredSubpacketProfilesBPrimary {Ssec : Finset ℕ} {B : ℕ → Finset ℕ} {ν1 ν2 s : ℕ}
    (hν : ν1 ≤ ν2) (hν2 : 0 < ν2) (hinj : Set.InjOn B (Finset.Icc 1 ν2 : Set ℕ))
    (hsub : ∀ n ∈ Finset.Icc 1 ν2, B n ⊆ Ssec) :
    (desiredSubpacketProfilesBPrimary Ssec B ν1 ν2 s).card = ν1 := by
  have hK := activeSlotIndicesK_subset_Icc (ν1 := ν1) (s := s) hν2
  rw [desiredSubpacketProfilesBPrimary_def, Finset.card_image_of_injOn fun _ h₁ _ h₂ hEq ↦
    hinj (hK h₁) (hK h₂) (by rw [← Finset.sdiff_sdiff_eq_self (hsub _ (hK h₁)),
      ← Finset.sdiff_sdiff_eq_self (hsub _ (hK h₂)), hEq]), card_activeSlotIndicesK hν s]

/-- Unified desired subpacket profile family for primary vs secondary users in `servedUsersB`. -/
def strategyBDesiredProfiles {User : Type*} (tBar Q r s : ℕ) (Ssec : Finset ℕ)
    (B : ℕ → Finset ℕ) (pOf : User → ℕ) (k : User) : Finset (Finset ℕ) :=
  if pOf k = r then desiredSubpacketProfilesBPrimary Ssec B (nu1 Q tBar) (nu2 Q tBar) s
  else desiredSubpacketProfilesB tBar Q Ssec (pOf k)

/-- Definitional unfolding of `strategyBDesiredProfiles`. -/
lemma strategyBDesiredProfiles_def {User : Type*} (tBar Q r s : ℕ) (Ssec : Finset ℕ)
    (B : ℕ → Finset ℕ) (pOf : User → ℕ) (k : User) :
    strategyBDesiredProfiles tBar Q r s Ssec B pOf k = if pOf k = r then
      desiredSubpacketProfilesBPrimary Ssec B (nu1 Q tBar) (nu2 Q tBar) s
    else desiredSubpacketProfilesB tBar Q Ssec (pOf k) := rfl

/-- Additive SIC-free decomposition $\sum_{j=1}^{\nu_1} \mathbf{x}_{\mathsf{B}}^j =
\mathbf{x}_{\mathsf{B}}$ under Strategy B. -/
theorem sum_transmissionVectorBSicFree_eq_transmissionVectorB
    {L : ℕ} {User : Type*} [DecidableEq User] (realE : Finset User) (V : ℕ → Finset User)
    (tBar Q r s : ℕ) (Ssec : Finset ℕ) (B : ℕ → Finset ℕ) (pOf : User → ℕ)
    (Λchoice : ℕ → User → Finset ℕ) (w : Finset ℕ → User → EuclideanSpace ℂ (Fin L))
    (W : Finset ℕ → User → ℂ) (htQ : tBar + 1 ≤ Q) (hr : r ∉ Ssec)
    (hpOf_E : ∀ k ∈ realE, pOf k = r) (hpOf_V : ∀ p ∈ Ssec, ∀ k ∈ V p, pOf k = p)
    (hbijB : Set.BijOn B (Finset.Icc 1 (nu2 Q tBar) : Set ℕ)
      (tupleFamilyB tBar Q Ssec : Set (Finset ℕ)))
    (hbijΛ : ∀ k ∈ servedUsersB realE V Ssec, Set.BijOn (fun j ↦ Λchoice j k)
      (Finset.Icc 1 (nu1 Q tBar) : Set ℕ)
      (strategyBDesiredProfiles tBar Q r s Ssec B pOf k : Set (Finset ℕ))) :
    ∑ j ∈ Finset.Icc 1 (nu1 Q tBar),
        transmissionVectorBSicFree (servedUsersB realE V Ssec) (Λchoice j) w W =
      transmissionVectorB Ssec B
        (fun n ↦ activeUsersC realE V (nu1 Q tBar) (nu2 Q tBar) s n (B n)) (nu2 Q tBar) w W := by
  have hK_sub := activeSlotIndicesK_subset_Icc (ν1 := nu1 Q tBar) (s := s) (nu2_pos htQ)
  have hBsub : ∀ n ∈ Finset.Icc 1 (nu2 Q tBar), B n ⊆ Ssec := fun n hn ↦
    (Finset.mem_powersetCard.mp (Finset.mem_coe.mp (hbijB.mapsTo hn))).1
  have hdiff_inj : Set.InjOn (fun n ↦ Ssec \ B n) (Finset.Icc 1 (nu2 Q tBar) : Set ℕ) :=
    fun n₁ h₁ n₂ h₂ hEq ↦ hbijB.injOn h₁ h₂ (by dsimp at hEq; rw [← Finset.sdiff_sdiff_eq_self
      (hBsub n₁ h₁), ← Finset.sdiff_sdiff_eq_self (hBsub n₂ h₂), hEq])
  have hdisj : ∀ k ∈ realE, ∀ p ∈ Ssec, k ∉ V p := fun k hkE p hp hkp ↦
    hr ((hpOf_V p hp k hkp).symm.trans (hpOf_E k hkE) ▸ hp)
  have himgB : (Finset.Icc 1 (nu2 Q tBar)).image B = tupleFamilyB tBar Q Ssec :=
    Finset.coe_inj.mp (by simpa [Finset.coe_image] using hbijB.image_eq)
  trans ∑ k ∈ servedUsersB realE V Ssec,
      ∑ Λ ∈ strategyBDesiredProfiles tBar Q r s Ssec B pOf k, W Λ k • w Λ k
  · simp only [transmissionVectorBSicFree_def]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k hk ↦ Finset.sum_bij (fun j _ ↦ Λchoice j k)
      (fun _ hj ↦ (hbijΛ k hk).mapsTo hj) (fun _ h₁ _ h₂ ↦ (hbijΛ k hk).injOn h₁ h₂)
      (fun _ hΛ ↦ let ⟨j, hj, hjEq⟩ := (hbijΛ k hk).surjOn hΛ; ⟨j, hj, hjEq⟩) fun _ _ ↦ rfl
  · symm; trans ∑ k ∈ servedUsersB realE V Ssec, ∑ n ∈ (Finset.Icc 1 (nu2 Q tBar)).filter
        (fun n ↦ k ∈ activeUsersC realE V (nu1 Q tBar) (nu2 Q tBar) s n (B n)),
        W (Ssec \ B n) k • w (Ssec \ B n) k
    · simp only [transmissionVectorB_def, Finset.sum_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr fun k hk ↦ ?_]
      rw [activeUsersC_def, Finset.mem_union] at hk; rw [servedUsersB_def, Finset.mem_union]
      exact hk.elim (fun h ↦ Or.inl (by split_ifs at h <;> simp_all)) fun h ↦
        let ⟨p, hpB, hkp⟩ := Finset.mem_biUnion.mp h
        Or.inr (Finset.mem_biUnion.mpr ⟨p, hBsub n hn hpB, hkp⟩)
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [servedUsersB_def, Finset.mem_union] at hk; rcases hk with hkE | hkV
      · have hpk := hpOf_E k hkE
        rw [Finset.filter_congr (q := fun n ↦ n ∈ activeSlotIndicesK (nu1 Q tBar) (nu2 Q tBar) s)
            fun n hn ↦ by rw [activeUsersC_def, Finset.mem_union]; exact ⟨fun h ↦ h.elim
              (fun h' ↦ by split_ifs at h' <;> simp_all) fun h' ↦ by
                rcases Finset.mem_biUnion.mp h' with ⟨p, hpB, hkp⟩
                exact (hdisj k hkE p (hBsub n hn hpB) hkp).elim,
              fun hs ↦ Or.inl (by simp [hs, hkE])⟩,
          Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hK_sub,
          strategyBDesiredProfiles_def, ite_eq_left hpk, desiredSubpacketProfilesBPrimary_def]
        symm; exact Finset.sum_image fun _ h₁ _ h₂ ↦ hdiff_inj (hK_sub h₁) (hK_sub h₂)
      · rcases Finset.mem_biUnion.mp hkV with ⟨p₀, hp₀, hk₀⟩; have hpk := hpOf_V p₀ hp₀ k hk₀
        rw [Finset.filter_congr (q := fun n ↦ p₀ ∈ B n) fun n hn ↦ by
            rw [activeUsersC_def, Finset.mem_union]
            exact ⟨fun h ↦ h.elim (fun h' ↦ by
                split_ifs at h'
                · exact (hdisj k h' p₀ hp₀ hk₀).elim
                · simp at h') fun hkB ↦
                let ⟨p, hpB, hkp⟩ := Finset.mem_biUnion.mp hkB
                (hpOf_V p (hBsub n hn hpB) k hkp).symm.trans hpk ▸ hpB,
              fun hpB ↦ Or.inr (Finset.mem_biUnion.mpr ⟨p₀, hpB, hk₀⟩)⟩,
          strategyBDesiredProfiles_def, ite_eq_right (hpk ▸ fun h ↦ hr (h ▸ hp₀)), hpk,
          desiredSubpacketProfilesB_def, ← himgB, Finset.filter_image, Finset.image_image]
        symm; exact Finset.sum_image fun _ h₁ _ h₂ ↦
          hdiff_inj (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1

/-- SIC-free single-stream decoding for a secondary-profile user $k_0 \in \mathcal{V}_{p_0}$. -/
theorem strategyB_sicFree_secondary_decoding {L : ℕ} {User : Type*} [DecidableEq User]
    (realE : Finset User) (V : ℕ → Finset User) (Ssec : Finset ℕ) (Λchoice : User → Finset ℕ)
    (w : Finset ℕ → User → EuclideanSpace ℂ (Fin L)) (W : Finset ℕ → User → ℂ)
    (h : EuclideanSpace ℂ (Fin L)) (noise : ℂ) {p₀ : ℕ} {k₀ : User} (hp₀ : p₀ ∈ Ssec)
    (hk₀ : k₀ ∈ V p₀) (huncached : p₀ ∉ Λchoice k₀) (hzf : ∀ k ∈ servedUsersB realE V Ssec,
      k₀ ∈ interferingUsersB realE V (Ssec \ Λchoice k) k → inner ℂ h (w (Λchoice k) k) = 0) :
    misoReceivedSignal h (transmissionVectorBSicFree (servedUsersB realE V Ssec) Λchoice w W)
        noise - (∑ k ∈ (servedUsersB realE V Ssec).filter (fun k ↦ p₀ ∈ Λchoice k),
          W (Λchoice k) k * inner ℂ h (w (Λchoice k) k)) =
      W (Λchoice k₀) k₀ * inner ℂ h (w (Λchoice k₀) k₀) + noise := by
  rw [misoReceivedSignal_def, transmissionVectorBSicFree_def, inner_sum]; simp_rw [inner_smul_right]
  rw [← Finset.sum_filter_add_sum_filter_not (servedUsersB realE V Ssec) (fun k ↦ p₀ ∈ Λchoice k),
    add_assoc, add_sub_cancel_left]
  refine congrArg (· + noise) (Finset.sum_eq_single k₀ (fun k hk hne ↦ ?_) fun hnot ↦ (hnot <|
      Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p₀, hp₀, hk₀⟩),
        huncached⟩).elim)
  rw [Finset.mem_filter] at hk
  rw [hzf k hk.1 (mem_interferingUsersB_right (Finset.mem_sdiff.mpr ⟨hp₀, hk.2⟩) hk₀ hne), mul_zero]

/-- SIC-free single-stream decoding for a primary-profile user $k_0 \in \mathrm{realE}$. -/
theorem strategyB_sicFree_primary_decoding {L : ℕ} {User : Type*} [DecidableEq User]
    (realE : Finset User) (V : ℕ → Finset User) (Ssec : Finset ℕ) (Λchoice : User → Finset ℕ)
    (w : Finset ℕ → User → EuclideanSpace ℂ (Fin L)) (W : Finset ℕ → User → ℂ)
    (h : EuclideanSpace ℂ (Fin L)) (noise : ℂ) {k₀ : User} (hk₀ : k₀ ∈ realE)
    (hzf : ∀ k ∈ servedUsersB realE V Ssec,
      k₀ ∈ interferingUsersB realE V (Ssec \ Λchoice k) k → inner ℂ h (w (Λchoice k) k) = 0) :
    misoReceivedSignal h
        (transmissionVectorBSicFree (servedUsersB realE V Ssec) Λchoice w W) noise =
      W (Λchoice k₀) k₀ * inner ℂ h (w (Λchoice k₀) k₀) + noise := by
  rw [misoReceivedSignal_def, transmissionVectorBSicFree_def, inner_sum]; simp_rw [inner_smul_right]
  refine congrArg (· + noise) (Finset.sum_eq_single k₀ (fun k hk hne ↦ ?_) fun hnot ↦
    (hnot (Finset.mem_union_left _ hk₀)).elim)
  rw [hzf k hk (mem_interferingUsersB_left hk₀ hne), mul_zero]

/-- Any finite set $s$ of cardinality $n$ admits a bijection from $\{1, \dots, n\}$ onto $s$. -/
theorem exists_bijOn_Icc_of_card_eq {α : Type*} [Nonempty α] (s : Finset α) {n : ℕ}
    (hcard : s.card = n) : ∃ f : ℕ → α, Set.BijOn f (Finset.Icc 1 n : Set ℕ) (s : Set α) := by
  let e := s.equivFin
  refine ⟨fun i ↦ if hi : 1 ≤ i ∧ i ≤ n then (e.symm ⟨i - 1, by omega⟩).1 else
      Classical.arbitrary α, fun i hi ↦ by simp [Finset.mem_Icc.mp hi], fun _ h₁ _ h₂ heq ↦ by
      have h₁' := Finset.mem_Icc.mp h₁; have h₂' := Finset.mem_Icc.mp h₂
      simp only [h₁', h₂', and_self, dite_eq_left_of_eq_true] at heq
      have := Fin.mk.inj_iff.mp (e.symm.injective (Subtype.ext heq)); omega,
    fun a ha ↦ let idx := e ⟨a, Finset.mem_coe.mp ha⟩
      ⟨idx.1 + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by have := idx.isLt; omega⟩), by
        dsimp; rw [ite_eq_left_iff.mpr fun hn ↦ by have := idx.isLt; omega]
        exact congrArg Subtype.val (e.symm_apply_apply _)⟩⟩

private lemma exists_Λchoice_of_forall {User : Type*} (T : Finset User) (n : ℕ)
    (F : User → Set (Finset ℕ))
    (hex : ∀ k ∈ T, ∃ g : ℕ → Finset ℕ, Set.BijOn g (Finset.Icc 1 n : Set ℕ) (F k)) :
    ∃ Λ : ℕ → User → Finset ℕ, ∀ k ∈ T,
      Set.BijOn (fun j ↦ Λ j k) (Finset.Icc 1 n : Set ℕ) (F k) := by
  classical
  refine ⟨fun j k ↦ if hk : k ∈ T then (hex k hk).choose j else ∅, fun k hk ↦ ?_⟩
  rw [show (fun j ↦ if hk' : k ∈ T then (hex k hk').choose j else ∅) = (hex k hk).choose from
    funext fun _ ↦ dite_eq_left_of_eq_true (eq_true hk)]; exact (hex k hk).choose_spec

/-- Existence of a Strategy A SIC-free subpacket assignment `Λchoice`. -/
theorem exists_strategyA_sicFree_Λchoice {User : Type*} [DecidableEq User]
    (N : Finset ℕ) (tBar Q : ℕ) (S : ℕ → ℕ → Finset User) (c : ℕ) (pOf : User → ℕ)
    (hN : N.card = Q) (hQ : tBar + 1 ≤ Q) (hpOf : ∀ p ∈ N, ∀ k ∈ S p c, pOf k = p) :
    ∃ Λchoice : ℕ → User → Finset ℕ, ∀ k ∈ servedUsersA N S c,
      Set.BijOn (fun j ↦ Λchoice j k) (Finset.Icc 1 (nu2 Q tBar) : Set ℕ)
        (desiredSubpacketProfilesA N tBar (pOf k) : Set (Finset ℕ)) :=
  exists_Λchoice_of_forall _ _ _ fun k hk ↦ by
    rw [servedUsersA_def, Finset.mem_biUnion] at hk; rcases hk with ⟨p, hpN, hkS⟩
    exact exists_bijOn_Icc_of_card_eq _ (card_desiredSubpacketProfilesA hN
      (hpOf p hpN k hkS ▸ hpN) hQ)

/-- Existence of a Strategy B SIC-free subpacket assignment `Λchoice`. -/
theorem exists_strategyB_sicFree_Λchoice {User : Type*} [DecidableEq User]
    (realE : Finset User) (V : ℕ → Finset User) (tBar Q r s : ℕ) (Ssec : Finset ℕ)
    (B : ℕ → Finset ℕ) (pOf : User → ℕ) (htQ : tBar + 2 ≤ Q) (hSsec : Ssec.card = Q - 1)
    (hr : r ∉ Ssec) (hpOf_E : ∀ k ∈ realE, pOf k = r) (hpOf_V : ∀ p ∈ Ssec, ∀ k ∈ V p, pOf k = p)
    (hB_inj : Set.InjOn B (Finset.Icc 1 (nu2 Q tBar) : Set ℕ))
    (hB_sub : ∀ n ∈ Finset.Icc 1 (nu2 Q tBar), B n ⊆ Ssec) :
    ∃ Λchoice : ℕ → User → Finset ℕ, ∀ k ∈ servedUsersB realE V Ssec,
      Set.BijOn (fun j ↦ Λchoice j k) (Finset.Icc 1 (nu1 Q tBar) : Set ℕ)
        (strategyBDesiredProfiles tBar Q r s Ssec B pOf k : Set (Finset ℕ)) :=
  exists_Λchoice_of_forall _ _ _ fun k hk ↦ exists_bijOn_Icc_of_card_eq _ <| by
    rw [servedUsersB_def, Finset.mem_union] at hk; rcases hk with hkE | hkV
    · rw [strategyBDesiredProfiles_def, ite_eq_left (hpOf_E k hkE)]
      refine card_desiredSubpacketProfilesBPrimary ?_ (nu2_pos (by omega)) hB_inj hB_sub
      rw [nu1_def, nu2_def, show Q - 1 = (Q - 2) + 1 by omega,
        show Q - tBar - 1 = (Q - tBar - 2) + 1 by omega, Nat.choose_succ_succ']
      exact Nat.le_add_right _ _
    · rcases Finset.mem_biUnion.mp hkV with ⟨p₀, hp₀, hk₀⟩; have hpk := hpOf_V p₀ hp₀ k hk₀
      rw [strategyBDesiredProfiles_def, ite_eq_right (hpk ▸ fun h ↦ hr (h ▸ hp₀)), hpk]
      exact card_desiredSubpacketProfilesB htQ hSsec hp₀

/-! ### Unicast 3-Step Greedy Scheduling Algorithm -/

/-- One round of the 3-step greedy unicast scheduling algorithm. -/
def ucGreedyStep (α : ℕ) (rem : List ℕ) : List ℕ :=
  let s := rem.mergeSort (fun a b ↦ b ≤ a); (s.take α).map (· - 1) ++ s.drop α

/-- Definitional unfolding of `ucGreedyStep`. -/
lemma ucGreedyStep_def (α : ℕ) (rem : List ℕ) : ucGreedyStep α rem =
    let s := rem.mergeSort (fun a b ↦ b ≤ a); (s.take α).map (· - 1) ++ s.drop α := rfl

private lemma desc_pairwise_mergeSort (rem : List ℕ) :
    (rem.mergeSort (fun a b ↦ b ≤ a)).Pairwise (fun a b ↦ decide (b ≤ a) = true) :=
  List.pairwise_mergeSort (fun _ _ _ ↦ by simp_all; omega) (fun _ _ ↦ by simp; omega) rem

private lemma sum_sub_add_len (l : List ℕ) (h : ∀ x ∈ l, 1 ≤ x) :
    (l.map (· - 1)).sum + l.length = l.sum := by
  induction l with | nil => simp | cons x _ ih =>
    have := h x (by simp); have := ih fun y hy ↦ h y (by simp [hy]); simp; omega

private lemma sum_le_len_of_le_one (l : List ℕ) (h : ∀ x ∈ l, x ≤ 1) : l.sum ≤ l.length := by
  induction l with | nil => simp | cons x _ ih =>
    have := h x (by simp); have := ih fun y hy ↦ h y (by simp [hy]); simp; omega

private lemma sum_pos_of_not_all_zero {rem : List ℕ} (h : ¬ rem.all (· == 0) = true) :
    0 < rem.sum := by
  by_contra h0; exact h (List.all_eq_true.mpr fun x hx ↦ by
    simp [Nat.le_zero.mp ((List.le_sum_of_mem hx).trans (by omega : rem.sum ≤ 0))])

private lemma sum_ucGreedyStep_lt {α : ℕ} {rem : List ℕ}
    (hα : 0 < α) (hne : ¬ rem.all (· == 0) = true) : (ucGreedyStep α rem).sum < rem.sum := by
  set s := rem.mergeSort (fun a b ↦ b ≤ a); have hp := List.mergeSort_perm rem (fun a b ↦ b ≤ a)
  have hpos : 0 < s.sum := hp.sum_eq.symm ▸ sum_pos_of_not_all_zero hne
  have hpair : s.Pairwise _ := desc_pairwise_mergeSort rem
  cases hs : s with | nil => simp [hs] at hpos | cons x₀ xs =>
  have hx₀ : 0 < x₀ := by
    by_contra h0; rw [hs] at hpair hpos
    have hxs0 : ∀ y ∈ xs, y = 0 := fun y hy ↦ by
      have := (List.pairwise_cons.mp hpair).1 y hy; simp only [decide_eq_true_eq] at this; omega
    simp [show x₀ = 0 by omega, List.sum_eq_zero_iff.mpr hxs0] at hpos
  have hsp : (s.take α).sum + (s.drop α).sum = rem.sum := by
    rw [← List.sum_append, List.take_append_drop, hp.sum_eq]
  have htake : s.take α = x₀ :: xs.take (α - 1) := by
    rw [hs]; conv_lhs => rw [show α = (α - 1) + 1 by omega, List.take_succ_cons]
  have hle : ((xs.take (α - 1)).map (· - 1)).sum ≤ (xs.take (α - 1)).sum := by
    clear * -; induction xs.take (α - 1) with | nil => simp | cons _ _ _ => simp; omega
  rw [ucGreedyStep_def, List.sum_append]
  change ((s.take α).map (· - 1)).sum + (s.drop α).sum < rem.sum
  rw [htake] at hsp ⊢; simp only [List.map_cons, List.sum_cons] at *; omega

/-- Total number of transmission rounds executed by the 3-step greedy unicast scheduler. -/
def ucGreedyRounds (α : ℕ) (rem : List ℕ) : ℕ :=
  if h : 0 < α ∧ ¬ rem.all (· == 0) = true then 1 + ucGreedyRounds α (ucGreedyStep α rem) else 0
termination_by rem.sum
decreasing_by exact sum_ucGreedyStep_lt h.1 h.2

/-- Equation lemma for `ucGreedyRounds`. -/
lemma ucGreedyRounds_def (α : ℕ) (rem : List ℕ) : ucGreedyRounds α rem =
    if 0 < α ∧ ¬ rem.all (· == 0) = true then 1 + ucGreedyRounds α (ucGreedyStep α rem) else 0 := by
  conv_lhs => rw [ucGreedyRounds]
  split_ifs <;> rfl

private lemma balanced_ucGreedyStep {α : ℕ} {rem : List ℕ}
    (hbal : ∃ q, ∀ x ∈ rem, q ≤ x ∧ x ≤ q + 1) :
    ∃ q', ∀ x ∈ ucGreedyStep α rem, q' ≤ x ∧ x ≤ q' + 1 := by
  rcases hbal with ⟨q, hq⟩; set s := rem.mergeSort (fun a b ↦ b ≤ a)
  have hs : ∀ x ∈ s, q ≤ x ∧ x ≤ q + 1 :=
    fun x hx ↦ hq x ((List.mergeSort_perm rem _).mem_iff.mp hx)
  by_cases hd : ∀ y ∈ s.drop α, y ≤ q
  · refine ⟨q - 1, fun z hz ↦ ?_⟩; rw [ucGreedyStep_def, List.mem_append] at hz
    rcases hz with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨x, hx, rfl⟩; have := hs x (List.mem_of_mem_take hx); omega
    · have := hs z (List.mem_of_mem_drop h2); have := hd z h2; omega
  · push Not at hd; rcases hd with ⟨y, hyd, _⟩; have := hs y (List.mem_of_mem_drop hyd)
    have hp : s.Pairwise _ := desc_pairwise_mergeSort rem
    rw [← List.take_append_drop α s, List.pairwise_append] at hp
    refine ⟨q, fun z hz ↦ ?_⟩; rw [ucGreedyStep_def, List.mem_append] at hz
    rcases hz with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨x, hx, rfl⟩; have := hs x (List.mem_of_mem_take hx)
      have := hp.2.2 x hx y hyd; simp only [decide_eq_true_eq] at *; omega
    · exact hs z (List.mem_of_mem_drop h2)

private lemma ucGreedyRounds_eq_ceilDiv_of_balanced {α KU : ℕ} (hα : 0 < α) (hKU : 0 < KU) :
    ∀ n : ℕ, ∀ rem : List ℕ, rem.sum = n → rem.length = KU →
      (∃ q, ∀ x ∈ rem, q ≤ x ∧ x ≤ q + 1) → ucGreedyRounds α rem = ceilDiv rem.sum (min KU α) := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro rem hn hlen hbal; have hmin : 0 < min KU α := lt_min hKU hα
    by_cases hall : rem.all (· == 0) = true
    · rw [ucGreedyRounds_def, ite_eq_right (by simp [hall]), List.sum_eq_zero_iff.mpr fun x hx ↦
          by simpa using (List.all_eq_true.mp hall) x hx, ceilDiv_def, zero_add,
        Nat.div_eq_of_lt (by omega)]
    · have hlen_step : (ucGreedyStep α rem).length = KU := by
        rw [ucGreedyStep_def, List.length_append, List.length_map, List.length_take,
          List.length_drop, List.length_mergeSort]; omega
      rw [ucGreedyRounds_def, ite_eq_left ⟨hα, hall⟩, ih _ (hn ▸ sum_ucGreedyStep_lt hα hall)
        _ rfl hlen_step (balanced_ucGreedyStep hbal)]
      set s := rem.mergeSort (fun a b ↦ b ≤ a); have hp := List.mergeSort_perm rem (fun a b ↦ b ≤ a)
      have htake : (s.take α).length = min KU α := by
        rw [List.length_take, hp.length_eq.trans hlen, min_comm]
      have hsp : (s.take α).sum + (s.drop α).sum = rem.sum := by
        rw [← List.sum_append, List.take_append_drop, hp.sum_eq]
      by_cases ht_pos : ∀ x ∈ s.take α, 1 ≤ x
      · have := sum_sub_add_len (s.take α) ht_pos
        have hstep : (ucGreedyStep α rem).sum = rem.sum - min KU α := by
          rw [ucGreedyStep_def, List.sum_append]
          change ((s.take α).map (· - 1)).sum + (s.drop α).sum = _; omega
        rw [hstep, ceilDiv_def, ceilDiv_def, show rem.sum + min KU α - 1 =
            (rem.sum - min KU α + min KU α - 1) + 1 * min KU α by omega,
          Nat.add_mul_div_right _ _ hmin]; omega
      · push Not at ht_pos; rcases ht_pos with ⟨z, hzt, _⟩; rcases hbal with ⟨q, hq⟩
        have hle1 : ∀ x ∈ s, x ≤ 1 := fun x hx ↦ by
          have := hq z (hp.mem_iff.mp (List.mem_of_mem_take hzt))
          have := hq x (hp.mem_iff.mp hx); omega
        have hpair : s.Pairwise _ := desc_pairwise_mergeSort rem
        rw [← List.take_append_drop α s, List.pairwise_append] at hpair
        have hd0 : ∀ y ∈ s.drop α, y = 0 := fun y hy ↦ by
          have := hpair.2.2 z hzt y hy; simp only [decide_eq_true_eq] at this; omega
        have hn0 : (ucGreedyStep α rem).sum = 0 := List.sum_eq_zero_iff.mpr fun x hx ↦ by
          rw [ucGreedyStep_def, List.mem_append] at hx; rcases hx with h1 | h2
          · rcases List.mem_map.mp h1 with ⟨w, hw, rfl⟩
            have := hle1 w (List.mem_of_mem_take hw); omega
          · exact hd0 x h2
        have := List.sum_eq_zero_iff.mpr hd0; have := sum_pos_of_not_all_zero hall
        have := sum_le_len_of_le_one (s.take α) fun x hx ↦ hle1 x (List.mem_of_mem_take hx)
        rw [hn0, ceilDiv_def, ceilDiv_def, zero_add, Nat.div_eq_of_lt (by omega), show rem.sum +
            min KU α - 1 = (rem.sum - 1) + 1 * min KU α by omega,
          Nat.add_mul_div_right _ _ hmin, Nat.div_eq_of_lt (by omega)]

/-- Greedy unicast round-count identity $\lceil K_U m / \min(K_U, \alpha) \rceil$. -/
theorem uc_greedy_rounds_eq_ceilDiv {α KU m : ℕ} (hα : 0 < α) (hKU : 0 < KU) :
    ucGreedyRounds α (List.replicate KU m) = ceilDiv (KU * m) (min KU α) := by
  simpa using ucGreedyRounds_eq_ceilDiv_of_balanced hα hKU (KU * m) (List.replicate KU m)
    (by simp) (by simp) ⟨m, fun x hx ↦ by rw [(List.mem_replicate.mp hx).2]; omega⟩

/-! ### Strategy Comparison (Remark 4) -/

/-- Under full CC coverage ($K_U = 0$) and non-integer $\alpha / \hat{\eta}$, Strategy B strictly
exceeds Strategy A in closed-form $\mathrm{DoF}$. -/
theorem cor_dof_strategyA_lt_strategyB_all_cc {P tBar QA QB α ηHat : ℕ} {η : ℕ → ℕ}
    (hP : 0 < P) (hηHat : 0 < ηHat) (hndvd : ¬ ηHat ∣ α) (hQB2 : 2 ≤ QB) (hQBP : QB ≤ P)
    (hQA_low : tBar + 1 ≤ QA) (hQA_high : QA ≤ tBar + α / ηHat)
    (hη : ∀ p ∈ Finset.Icc 1 P, 0 < η p ∧ η p ≤ ηHat) :
    dofStrategyA P tBar QA α ηHat ηHat η < dofStrategyB P tBar QB α ηHat η := by
  have hη_pos : ∀ p ∈ Finset.Icc 1 P, 0 < η p := fun p hp ↦ (hη p hp).1
  have hη_le : ∀ p ∈ Finset.Icc 1 P, η p ≤ ηHat := fun p hp ↦ (hη p hp).2
  have hUC : ucUsersCount P ηHat η = 0 := (ucUsersCount_eq_zero_iff P ηHat η).mpr hη_le
  have h1 : 1 ∈ Finset.Icc 1 P := Finset.mem_Icc.mpr ⟨le_rfl, hP⟩
  have hK_pos : 0 < totalActiveUsers P η :=
    lt_of_lt_of_le (hη_pos 1 h1) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h1)
  have hα_pos : 0 < α := Nat.pos_of_ne_zero fun h0 ↦ hndvd (h0 ▸ dvd_zero ηHat)
  rw [show dofStrategyB P tBar QB α ηHat η =
      (totalActiveUsers P η * (ηHat * tBar + α) : ℚ) / (P * ηHat) from by
    rw [dofStrategyB_def, ite_eq_left hUC, ccActiveQuintuplesB_eq_of_pos hQB2 hQBP hηHat hη_pos]
    have : 0 < nu2 QB tBar := by rw [nu2_def]; exact Nat.choose_pos (by omega)
    have : 0 < (P - 1).choose (QB - 1) := Nat.choose_pos (by omega)
    push_cast; rw [div_eq_div_iff (by positivity) (by positivity)]; ring]
  by_cases hQAP : QA ≤ P
  · rw [cor_dof_strategyA_all_cc P tBar QA α ηHat η hP (by omega) hQAP hη_pos hη_le hηHat,
      div_lt_div_iff₀ (by exact_mod_cast hP) (by positivity)]
    have hθ := thetaB_pos_of_not_dvd hndvd; have hdiv := etaHat_mul_div_add_thetaB α ηHat
    have hmul : (QA : ℚ) * ηHat < (ηHat : ℚ) * tBar + α := by
      exact_mod_cast show QA * ηHat < ηHat * tBar + α by
        have := Nat.mul_le_mul_right ηHat hQA_high
        rw [Nat.add_mul, Nat.mul_comm tBar ηHat, Nat.mul_comm (α / ηHat) ηHat] at this; omega
    linarith [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hmul (by exact_mod_cast hK_pos :
      (0 : ℚ) < totalActiveUsers P η)) (by exact_mod_cast hP : (0 : ℚ) < P)]
  · rw [dofStrategyA_def, ite_eq_left hUC, Nat.choose_eq_zero_of_lt (by omega)]
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div]; positivity

end Papers.arxiv_2310_13298

end
