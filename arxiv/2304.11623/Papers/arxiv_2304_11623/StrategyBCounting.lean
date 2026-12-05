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

public import Papers.arxiv_2304_11623.StrategyBDecoding

/-!
# Strategy B Service Multiplicity and Subpacket Counting

Per-user transmission service multiplicity (`r = u.1` and `r ≠ u.1`), binomial subpacket
accounting identities, and exact uncached mini-file delivery counts for Transmission Strategy B
(`α > η̂` with non-integer `α / η̂`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2304_11623.strategyBServesUser`: predicate asserting that an active Strategy B
  transmission quintuple `(r, c, I, m, s)` serves coded-caching user `u`.
- `Papers.arxiv_2304_11623.strategyB_user_count_self`, `strategyB_user_count_other`,
  `strategyB_user_count_total`: exact counts of active Strategy B transmissions serving a CC user
  with `r = u.1`, `r ≠ u.1`, and overall.
- `Papers.arxiv_2304_11623.strategyB_subpackets_identity`,
  `strategyB_subpackets_identity_real`: natural and real binomial identities relating total
  delivered subpackets to the missing cache fraction `1 - cacheRatio t P`.
- `Papers.arxiv_2304_11623.strategyB_uncached_minifile_count`: exact delivery multiplicity of
  each uncached mini-file `Θ ∈ miniFiles P t \ cacheSet t u.1` for CC user `u`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2304.11623v1`):
- Theorem `\label{thm: DoF}` (Strategy B) and Appendix `\label{subsection: proof B}`:
  `strategyBServesUser`, `strategyB_user_count_self`, `strategyB_user_count_other`,
  `strategyB_user_count_total`, `strategyB_subpackets_identity`,
  `strategyB_subpackets_identity_real`, `strategyB_uncached_minifile_count`.
-/

namespace Papers.arxiv_2304_11623

public section

section StrategyBCounting

/-- Predicate asserting that transmission quintuple `(r, c, I, m, s)` is active
(`strategyBActive = 1`) and serves CC user `u` (either in `strategyBERealUsers` for `r = u.1` or
via `u.1 ∈ B` for `r ≠ u.1`). -/
def strategyBServesUser {P : ℕ} (etaHat theta : ℕ) (eta : Fin P → ℕ) (r : Fin P)
    (c : Fin (P - 1)) (I : Finset (Fin (P - 1))) (m : Fin etaHat) (u : User eta) : Prop :=
  strategyBActive etaHat theta eta r c m = 1 ∧
    (u ∈ strategyBERealUsers etaHat theta eta r m ∨
      (u ∈ ccUserSet etaHat eta ∧ u.1 ∈ strategyBB r c I))

theorem strategyBServesUser_def {P : ℕ} (etaHat theta : ℕ) (eta : Fin P → ℕ) (r : Fin P)
    (c : Fin (P - 1)) (I : Finset (Fin (P - 1))) (m : Fin etaHat) (u : User eta) :
    strategyBServesUser etaHat theta eta r c I m u ↔
      strategyBActive etaHat theta eta r c m = 1 ∧
        (u ∈ strategyBERealUsers etaHat theta eta r m ∨
          (u ∈ ccUserSet etaHat eta ∧ u.1 ∈ strategyBB r c I)) := by
  rfl

instance instDecidableStrategyBServesUser {P : ℕ} (etaHat theta : ℕ) (eta : Fin P → ℕ)
    (r : Fin P) (c : Fin (P - 1)) (I : Finset (Fin (P - 1))) (m : Fin etaHat)
    (u : User eta) : Decidable (strategyBServesUser etaHat theta eta r c I m u) :=
  decidable_of_iff _ (strategyBServesUser_def etaHat theta eta r c I m u).symm

/-- Number of active transmission quintuples with `r = u.1` serving CC user `u`:
`theta * nu2 * (P - 1).choose (Q - 1)` transmissions (each delivering `nu1` subpackets). -/
theorem strategyB_user_count_self {P Q t etaHat theta : ℕ}
    (hQ : 2 ≤ Q) (hQP : Q ≤ P) (htheta : theta ≤ etaHat) (eta : Fin P → ℕ)
    {u : User eta} (hu : u ∈ ccUserSet etaHat eta) :
    ∑ c : Fin (P - Q + 1),
      ∑ I ∈ strategyBI P Q (Fin.castLE (by omega) c),
        ∑ m : Fin etaHat, ∑ _s : Fin (nu2 Q t),
          (if strategyBServesUser etaHat theta eta u.1 (Fin.castLE (by omega) c) I m u
            then 1 else 0) =
      theta * nu2 Q t * (P - 1).choose (Q - 1) := by
  have hu_prof : u ∈ ccProfileUsers etaHat eta u.1 := by
    rw [mem_ccProfileUsers_iff]
    exact ⟨rfl, (mem_ccUserSet_iff etaHat eta u).mp hu⟩
  have hinner :
      ∀ (c : Fin (P - Q + 1)) (I : Finset (Fin (P - 1))),
        ∑ m : Fin etaHat, ∑ _s : Fin (nu2 Q t),
          (if strategyBServesUser etaHat theta eta u.1 (Fin.castLE (by omega) c) I m u
            then 1 else 0) =
          theta * nu2 Q t := by
    intro c I
    have hiff : ∀ m : Fin etaHat,
        strategyBServesUser etaHat theta eta u.1 (Fin.castLE (by omega) c) I m u ↔
          u ∈ strategyBERealUsers etaHat theta eta u.1 m := by
      intro m
      rw [strategyBServesUser_def]
      constructor
      · rintro ⟨_, hm | ⟨_, hmem⟩⟩
        · exact hm
        · exact False.elim (strategyBB_not_mem_self u.1 (Fin.castLE (by omega) c) I hmem)
      · intro hm
        exact ⟨strategyBActive_eq_one_of_mem_realUsers _ hm, Or.inl hm⟩
    have hcongr :
        (∑ m : Fin etaHat, ∑ _s : Fin (nu2 Q t),
          if strategyBServesUser etaHat theta eta u.1 (Fin.castLE (by omega) c) I m u
            then 1 else 0) =
        ∑ m : Fin etaHat,
          (if u ∈ strategyBERealUsers etaHat theta eta u.1 m then nu2 Q t else 0) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp [hiff m]
    rw [hcongr, ← Finset.sum_filter]
    simp only [Finset.sum_const, smul_eq_mul, strategyBE_user_count htheta eta u.1 hu_prof]
  calc
    ∑ c : Fin (P - Q + 1),
      ∑ I ∈ strategyBI P Q (Fin.castLE (by omega) c),
        ∑ m : Fin etaHat, ∑ _s : Fin (nu2 Q t),
          (if strategyBServesUser etaHat theta eta u.1 (Fin.castLE (by omega) c) I m u
            then 1 else 0)
      = ∑ c : Fin (P - Q + 1),
          ∑ _I ∈ strategyBI P Q (Fin.castLE (by omega) c), (theta * nu2 Q t) := by
          refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun I _ ↦ hinner c I
    _ = ∑ _B ∈ (Finset.univ.erase u.1).powersetCard (Q - 1), (theta * nu2 Q t) :=
          sum_strategyBB_eq hQ hQP u.1 (fun _ ↦ theta * nu2 Q t)
    _ = theta * nu2 Q t * (P - 1).choose (Q - 1) := by
          rw [Finset.sum_const, Finset.card_powersetCard,
            Finset.card_erase_of_mem (Finset.mem_univ u.1), Finset.card_fin, smul_eq_mul,
            mul_comm]

/-- Number of active transmission quintuples with `r ≠ u.1` serving CC user `u`:
`etaHat * nu2 * (P - 1) * (P - 2).choose (Q - 2)` transmissions (each delivering `nu1`
subpackets). -/
theorem strategyB_user_count_other {P Q t etaHat theta : ℕ}
    (hQ : 2 ≤ Q) (hQP : Q ≤ P) (eta : Fin P → ℕ) (hanti : Antitone eta)
    {u : User eta} (hu : u ∈ ccUserSet etaHat eta) :
    ∑ r ∈ Finset.univ.erase u.1,
      ∑ c : Fin (P - Q + 1),
        ∑ I ∈ strategyBI P Q (Fin.castLE (by omega) c),
          ∑ m : Fin etaHat, ∑ _s : Fin (nu2 Q t),
            (if strategyBServesUser etaHat theta eta r (Fin.castLE (by omega) c) I m u
              then 1 else 0) =
      etaHat * nu2 Q t * (P - 1) * (P - 2).choose (Q - 2) := by
  have hinner :
      ∀ r ∈ Finset.univ.erase u.1,
        ∑ c : Fin (P - Q + 1),
          ∑ I ∈ strategyBI P Q (Fin.castLE (by omega) c),
            ∑ m : Fin etaHat, ∑ _s : Fin (nu2 Q t),
              (if strategyBServesUser etaHat theta eta r (Fin.castLE (by omega) c) I m u
                then 1 else 0) =
          etaHat * nu2 Q t * (P - 2).choose (Q - 2) := by
    intro r hr
    have hne : u.1 ≠ r := (Finset.mem_erase.mp hr).1.symm
    have hstep :
        (∑ c : Fin (P - Q + 1),
          ∑ I ∈ strategyBI P Q (Fin.castLE (by omega) c),
            ∑ m : Fin etaHat, ∑ _s : Fin (nu2 Q t),
              if strategyBServesUser etaHat theta eta r (Fin.castLE (by omega) c) I m u
                then 1 else 0) =
        ∑ c : Fin (P - Q + 1),
          ∑ I ∈ strategyBI P Q (Fin.castLE (by omega) c),
            (if u.1 ∈ strategyBB r (Fin.castLE (by omega) c) I
              then etaHat * nu2 Q t else 0) := by
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun I hI ↦ ?_
      have hiff : ∀ m : Fin etaHat,
          strategyBServesUser etaHat theta eta r (Fin.castLE (by omega) c) I m u ↔
            u.1 ∈ strategyBB r (Fin.castLE (by omega) c) I := by
        intro m
        rw [strategyBServesUser_def]
        constructor
        · rintro ⟨_, hm | ⟨_, hmem⟩⟩
          · exact False.elim (hne (strategyBERealUsers_fst_eq hm))
          · exact hmem
        · intro hmem
          exact ⟨strategyBActive_eq_one_of_mem_strategyBB hanti hI m hu hmem,
            Or.inr ⟨hu, hmem⟩⟩
      simp only [hiff _]
      split_ifs <;> simp [mul_comm]
    rw [hstep, sum_strategyBB_eq hQ hQP r
      (fun B ↦ if u.1 ∈ B then etaHat * nu2 Q t else 0)]
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have hflt :
        ((Finset.univ.erase r).powersetCard (Q - 1) |>.filter (u.1 ∈ ·)).card =
          (P - 2).choose (Q - 2) := by
      let T : Finset (Finset (Fin P)) := ((Finset.univ.erase r).erase u.1).powersetCard (Q - 2)
      have hTcard : T.card = (P - 2).choose (Q - 2) := by
        rw [Finset.card_powersetCard,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ u.1⟩),
          Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_fin]
        rfl
      have himg :
          ((Finset.univ.erase r).powersetCard (Q - 1) |>.filter (u.1 ∈ ·)).image
              (fun B ↦ B.erase u.1) = T := by
        ext A
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_powersetCard, T]
        constructor
        · rintro ⟨B, ⟨⟨hBsub, hBcard⟩, huB⟩, rfl⟩
          refine ⟨Finset.erase_subset_erase u.1 hBsub, ?_⟩
          rw [Finset.card_erase_of_mem huB, hBcard]
          omega
        · rintro ⟨hAsub, hAcard⟩
          have huA : u.1 ∉ A := fun h ↦ (Finset.mem_erase.mp (hAsub h)).1 rfl
          refine ⟨insert u.1 A, ⟨⟨?_, ?_⟩, Finset.mem_insert_self u.1 A⟩,
            Finset.erase_insert huA⟩
          · exact Finset.insert_subset_iff.mpr
              ⟨Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩,
                hAsub.trans (Finset.erase_subset u.1 _)⟩
          · rw [Finset.card_insert_of_notMem huA, hAcard]
            omega
      have hinj :
          (↑((Finset.univ.erase r).powersetCard (Q - 1) |>.filter (u.1 ∈ ·)) :
            Set (Finset (Fin P))).InjOn (fun B ↦ B.erase u.1) := by
        intro B₁ hB₁ B₂ hB₂ hEq
        rw [Finset.mem_coe, Finset.mem_filter] at hB₁ hB₂
        dsimp only at hEq
        rw [← Finset.insert_erase hB₁.2, ← Finset.insert_erase hB₂.2, hEq]
      rw [← hTcard, ← himg, Finset.card_image_of_injOn hinj]
    rw [hflt, mul_comm]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ u.1), Finset.card_fin, smul_eq_mul]
  ring

/-- Total number of active Strategy B transmissions serving a CC user `u`:
`(P - 1).choose (Q - 1) * nu2 Q t * (etaHat * t + alpha)`. -/
theorem strategyB_user_count_total {P Q t etaHat alpha : ℕ}
    (hQ : 2 ≤ Q) (hQP : Q ≤ P) (hpos : 0 < etaHat)
    (hQeq : Q = t + alpha / etaHat + 1) (eta : Fin P → ℕ) (hanti : Antitone eta)
    {u : User eta} (hu : u ∈ ccUserSet etaHat eta) :
    ∑ r : Fin P,
      ∑ c : Fin (P - Q + 1),
        ∑ I ∈ strategyBI P Q (Fin.castLE (by omega) c),
          ∑ m : Fin etaHat, ∑ _s : Fin (nu2 Q t),
            (if strategyBServesUser etaHat (theta alpha etaHat) eta r
                (Fin.castLE (by omega) c) I m u then 1 else 0) =
      (P - 1).choose (Q - 1) * nu2 Q t * (etaHat * t + alpha) := by
  have hP : 1 ≤ P := by omega
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin P))
    (fun r ↦ ∑ c : Fin (P - Q + 1),
      ∑ I ∈ strategyBI P Q (Fin.castLE (by omega) c),
        ∑ m : Fin etaHat, ∑ _s : Fin (nu2 Q t),
          if strategyBServesUser etaHat (theta alpha etaHat) eta r
              (Fin.castLE (by omega) c) I m u then 1 else 0)
    (Finset.mem_univ u.1)
  rw [← hsplit,
    strategyB_user_count_self hQ hQP (theta_le hpos) eta hu,
    strategyB_user_count_other hQ hQP eta hanti hu]
  have habs := mul_choose_pred hQ hP
  have hmul_eq : etaHat * nu2 Q t * (P - 1) * (P - 2).choose (Q - 2) =
      etaHat * nu2 Q t * (Q - 1) * (P - 1).choose (Q - 1) := by
    calc
      etaHat * nu2 Q t * (P - 1) * (P - 2).choose (Q - 2)
        = etaHat * nu2 Q t * ((P - 1) * (P - 2).choose (Q - 2)) := by ring
      _ = etaHat * nu2 Q t * ((Q - 1) * (P - 1).choose (Q - 1)) := by rw [habs]
      _ = etaHat * nu2 Q t * (Q - 1) * (P - 1).choose (Q - 1) := by ring
  rw [hmul_eq]
  have hQ1 : Q - 1 = t + alpha / etaHat := by omega
  have hcomb : theta alpha etaHat + etaHat * (Q - 1) = etaHat * t + alpha := by
    rw [hQ1, mul_add]
    have hdiv := etaHat_mul_div_add_theta alpha etaHat
    omega
  calc
    theta alpha etaHat * nu2 Q t * (P - 1).choose (Q - 1) +
        etaHat * nu2 Q t * (Q - 1) * (P - 1).choose (Q - 1)
      = (P - 1).choose (Q - 1) * nu2 Q t * (theta alpha etaHat + etaHat * (Q - 1)) := by ring
    _ = (P - 1).choose (Q - 1) * nu2 Q t * (etaHat * t + alpha) := by rw [hcomb]

/-- Subpacket accounting identity for Strategy B:
`(P - 1).choose (Q - 1) * nu1 Q t * nu2 Q t * (etaHat * t + alpha) =`
`(P - 1).choose t * ((etaHat * t + alpha) * nu1 Q t * (P - t - 1).choose (Q - t - 1))`. -/
theorem strategyB_subpackets_identity {P Q t etaHat alpha : ℕ} (htQ : t + 1 ≤ Q) :
    (P - 1).choose (Q - 1) * nu1 Q t * nu2 Q t * (etaHat * t + alpha) =
      (P - 1).choose t *
        ((etaHat * t + alpha) * nu1 Q t * (P - t - 1).choose (Q - t - 1)) := by
  rw [nu2_eq_choose_t htQ]
  have hcomp := choose_mul_choose_complement (P := P) htQ
  calc
    (P - 1).choose (Q - 1) * nu1 Q t * (Q - 1).choose t * (etaHat * t + alpha)
      = ((P - 1).choose (Q - 1) * (Q - 1).choose t) * (nu1 Q t * (etaHat * t + alpha)) := by
          ring
    _ = ((P - 1).choose t * (P - t - 1).choose (Q - t - 1)) *
          (nu1 Q t * (etaHat * t + alpha)) := by rw [hcomp]
    _ = (P - 1).choose t *
          ((etaHat * t + alpha) * nu1 Q t * (P - t - 1).choose (Q - t - 1)) := by ring

/-- Real-valued subpacket identity expressing the missing fraction `1 - cacheRatio t P`:
`((P - 1).choose (Q - 1) * nu1 Q t * nu2 Q t * (etaHat * t + alpha) : ℝ) =`
`(1 - cacheRatio t P) * (P.choose t : ℝ) *`
`((etaHat * t + alpha) * nu1 Q t * (P - t - 1).choose (Q - t - 1) : ℝ)`. -/
theorem strategyB_subpackets_identity_real {P Q t etaHat alpha : ℕ}
    (hP : 1 ≤ P) (htP : t ≤ P) (htQ : t + 1 ≤ Q) :
    ((P - 1).choose (Q - 1) * nu1 Q t * nu2 Q t * (etaHat * t + alpha) : ℝ) =
      (1 - cacheRatio t P) * (P.choose t : ℝ) *
        (((etaHat * t + alpha) * nu1 Q t * (P - t - 1).choose (Q - t - 1) : ℕ) : ℝ) := by
  have hnat := strategyB_subpackets_identity (P := P) (Q := Q) (t := t)
    (etaHat := etaHat) (alpha := alpha) htQ
  have hreal :
      ((P - 1).choose (Q - 1) * nu1 Q t * nu2 Q t * (etaHat * t + alpha) : ℝ) =
        ((P - 1).choose t : ℝ) *
          (((etaHat * t + alpha) * nu1 Q t * (P - t - 1).choose (Q - t - 1) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rw [hreal]
  congr 1
  have hunc := card_uncachedMiniFiles_real hP htP ⟨0, hP⟩
  rw [card_uncachedMiniFiles] at hunc
  exact hunc

/-- Exact per-user uncached mini-file multiplicity: each pair `(u, Θ)` with `u ∈ ccUserSet`
and `Θ ∈ miniFiles P t \ cacheSet t u.1` is delivered by Strategy B exactly
`(etaHat * t + alpha) * nu1 Q t * (P - t - 1).choose (Q - t - 1)` times. -/
theorem strategyB_uncached_minifile_count {P Q t etaHat alpha : ℕ}
    (htQ : t + 2 ≤ Q) (hQP : Q ≤ P) (hpos : 0 < etaHat)
    (hQeq : Q = t + alpha / etaHat + 1) (eta : Fin P → ℕ) (hanti : Antitone eta)
    {u : User eta} (hu : u ∈ ccUserSet etaHat eta)
    {Θ : Finset (Fin P)} (hΘ : Θ ∈ miniFiles P t \ cacheSet t u.1) :
    ∑ r : Fin P,
      ∑ c : Fin (P - Q + 1),
        ∑ I ∈ strategyBI P Q (Fin.castLE (by omega) c),
          ∑ m : Fin etaHat, ∑ s : Fin (nu2 Q t), ∑ n : Fin (nu2 Q t),
            (if strategyBActive etaHat (theta alpha etaHat) eta r
                  (Fin.castLE (by omega) c) m = 1 ∧
                u ∈ strategyBSentUsers Q t etaHat (theta alpha etaHat) (nu1 Q t) eta r m s
                  (strategyBB r (Fin.castLE (by omega) c) I) n ∧
                strategyBTheta Q t (strategyBB r (Fin.castLE (by omega) c) I) n = Θ
              then 1 else 0) =
      (etaHat * t + alpha) * nu1 Q t * (P - t - 1).choose (Q - t - 1) := by
  have hQ2 : 2 ≤ Q := by omega
  have hQ1 : t + 1 ≤ Q := by omega
  rw [Finset.mem_sdiff, mem_miniFiles_iff, mem_cacheSet_iff] at hΘ
  rcases hΘ with ⟨hΘcard, hΘnot⟩
  have huΘ : u.1 ∉ Θ := fun h ↦ hΘnot ⟨hΘcard, h⟩
  have hu_prof : u ∈ ccProfileUsers etaHat eta u.1 :=
    (mem_ccProfileUsers_iff _ _ _ _).mpr ⟨rfl, (mem_ccUserSet_iff _ _ _).mp hu⟩
  have hΘsub_erase : Θ ⊆ Finset.univ.erase u.1 := fun x hx ↦
    Finset.mem_erase.mpr ⟨fun h ↦ huΘ (h ▸ hx), Finset.mem_univ x⟩
  have hself :
      ∑ c : Fin (P - Q + 1),
        ∑ I ∈ strategyBI P Q (Fin.castLE (by omega) c),
          ∑ m : Fin etaHat, ∑ s : Fin (nu2 Q t), ∑ n : Fin (nu2 Q t),
            (if strategyBActive etaHat (theta alpha etaHat) eta u.1
                  (Fin.castLE (by omega) c) m = 1 ∧
                u ∈ strategyBSentUsers Q t etaHat (theta alpha etaHat) (nu1 Q t) eta u.1 m s
                  (strategyBB u.1 (Fin.castLE (by omega) c) I) n ∧
                strategyBTheta Q t (strategyBB u.1 (Fin.castLE (by omega) c) I) n = Θ
              then 1 else 0) =
        theta alpha etaHat * nu1 Q t * (P - t - 1).choose (Q - t - 1) := by
    have hstep1 :
        ∑ c : Fin (P - Q + 1),
          ∑ I ∈ strategyBI P Q (Fin.castLE (by omega) c),
            ∑ m : Fin etaHat, ∑ s : Fin (nu2 Q t), ∑ n : Fin (nu2 Q t),
              (if strategyBActive etaHat (theta alpha etaHat) eta u.1
                    (Fin.castLE (by omega) c) m = 1 ∧
                  u ∈ strategyBSentUsers Q t etaHat (theta alpha etaHat) (nu1 Q t) eta u.1 m s
                    (strategyBB u.1 (Fin.castLE (by omega) c) I) n ∧
                  strategyBTheta Q t (strategyBB u.1 (Fin.castLE (by omega) c) I) n = Θ
                then 1 else 0) =
          ∑ c : Fin (P - Q + 1),
            ∑ I ∈ strategyBI P Q (Fin.castLE (by omega) c),
              (∑ m : Fin etaHat,
                if u ∈ strategyBERealUsers etaHat (theta alpha etaHat) eta u.1 m
                  then 1 else 0) *
              (∑ n : Fin (nu2 Q t),
                if strategyBTheta Q t (strategyBB u.1 (Fin.castLE (by omega) c) I) n = Θ then
                  ∑ s : Fin (nu2 Q t),
                    if strategyBKShift (nu1 Q t) (nu2 Q t) s n = true then 1 else 0
                else 0) := by
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun I hI ↦ ?_
      set B := strategyBB u.1 (Fin.castLE (by omega) c) I
      have hBcard : B.card = Q - 1 := card_strategyBB hQ2 hI
      have huB : u.1 ∉ B := strategyBB_not_mem_self u.1 _ I
      have heq_cond :
          ∀ (m : Fin etaHat) (s n : Fin (nu2 Q t)),
            (strategyBActive etaHat (theta alpha etaHat) eta u.1
                  (Fin.castLE (by omega) c) m = 1 ∧
                u ∈ strategyBSentUsers Q t etaHat (theta alpha etaHat) (nu1 Q t) eta u.1 m s
                  B n ∧
                strategyBTheta Q t B n = Θ) ↔
              (u ∈ strategyBERealUsers etaHat (theta alpha etaHat) eta u.1 m ∧
                strategyBKShift (nu1 Q t) (nu2 Q t) s n = true ∧
                strategyBTheta Q t B n = Θ) := by
        intro m s n
        constructor
        · rintro ⟨_, hsent, hth⟩
          rw [strategyBSentUsers_def, Finset.mem_union] at hsent
          rcases hsent with hreal | hcc
          · split_ifs at hreal with hsh
            · exact ⟨hreal, hsh, hth⟩
            · simp at hreal
          · rw [Finset.mem_biUnion] at hcc
            rcases hcc with ⟨p, hpC, hup⟩
            rw [mem_ccProfileUsers_iff] at hup
            exact False.elim (huB (hup.1 ▸ strategyBC_subset hBcard n hpC))
        · rintro ⟨hreal, hsh, hth⟩
          refine ⟨strategyBActive_eq_one_of_mem_realUsers _ hreal, ?_, hth⟩
          exact (mem_strategyBSentUsers_of_real huB hBcard hreal n).mpr hsh
      have hcongr2 :
          (∑ m : Fin etaHat, ∑ s : Fin (nu2 Q t), ∑ n : Fin (nu2 Q t),
            if strategyBActive etaHat (theta alpha etaHat) eta u.1
                  (Fin.castLE (by omega) c) m = 1 ∧
                u ∈ strategyBSentUsers Q t etaHat (theta alpha etaHat) (nu1 Q t) eta u.1 m s
                  B n ∧
                strategyBTheta Q t B n = Θ
              then 1 else 0) =
          (∑ m : Fin etaHat,
            if u ∈ strategyBERealUsers etaHat (theta alpha etaHat) eta u.1 m
              then 1 else 0) *
            (∑ n : Fin (nu2 Q t),
              if strategyBTheta Q t B n = Θ then
                ∑ s : Fin (nu2 Q t),
                  if strategyBKShift (nu1 Q t) (nu2 Q t) s n = true then 1 else 0
              else 0) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_comm]
        by_cases hm : u ∈ strategyBERealUsers etaHat (theta alpha etaHat) eta u.1 m
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h), one_mul]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          by_cases hth : strategyBTheta Q t B n = Θ
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hth h)]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            simp only [heq_cond m s n]
            simp only [hm, hth, true_and, and_true]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hth)]
            refine Finset.sum_eq_zero fun s _ ↦ ?_
            simp only [heq_cond m s n]
            simp only [hth, and_false, ite_false]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm), zero_mul]
          exact Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun s _ ↦ by
            simp only [heq_cond m s n, hm, false_and, ite_false]
      exact hcongr2
    rw [hstep1]
    have hstep2 :
        ∀ (c : Fin (P - Q + 1)) (I : Finset (Fin (P - 1))),
          I ∈ strategyBI P Q (Fin.castLE (by omega) c) →
          (∑ m : Fin etaHat,
            if u ∈ strategyBERealUsers etaHat (theta alpha etaHat) eta u.1 m then 1 else 0) *
          (∑ n : Fin (nu2 Q t),
            if strategyBTheta Q t (strategyBB u.1 (Fin.castLE (by omega) c) I) n = Θ then
              ∑ s : Fin (nu2 Q t),
                if strategyBKShift (nu1 Q t) (nu2 Q t) s n = true then 1 else 0
            else 0) =
          if Θ ⊆ strategyBB u.1 (Fin.castLE (by omega) c) I
            then theta alpha etaHat * nu1 Q t else 0 := by
      intro c I hI
      set B := strategyBB u.1 (Fin.castLE (by omega) c) I
      have hBcard : B.card = Q - 1 := card_strategyBB hQ2 hI
      have hm_sum :
          (∑ m : Fin etaHat,
            if u ∈ strategyBERealUsers etaHat (theta alpha etaHat) eta u.1 m then 1 else 0) =
            theta alpha etaHat := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        exact strategyBE_user_count (theta_le hpos) eta u.1 hu_prof
      rw [hm_sum]
      have hn_congr :
          (∑ n : Fin (nu2 Q t),
            if strategyBTheta Q t B n = Θ then
              ∑ s : Fin (nu2 Q t),
                if strategyBKShift (nu1 Q t) (nu2 Q t) s n = true then 1 else 0
            else 0) =
          ∑ n : Fin (nu2 Q t), if strategyBTheta Q t B n = Θ then nu1 Q t else 0 := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        split_ifs
        · rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          exact card_filter_strategyBKShift_s (nu1_le_nu2 htQ) n
        · rfl
      rw [hn_congr]
      by_cases hΘB : Θ ⊆ B
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hΘB h)]
        have hmemC : B \ Θ ∈ B.powersetCard (Q - 1 - t) := by
          rw [Finset.mem_powersetCard]
          refine ⟨Finset.sdiff_subset, ?_⟩
          rw [Finset.card_sdiff_of_subset hΘB, hBcard, hΘcard]
        rcases exists_strategyBC_eq hBcard hmemC with ⟨n₀, hn₀, huniq⟩
        have hiff_n : ∀ n : Fin (nu2 Q t), strategyBTheta Q t B n = Θ ↔ n = n₀ := by
          intro n
          constructor
          · intro hth
            apply huniq
            rw [strategyBTheta_def] at hth
            have h1 := strategyBC_subset hBcard n
            calc
              strategyBC Q t B n = B \ (B \ strategyBC Q t B n) :=
                (Finset.sdiff_sdiff_eq_self h1).symm
              _ = B \ Θ := by rw [hth]
          · rintro rfl
            rw [strategyBTheta_def, hn₀]
            exact Finset.sdiff_sdiff_eq_self hΘB
        simp only [hiff_n, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hΘB)]
        have hzero :
            ∀ n : Fin (nu2 Q t), strategyBTheta Q t B n ≠ Θ := by
          intro n hth
          apply hΘB
          rw [← hth, strategyBTheta_def]
          exact Finset.sdiff_subset
        simp [hzero]
    have hsum1 :
        ∑ c : Fin (P - Q + 1),
          ∑ I ∈ strategyBI P Q (Fin.castLE (by omega) c),
            (∑ m : Fin etaHat,
              if u ∈ strategyBERealUsers etaHat (theta alpha etaHat) eta u.1 m then 1 else 0) *
            (∑ n : Fin (nu2 Q t),
              if strategyBTheta Q t (strategyBB u.1 (Fin.castLE (by omega) c) I) n = Θ then
                ∑ s : Fin (nu2 Q t),
                  if strategyBKShift (nu1 Q t) (nu2 Q t) s n = true then 1 else 0
              else 0) =
          ∑ c : Fin (P - Q + 1),
            ∑ I ∈ strategyBI P Q (Fin.castLE (by omega) c),
              (if Θ ⊆ strategyBB u.1 (Fin.castLE (by omega) c) I
                then theta alpha etaHat * nu1 Q t else 0) :=
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun I hI ↦ hstep2 c I hI
    rw [hsum1, sum_strategyBB_eq hQ2 hQP u.1
      (fun B ↦ if Θ ⊆ B then theta alpha etaHat * nu1 Q t else 0),
      ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have hflt_card :
        ((Finset.univ.erase u.1).powersetCard (Q - 1) |>.filter (Θ ⊆ ·)).card =
          (P - t - 1).choose (Q - t - 1) := by
      let T : Finset (Finset (Fin P)) :=
        ((Finset.univ.erase u.1) \ Θ).powersetCard (Q - t - 1)
      have hTcard : T.card = (P - t - 1).choose (Q - t - 1) := by
        rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hΘsub_erase,
          Finset.card_erase_of_mem (Finset.mem_univ u.1), Finset.card_fin, hΘcard]
        congr 1
        omega
      have himg :
          ((Finset.univ.erase u.1).powersetCard (Q - 1) |>.filter (Θ ⊆ ·)).image
              (fun B ↦ B \ Θ) = T := by
        ext A
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_powersetCard, T]
        constructor
        · rintro ⟨B, ⟨⟨hBsub, hBcard⟩, hΘB⟩, rfl⟩
          refine ⟨Finset.sdiff_subset_sdiff hBsub Finset.Subset.rfl, ?_⟩
          rw [Finset.card_sdiff_of_subset hΘB, hBcard, hΘcard]
          omega
        · rintro ⟨hAsub, hAcard⟩
          have hdisj : Disjoint Θ A := Finset.disjoint_left.mpr fun x hxΘ hxA ↦
            (Finset.mem_sdiff.mp (hAsub hxA)).2 hxΘ
          refine ⟨A ∪ Θ, ⟨⟨?_, ?_⟩, Finset.subset_union_right⟩, ?_⟩
          · exact Finset.union_subset (hAsub.trans Finset.sdiff_subset) hΘsub_erase
          · rw [Finset.card_union_of_disjoint hdisj.symm, hAcard, hΘcard]
            omega
          · exact Finset.union_sdiff_cancel_right hdisj.symm
      have hinj :
          (↑((Finset.univ.erase u.1).powersetCard (Q - 1) |>.filter (Θ ⊆ ·)) :
            Set (Finset (Fin P))).InjOn (fun B ↦ B \ Θ) := by
        intro B₁ hB₁ B₂ hB₂ hEq
        rw [Finset.mem_coe, Finset.mem_filter] at hB₁ hB₂
        dsimp only at hEq
        rw [← Finset.sdiff_union_of_subset hB₁.2, ← Finset.sdiff_union_of_subset hB₂.2, hEq]
      rw [← hTcard, ← himg, Finset.card_image_of_injOn hinj]
    rw [hflt_card]
    ring
  have hother :
      ∑ r ∈ Finset.univ.erase u.1,
        ∑ c : Fin (P - Q + 1),
          ∑ I ∈ strategyBI P Q (Fin.castLE (by omega) c),
            ∑ m : Fin etaHat, ∑ s : Fin (nu2 Q t), ∑ n : Fin (nu2 Q t),
              (if strategyBActive etaHat (theta alpha etaHat) eta r
                    (Fin.castLE (by omega) c) m = 1 ∧
                  u ∈ strategyBSentUsers Q t etaHat (theta alpha etaHat) (nu1 Q t) eta r m s
                    (strategyBB r (Fin.castLE (by omega) c) I) n ∧
                  strategyBTheta Q t (strategyBB r (Fin.castLE (by omega) c) I) n = Θ
                then 1 else 0) =
        etaHat * (Q - 1) * nu1 Q t * (P - t - 1).choose (Q - t - 1) := by
    have hr_term :
        ∀ r ∈ Finset.univ.erase u.1,
          (∑ c : Fin (P - Q + 1),
            ∑ I ∈ strategyBI P Q (Fin.castLE (by omega) c),
              ∑ m : Fin etaHat, ∑ s : Fin (nu2 Q t), ∑ n : Fin (nu2 Q t),
                if strategyBActive etaHat (theta alpha etaHat) eta r
                      (Fin.castLE (by omega) c) m = 1 ∧
                    u ∈ strategyBSentUsers Q t etaHat (theta alpha etaHat) (nu1 Q t) eta r m s
                      (strategyBB r (Fin.castLE (by omega) c) I) n ∧
                    strategyBTheta Q t (strategyBB r (Fin.castLE (by omega) c) I) n = Θ
                  then 1 else 0) =
            if r ∈ Finset.univ \ insert u.1 Θ
              then etaHat * nu2 Q t * (P - t - 2).choose (Q - t - 2) else 0 := by
      intro r hr
      have hne : u.1 ≠ r := (Finset.mem_erase.mp hr).1.symm
      have hstep1 :
          (∑ c : Fin (P - Q + 1),
            ∑ I ∈ strategyBI P Q (Fin.castLE (by omega) c),
              ∑ m : Fin etaHat, ∑ s : Fin (nu2 Q t), ∑ n : Fin (nu2 Q t),
                if strategyBActive etaHat (theta alpha etaHat) eta r
                      (Fin.castLE (by omega) c) m = 1 ∧
                    u ∈ strategyBSentUsers Q t etaHat (theta alpha etaHat) (nu1 Q t) eta r m s
                      (strategyBB r (Fin.castLE (by omega) c) I) n ∧
                    strategyBTheta Q t (strategyBB r (Fin.castLE (by omega) c) I) n = Θ
                  then 1 else 0) =
            ∑ c : Fin (P - Q + 1),
              ∑ I ∈ strategyBI P Q (Fin.castLE (by omega) c),
                if insert u.1 Θ ⊆ strategyBB r (Fin.castLE (by omega) c) I
                  then etaHat * nu2 Q t else 0 := by
        refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun I hI ↦ ?_
        set B := strategyBB r (Fin.castLE (by omega) c) I
        have hBcard : B.card = Q - 1 := card_strategyBB hQ2 hI
        have hiff_inner :
            ∀ (m : Fin etaHat) (s n : Fin (nu2 Q t)),
              (strategyBActive etaHat (theta alpha etaHat) eta r
                    (Fin.castLE (by omega) c) m = 1 ∧
                  u ∈ strategyBSentUsers Q t etaHat (theta alpha etaHat) (nu1 Q t) eta r m s
                    B n ∧
                  strategyBTheta Q t B n = Θ) ↔
                (u.1 ∈ strategyBC Q t B n ∧ strategyBTheta Q t B n = Θ) := by
          intro m s n
          constructor
          · rintro ⟨_, hsent, hth⟩
            rw [strategyBSentUsers_def, Finset.mem_union] at hsent
            rcases hsent with hreal | hcc
            · split_ifs at hreal
              · exact False.elim (hne (strategyBERealUsers_fst_eq hreal))
              · simp at hreal
            · rw [Finset.mem_biUnion] at hcc
              rcases hcc with ⟨p, hpC, hup⟩
              rw [mem_ccProfileUsers_iff] at hup
              exact ⟨hup.1 ▸ hpC, hth⟩
          · rintro ⟨huC, hth⟩
            have huB : u.1 ∈ B := strategyBC_subset hBcard n huC
            refine ⟨strategyBActive_eq_one_of_mem_strategyBB hanti hI m hu huB, ?_, hth⟩
            exact (mem_strategyBSentUsers_of_cc (strategyBB_not_mem_self r _ I) hu huB n).mpr
              huC
        have hsum_ms :
            (∑ m : Fin etaHat, ∑ s : Fin (nu2 Q t), ∑ n : Fin (nu2 Q t),
              if strategyBActive etaHat (theta alpha etaHat) eta r
                    (Fin.castLE (by omega) c) m = 1 ∧
                  u ∈ strategyBSentUsers Q t etaHat (theta alpha etaHat) (nu1 Q t) eta r m s
                    B n ∧
                  strategyBTheta Q t B n = Θ
                then 1 else 0) =
              (etaHat * nu2 Q t) *
                ∑ n : Fin (nu2 Q t),
                  if u.1 ∈ strategyBC Q t B n ∧ strategyBTheta Q t B n = Θ then 1 else 0 := by
          have h1 :
              (∑ m : Fin etaHat, ∑ s : Fin (nu2 Q t), ∑ n : Fin (nu2 Q t),
                if strategyBActive etaHat (theta alpha etaHat) eta r
                      (Fin.castLE (by omega) c) m = 1 ∧
                    u ∈ strategyBSentUsers Q t etaHat (theta alpha etaHat) (nu1 Q t) eta r m s
                      B n ∧
                    strategyBTheta Q t B n = Θ
                  then 1 else 0) =
              ∑ _m : Fin etaHat, ∑ _s : Fin (nu2 Q t), ∑ n : Fin (nu2 Q t),
                if u.1 ∈ strategyBC Q t B n ∧ strategyBTheta Q t B n = Θ then 1 else 0 :=
            Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun s _ ↦
              Finset.sum_congr rfl fun n _ ↦ by simp only [hiff_inner m s n]
          rw [h1]
          simp [mul_assoc]
        rw [hsum_ms]
        by_cases hsub : insert u.1 Θ ⊆ B
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsub h)]
          have huB : u.1 ∈ B := hsub (Finset.mem_insert_self u.1 Θ)
          have hΘB : Θ ⊆ B := Finset.Subset.trans (Finset.subset_insert u.1 Θ) hsub
          have hmemC : B \ Θ ∈ B.powersetCard (Q - 1 - t) := by
            rw [Finset.mem_powersetCard]
            refine ⟨Finset.sdiff_subset, ?_⟩
            rw [Finset.card_sdiff_of_subset hΘB, hBcard, hΘcard]
          rcases exists_strategyBC_eq hBcard hmemC with ⟨n₀, hn₀, huniq⟩
          have hiff_n : ∀ n : Fin (nu2 Q t),
              (u.1 ∈ strategyBC Q t B n ∧ strategyBTheta Q t B n = Θ) ↔ n = n₀ := by
            intro n
            constructor
            · rintro ⟨_, hth⟩
              apply huniq
              rw [strategyBTheta_def] at hth
              have h1 := strategyBC_subset hBcard n
              calc
                strategyBC Q t B n = B \ (B \ strategyBC Q t B n) :=
                  (Finset.sdiff_sdiff_eq_self h1).symm
                _ = B \ Θ := by rw [hth]
            · rintro rfl
              refine ⟨?_, ?_⟩
              · rw [hn₀]
                exact Finset.mem_sdiff.mpr ⟨huB, huΘ⟩
              · rw [strategyBTheta_def, hn₀]
                exact Finset.sdiff_sdiff_eq_self hΘB
          simp [hiff_n]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hsub)]
          have hzero : ∀ n : Fin (nu2 Q t),
              ¬ (u.1 ∈ strategyBC Q t B n ∧ strategyBTheta Q t B n = Θ) := by
            rintro n ⟨huC, hth⟩
            apply hsub
            refine Finset.insert_subset_iff.mpr ⟨strategyBC_subset hBcard n huC, ?_⟩
            rw [← hth, strategyBTheta_def]
            exact Finset.sdiff_subset
          simp [hzero]
      rw [hstep1, sum_strategyBB_eq hQ2 hQP r
        (fun B ↦ if insert u.1 Θ ⊆ B then etaHat * nu2 Q t else 0)]
      by_cases hr_not : r ∈ Finset.univ \ insert u.1 Θ
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr_not h), ← Finset.sum_filter,
          Finset.sum_const, smul_eq_mul]
        have hr_ins : r ∉ insert u.1 Θ := (Finset.mem_sdiff.mp hr_not).2
        have hsub_er : insert u.1 Θ ⊆ Finset.univ.erase r := fun x hx ↦
          Finset.mem_erase.mpr ⟨fun h ↦ hr_ins (h ▸ hx), Finset.mem_univ x⟩
        have hins_card : (insert u.1 Θ).card = t + 1 := by
          rw [Finset.card_insert_of_notMem huΘ, hΘcard]
        have hflt_card :
            ((Finset.univ.erase r).powersetCard (Q - 1) |>.filter (insert u.1 Θ ⊆ ·)).card =
              (P - t - 2).choose (Q - t - 2) := by
          let T : Finset (Finset (Fin P)) :=
            ((Finset.univ.erase r) \ insert u.1 Θ).powersetCard (Q - t - 2)
          have hTcard : T.card = (P - t - 2).choose (Q - t - 2) := by
            rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hsub_er,
              Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_fin, hins_card]
            congr 1
            omega
          have himg :
              ((Finset.univ.erase r).powersetCard (Q - 1) |>.filter
                  (insert u.1 Θ ⊆ ·)).image (fun B ↦ B \ insert u.1 Θ) = T := by
            ext A
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_powersetCard, T]
            constructor
            · rintro ⟨B, ⟨⟨hBsub, hBcard⟩, hinsB⟩, rfl⟩
              refine ⟨Finset.sdiff_subset_sdiff hBsub Finset.Subset.rfl, ?_⟩
              rw [Finset.card_sdiff_of_subset hinsB, hBcard, hins_card]
              omega
            · rintro ⟨hAsub, hAcard⟩
              have hdisj : Disjoint (insert u.1 Θ) A :=
                Finset.disjoint_left.mpr fun x hx1 hxA ↦
                  (Finset.mem_sdiff.mp (hAsub hxA)).2 hx1
              refine ⟨A ∪ insert u.1 Θ, ⟨⟨?_, ?_⟩, Finset.subset_union_right⟩, ?_⟩
              · exact Finset.union_subset (hAsub.trans Finset.sdiff_subset) hsub_er
              · rw [Finset.card_union_of_disjoint hdisj.symm, hAcard, hins_card]
                omega
              · exact Finset.union_sdiff_cancel_right hdisj.symm
          have hinj :
              (↑((Finset.univ.erase r).powersetCard (Q - 1) |>.filter
                  (insert u.1 Θ ⊆ ·)) :
                Set (Finset (Fin P))).InjOn (fun B ↦ B \ insert u.1 Θ) := by
            intro B₁ hB₁ B₂ hB₂ hEq
            rw [Finset.mem_coe, Finset.mem_filter] at hB₁ hB₂
            dsimp only at hEq
            rw [← Finset.sdiff_union_of_subset hB₁.2,
              ← Finset.sdiff_union_of_subset hB₂.2, hEq]
          rw [← hTcard, ← himg, Finset.card_image_of_injOn hinj]
        rw [hflt_card]
        ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr_not)]
        have hr_in : r ∈ insert u.1 Θ := by
          by_contra hnot
          exact hr_not (Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hnot⟩)
        exact Finset.sum_eq_zero fun B hBmem ↦ by
          rw [Finset.mem_powersetCard] at hBmem
          have hnot_sub : ¬ insert u.1 Θ ⊆ B := fun hsub ↦
            (Finset.mem_erase.mp (hBmem.1 (hsub hr_in))).1 rfl
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_sub)]
    rw [Finset.sum_congr rfl hr_term, ← Finset.sum_filter]
    have hflt_r :
        (Finset.univ.erase u.1).filter (fun r ↦ r ∈ Finset.univ \ insert u.1 Θ) =
          Finset.univ \ insert u.1 Θ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and,
        Finset.mem_sdiff, Finset.mem_insert, not_or]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩
    rw [hflt_r, Finset.sum_const, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_fin, Finset.card_insert_of_notMem huΘ, hΘcard, smul_eq_mul]
    have hPsub : P - (t + 1) = P - t - 1 := by omega
    rw [hPsub]
    have habs : (P - t - 1) * (P - t - 2).choose (Q - t - 2) =
        (Q - t - 1) * (P - t - 1).choose (Q - t - 1) := by
      have h := mul_choose_eq (P := P - t - 1) (Q := Q - t - 1) (by omega) (by omega)
      have h1 : P - t - 1 - 1 = P - t - 2 := by omega
      have h2 : Q - t - 1 - 1 = Q - t - 2 := by omega
      rwa [h1, h2] at h
    have hnu := mul_nu1_eq_mul_nu2 htQ
    calc
      (P - t - 1) * (etaHat * nu2 Q t * (P - t - 2).choose (Q - t - 2))
        = etaHat * nu2 Q t * ((P - t - 1) * (P - t - 2).choose (Q - t - 2)) := by ring
      _ = etaHat * nu2 Q t * ((Q - t - 1) * (P - t - 1).choose (Q - t - 1)) := by rw [habs]
      _ = etaHat * ((Q - t - 1) * nu2 Q t) * (P - t - 1).choose (Q - t - 1) := by ring
      _ = etaHat * ((Q - 1) * nu1 Q t) * (P - t - 1).choose (Q - t - 1) := by rw [hnu]
      _ = etaHat * (Q - 1) * nu1 Q t * (P - t - 1).choose (Q - t - 1) := by ring
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin P))
    (fun r ↦ ∑ c : Fin (P - Q + 1),
      ∑ I ∈ strategyBI P Q (Fin.castLE (by omega) c),
        ∑ m : Fin etaHat, ∑ s : Fin (nu2 Q t), ∑ n : Fin (nu2 Q t),
          if strategyBActive etaHat (theta alpha etaHat) eta r
                (Fin.castLE (by omega) c) m = 1 ∧
              u ∈ strategyBSentUsers Q t etaHat (theta alpha etaHat) (nu1 Q t) eta r m s
                (strategyBB r (Fin.castLE (by omega) c) I) n ∧
              strategyBTheta Q t (strategyBB r (Fin.castLE (by omega) c) I) n = Θ
            then 1 else 0)
    (Finset.mem_univ u.1)
  rw [← hsplit, hself, hother]
  have hQ1' : Q - 1 = t + alpha / etaHat := by omega
  have hcomb : theta alpha etaHat + etaHat * (Q - 1) = etaHat * t + alpha := by
    rw [hQ1', mul_add]
    have hdiv := etaHat_mul_div_add_theta alpha etaHat
    omega
  calc
    theta alpha etaHat * nu1 Q t * (P - t - 1).choose (Q - t - 1) +
        etaHat * (Q - 1) * nu1 Q t * (P - t - 1).choose (Q - t - 1)
      = (theta alpha etaHat + etaHat * (Q - 1)) * nu1 Q t *
          (P - t - 1).choose (Q - t - 1) := by ring
    _ = (etaHat * t + alpha) * nu1 Q t * (P - t - 1).choose (Q - t - 1) := by rw [hcomb]

end StrategyBCounting

end

end Papers.arxiv_2304_11623
