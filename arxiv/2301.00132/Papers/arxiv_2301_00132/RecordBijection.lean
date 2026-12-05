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

public import Papers.arxiv_2301_00132.RecordBijectionDefs

/-!
# Explicit Record-Space Bijection `omegaREquiv` ($\Omega_r \simeq \tilde{\Omega}_r$)

Constructs finite approximating configurations `approxConfig`, stabilizes them to `omegaRInv`,
proves both inverse identities, and bundles the bijection `omegaREquiv`.
-/

@[expose] public section

namespace Papers.arxiv_2301_00132

private lemma sum_seatDecomp_range_eq_seatMult {k n s : ℕ} {η : BBSConfig} (hk : 1 ≤ k)
    (hs : seatSlotPos k n η = (s : ℕ∞)) :
    ∑ i ∈ Finset.range n, seatDecomp k η i = seatMult k .up η s := by
  induction n generalizing s with
  | zero =>
    have hs0 : s = 0 := ENat.natCast_inj.mp (hs.symm.trans (seatSlotPos_zero_right k η))
    subst hs0; simp
  | succ n ih =>
    have hle := (seatSlotPos_mono k (Nat.le_succ n) η).trans_eq hs
    obtain ⟨s₀, hs₀⟩ := ENat.ne_top_iff_exists.mp (lt_of_le_of_lt hle (ENat.natCast_lt_top s)).ne
    have hmono := seatMult_seatSlotPos_mono hk .up hs₀.symm hs
    rw [Finset.sum_range_succ, ih hs₀.symm, seatDecomp_eq_seatMult_sub hk .up hs₀.symm hs]
    omega

private lemma sum_count_finset_le_length (L : List ℤ) (S : Finset ℤ) :
    ∑ x ∈ S, L.count x ≤ L.length := by
  classical
  induction L with
  | nil => simp
  | cons a tl ih =>
    have hstep : ∀ x : ℤ, (a :: tl).count x = tl.count x + if x = a then 1 else 0 := fun x ↦ by
      by_cases h : x = a
      · subst h; simp
      · simp [h, Ne.symm h]
    have hsum_ite : (∑ x ∈ S, if x = a then 1 else 0) ≤ 1 := by
      simp only [Finset.sum_ite_eq']; split_ifs <;> omega
    calc ∑ x ∈ S, (a :: tl).count x
        = (∑ x ∈ S, tl.count x) + ∑ x ∈ S, if x = a then 1 else 0 := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ ↦ hstep x
      _ ≤ tl.length + 1 := add_le_add ih hsum_ite
      _ = (a :: tl).length := rfl

private lemma kkrSeq_eq_rcAt_of_record {η : BBSConfig} {ζ : TildeOmegaR} {M X : ℕ}
    (hrec : isRecord η (X + 1) = true)
    (hsum : ∑ y ∈ Finset.Icc 1 X, (isRecord η y).toNat = M)
    (hzeta : ∀ k, 1 ≤ k → ∀ i ≤ reconN ζ M k, seatDecomp k η i = ζ.zeta k i)
    (hzero : ∀ k, maxActiveSize ζ M < k → ∀ i ≤ M, seatDecomp k η i = 0) :
    X = reconN ζ M 0 ∧ η (X + 1) = false ∧ kkrSeq η X = rcAt ζ M ∧
      ∀ k, seatSlotPos k (reconN ζ M k + 1) η = ((X + 1 : ℕ) : ℕ∞) := by
  have hη_false : η (X + 1) = false := by
    have hr := hrec; rw [isRecord_succ] at hr
    cases h : η (X + 1) <;> simp [h] at hr; rfl
  have hno_seat : ∀ l σ, isSeat l σ η (X + 1) = false := fun l σ ↦ by
    cases hs : isSeat l σ η (X + 1) <;>
      [rfl; exact absurd ((not_isRecord_of_isSeat hs).symm.trans hrec) Bool.false_ne_true]
  have hsc_succ : ∀ l σ, seatCount l σ η (X + 1) = seatCount l σ η X := fun l σ ↦ by
    rw [seatCount_succ, hno_seat, Bool.toNat_false, add_zero]
  have hbal : ∀ l, seatCount l .up η X = seatCount l .down η X := fun l ↦ by
    rw [← hsc_succ l .up, ← hsc_succ l .down, seatCount_up_eq_down_of_isRecord l hrec]
  have hslot_at : ∀ k, seatSlotPos k (effectivePos k η X + 1) η = ((X + 1 : ℕ) : ℕ∞) := fun k ↦ by
    have hξ1 : effectivePos k η (X + 1) = effectivePos k η X + 1 := by
      rw [effectivePos_succ, Finset.sum_eq_zero (fun l _ ↦ by rw [hno_seat, hno_seat]; rfl)]
      omega
    refine le_antisymm ((effectivePos_eq_iff_seatSlotPos.mp hξ1).1) ?_
    by_contra hlt; have hlt' := not_le.mp hlt
    obtain ⟨z, hz⟩ := ENat.ne_top_iff_exists.mp (lt_trans hlt' (ENat.natCast_lt_top _)).ne
    rw [← hz, ENat.natCast_lt_natCast] at hlt'
    have hz_eq := effectivePos_seatSlotPos hz.symm
    have hmono := effectivePos_mono_pos k η (by omega : z ≤ X)
    omega
  set K := maxActiveSize ζ M
  have hsc_gt : ∀ l, K < l → seatCount l .up η X = 0 := fun l hl ↦ by
    suffices ∀ d m, X + 1 - d ≤ m → K < m → seatCount m .up η X = 0 from
      this (X + 1) l (by omega) hl
    intro d; induction d with
    | zero =>
      intro m hm _; rw [Nat.sub_zero] at hm
      exact seatCount_eq_zero_of_gt .up η hm
    | succ d ih =>
      intro m hm hKm
      by_cases hprev : X + 1 - d ≤ m
      · exact ih m hprev hKm
      · have hX_le : m ≤ X := by omega
        have hsc_above : ∀ j ∈ Finset.Icc (m + 1) X, seatCount j .up η X = 0 := fun j hj ↦
          ih j (by have := (Finset.mem_Icc.mp hj).1; omega)
            (by have := (Finset.mem_Icc.mp hj).1; omega)
        have hξ : effectivePos m η X = M := by
          rw [effectivePos_eq_sum_gt_add_record m η le_rfl, hsum,
            Finset.sum_eq_zero (fun j hj ↦ by rw [← hbal j, hsc_above j hj]; rfl), zero_add]
        have hm_eq := sum_seatDecomp_range_eq_seatMult (by omega : 1 ≤ m) (hslot_at m)
        rw [hξ, seatMult_of_pos (by omega), hsc_succ, hsc_succ,
          ih (m + 1) (by omega) (by omega), Nat.sub_zero,
          Finset.sum_eq_zero (fun i hi ↦ hzero m hKm i (by rw [Finset.mem_range] at hi; omega))]
          at hm_eq
        exact hm_eq.symm
  have hmain : ∀ k, effectivePos k η X = reconN ζ M k ∧
      ∀ l, k + 1 ≤ l → seatCount l .up η X = reconCol ζ M (l - 1) := by
    suffices ∀ d, effectivePos (K - d) η X = reconN ζ M (K - d) ∧
        ∀ l, (K - d) + 1 ≤ l → seatCount l .up η X = reconCol ζ M (l - 1) by
      intro k; by_cases hkK : K ≤ k
      · refine ⟨?_, fun l hl ↦ by
          rw [hsc_gt l (by omega), reconCol_of_ge ζ (by omega : K ≤ l - 1)]⟩
        rw [reconN_of_ge ζ hkK, effectivePos_eq_sum_gt_add_record k η (le_max_left X k), hsum,
          Finset.sum_eq_zero (fun l hl ↦ by
            have h1 : K < l := by have := (Finset.mem_Icc.mp hl).1; omega
            rw [← hbal l, hsc_gt l h1]; rfl), zero_add]
      · have h := this (K - k)
        rwa [show K - (K - k) = k by omega] at h
    intro d; induction d with
    | zero =>
      rw [Nat.sub_zero, reconN_of_ge ζ le_rfl]
      refine ⟨?_, fun l hl ↦ by rw [hsc_gt l hl, reconCol_of_ge ζ (by omega)]⟩
      rw [effectivePos_eq_sum_gt_add_record K η (le_max_left X K), hsum,
        Finset.sum_eq_zero (fun l hl ↦ by
          have h1 : K < l := (Finset.mem_Icc.mp hl).1
          rw [← hbal l, hsc_gt l h1]; rfl), zero_add]
    | succ d ih =>
      by_cases hdK : d < K
      · set k := K - d
        have hk1 : 1 ≤ k := by omega
        have hk_sub : K - (d + 1) = k - 1 := by omega
        rw [hk_sub]
        obtain ⟨hξ_k, hsc_k⟩ := ih
        obtain ⟨hc_pred, hn_pred⟩ := reconCol_and_reconN_pred ζ M hk1
        have hm := sum_seatDecomp_range_eq_seatMult hk1 (hslot_at k)
        rw [hξ_k, seatMult_of_pos hk1, hsc_succ, hsc_succ,
          hsc_k (k + 1) le_rfl, show k + 1 - 1 = k by omega] at hm
        have hsum_eq : ∑ i ∈ Finset.range (reconN ζ M k + 1), seatDecomp k η i =
            ∑ i ∈ Finset.range (reconN ζ M k + 1), ζ.zeta k i :=
          Finset.sum_congr rfl fun i hi ↦ hzeta k hk1 i (by rw [Finset.mem_range] at hi; omega)
        have hsc_self : seatCount k .up η X = reconCol ζ M (k - 1) := by
          have hle_anti := seatCount_antitone hk1 (Nat.le_succ k) .up η X
          rw [hsc_k (k + 1) le_rfl, show k + 1 - 1 = k by omega] at hle_anti
          omega
        have hall_l : ∀ l, k - 1 + 1 ≤ l → seatCount l .up η X = reconCol ζ M (l - 1) := by
          intro l hl; rcases eq_or_lt_of_le (show k ≤ l by omega) with rfl | hlt
          · exact hsc_self
          · exact hsc_k l hlt
        have hξ_pred : effectivePos (k - 1) η X = reconN ζ M (k - 1) := by
          have h1 := effectivePos_eq_sum_gt_add_record (k - 1) η (le_max_left X k)
          have h2 := effectivePos_eq_sum_gt_add_record k η (le_max_left X k)
          have hsplit : Finset.Icc (k - 1 + 1) (max X k) =
              insert k (Finset.Icc (k + 1) (max X k)) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnotmem : k ∉ Finset.Icc (k + 1) (max X k) := by simp
          rw [hsplit, Finset.sum_insert hnotmem, ← hbal k, hsc_self] at h1
          omega
        exact ⟨hξ_pred, hall_l⟩
      · rw [show K - (d + 1) = 0 by omega]; rw [show K - d = 0 by omega] at ih; exact ih
  have hX_eq : X = reconN ζ M 0 := by
    have h0 := (hmain 0).1; rwa [effectivePos_zero_seat] at h0
  have hslot_all : ∀ k, seatSlotPos k (reconN ζ M k + 1) η = ((X + 1 : ℕ) : ℕ∞) := fun k ↦ by
    rw [← (hmain k).1]; exact hslot_at k
  refine ⟨hX_eq, hη_false, ?_, hslot_all⟩
  have hshape : (kkrSeq η X).shape = (rcAt ζ M).shape := by
    have hcol : ∀ c, (kkrSeq η X).shape.colLen c = (rcAt ζ M).shape.colLen c := fun c ↦ by
      have hc1 : 1 ≤ c + 1 := by omega
      rw [show c = (c + 1) - 1 by omega, colLen_shape_kkrSeq η X hc1,
        (hmain 0).2 (c + 1) hc1, colLen_shape_rcAt]
    ext ⟨r, c⟩
    simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen, hcol c]
  refine RiggedConfig.ext hshape fun k ↦ ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · set L₁ := (kkrSeq η X).riggings k
    set L₂ := (rcAt ζ M).riggings k
    have hlen : L₁.length = L₂.length := by
      rw [(kkrSeq η X).length_riggings_all k, (rcAt ζ M).length_riggings_all k, hshape]
    have hseq_succ : kkrSeq η (X + 1) = kkrSeq η X := kkrSeq_eq_of_eta_eq_false hη_false
    set S : Finset ℤ := (Finset.range (reconN ζ M k + 1)).image fun i : ℕ ↦ (i : ℤ) - (k : ℤ)
    have hinj : Function.Injective (fun i : ℕ ↦ (i : ℤ) - (k : ℤ)) := fun i₁ i₂ h ↦ by
      dsimp only at h; omega
    have hcnt_on : ∀ i ≤ reconN ζ M k,
        L₁.count ((i : ℤ) - (k : ℤ)) = L₂.count ((i : ℤ) - (k : ℤ)) := fun i hi ↦ by
      have hs_le : seatSlotPos k (i + 1) η ≤ ((X + 1 : ℕ) : ℕ∞) :=
        (seatSlotPos_mono k (by omega : i + 1 ≤ reconN ζ M k + 1) η).trans_eq (hslot_all k)
      have hc₁ := count_riggings_kkrSeq_eq_seatDecomp η hk i (X + 1) hs_le
      rw [hseq_succ] at hc₁
      rw [hc₁, hzeta k hk i hi, count_riggings_rcAt ζ M hk i, ite_eq_left hi]
    have hsum_S : ∑ z ∈ S, L₁.count z = L₁.length := by
      rw [Finset.sum_image (fun a _ b _ h ↦ hinj h), hlen]
      dsimp only [L₂]
      rw [(rcAt_def ζ M).2 k, ite_eq_right (by omega : k ≠ 0), length_riggingsFromCounts]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [hcnt_on i (by omega), count_riggings_rcAt ζ M hk i, ite_eq_left (by omega)]
    refine eq_of_pairwise_le_of_forall_count_eq
      ((kkrSeq η X).pairwise_le k) ((rcAt ζ M).pairwise_le k) fun z ↦ ?_
    by_cases hzS : z ∈ S
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hzS
      exact hcnt_on i (by rw [Finset.mem_range] at hi; omega)
    · have h0₁ : L₁.count z = 0 := by
        have hle := sum_count_finset_le_length L₁ (insert z S)
        rw [Finset.sum_insert hzS, hsum_S] at hle; omega
      have h0₂ : L₂.count z = 0 := by
        refine List.count_eq_zero.mpr fun hmem ↦ hzS ?_
        dsimp only [L₂] at hmem
        rw [(rcAt_def ζ M).2 k, ite_eq_right (by omega : k ≠ 0),
          mem_riggingsFromCounts_iff] at hmem
        obtain ⟨i, hi, _, rfl⟩ := hmem
        exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
      rw [h0₁, h0₂]

/-- Finite-ball KKR inverse approximation `approxConfig ζ M` at record horizon `M`. -/
noncomputable def approxConfig (ζ : TildeOmegaR) (M : ℕ) : BBSConfig :=
  (kkrInv (rcAt ζ M)).1

theorem approxConfig_def (ζ : TildeOmegaR) (M : ℕ) :
    approxConfig ζ M = (kkrInv (rcAt ζ M)).1 := rfl

private lemma approxConfig_spec (ζ : TildeOmegaR) (M : ℕ) :
    let ηₘ := approxConfig ζ M
    let X := reconN ζ M 0
    ηₘ 0 = false ∧ isRecord ηₘ (X + 1) = true ∧ ηₘ (X + 1) = false ∧
      kkrSeq ηₘ X = rcAt ζ M ∧
      (∀ k, seatSlotPos k (reconN ζ M k + 1) ηₘ = ((X + 1 : ℕ) : ℕ∞)) ∧
      ∀ k, 1 ≤ k → ∀ i ≤ reconN ζ M k, seatDecomp k ηₘ i = ζ.zeta k i := by
  dsimp only
  set rc := rcAt ζ M
  let ηₘ := approxConfig ζ M
  have h0 : ηₘ 0 = false := (kkrInv rc).2.1
  have hfin : ηₘ.HasFiniteBalls := (kkrInv rc).2.2
  have hkkr : kkr ηₘ hfin = rc := kkr_kkrInv rc
  have hzeta_all : ∀ k, 1 ≤ k → ∀ i,
      seatDecomp k ηₘ i = if i ≤ reconN ζ M k then ζ.zeta k i else 0 := fun k hk i ↦ by
    rw [seatDecomp_eq_count_kkr_riggings hfin hk i, hkkr, count_riggings_rcAt ζ M hk i]
  obtain ⟨X₀, hrec₀, hsum₀⟩ := exists_record_at_index hfin.hasInfinitelyManyRecords M
  obtain ⟨hX_eq, hη_f, hseq, hslot⟩ := kkrSeq_eq_rcAt_of_record (ζ := ζ) hrec₀ hsum₀
    (fun k hk i hi ↦ by rw [hzeta_all k hk i, ite_eq_left hi])
    (fun k hgt i hi ↦ by
      rw [hzeta_all k (by omega) i]
      split_ifs with hle
      · exact zeta_eq_zero_of_maxActiveSize_lt ζ hgt hi
      · rfl)
  subst hX_eq
  exact ⟨h0, hrec₀, hη_f, hseq, hslot, fun k hk i hi ↦ by
    change seatDecomp k ηₘ i = _
    rw [hzeta_all k hk i, ite_eq_left hi]⟩

private lemma approxConfig_compat {M₁ M₂ : ℕ} (ζ : TildeOmegaR) (hM : M₁ ≤ M₂) :
    ∀ y ≤ reconN ζ M₁ 0 + 1, approxConfig ζ M₂ y = approxConfig ζ M₁ y := by
  obtain ⟨h0₁, _, hf₁, hseq₁, _, _⟩ := approxConfig_spec ζ M₁
  obtain ⟨h0₂, _, _, _, _, hzeta₂⟩ := approxConfig_spec ζ M₂
  have hfin₂ : (approxConfig ζ M₂).HasFiniteBalls := (kkrInv (rcAt ζ M₂)).2.2
  have hkkr₂ : kkr (approxConfig ζ M₂) hfin₂ = rcAt ζ M₂ := kkr_kkrInv (rcAt ζ M₂)
  have hmonoN := (reconCol_and_reconN_mono ζ hM).2
  obtain ⟨X₀, hrec₀, hsum₀⟩ := exists_record_at_index hfin₂.hasInfinitelyManyRecords M₁
  obtain ⟨hX_eq, hf₂, hseq₂, _⟩ := kkrSeq_eq_rcAt_of_record (ζ := ζ) hrec₀ hsum₀
    (fun k hk i hi ↦ hzeta₂ k hk i (le_trans hi (hmonoN k)))
    (fun k hgt i hi ↦ by
      rw [seatDecomp_eq_count_kkr_riggings hfin₂ (by omega) i, hkkr₂,
        count_riggings_rcAt ζ M₂ (by omega) i]
      split_ifs with hle
      · exact zeta_eq_zero_of_maxActiveSize_lt ζ hgt hi
      · rfl)
  subst hX_eq
  intro y hy
  rcases Nat.eq_zero_or_pos y with rfl | hy1
  · rw [h0₂, h0₁]
  · rcases eq_or_lt_of_le hy with rfl | hlt
    · rw [hf₂, hf₁]
    · have h1 := kkrInvConfig_kkrSeq_apply (η := approxConfig ζ M₂) (X := reconN ζ M₁ 0)
        hy1 (by omega)
      have h2 := kkrInvConfig_kkrSeq_apply (η := approxConfig ζ M₁) (X := reconN ζ M₁ 0)
        hy1 (by omega)
      rw [← h1, ← h2, hseq₂, hseq₁]

/-- Reconstructed half-line configuration in $\Omega_r$ associated to $\zeta \in \tilde{\Omega}_r$.
-/
noncomputable def omegaRInv (ζ : TildeOmegaR) : BBSConfig :=
  fun x ↦ if x = 0 then false else approxConfig ζ x x

theorem omegaRInv_def (ζ : TildeOmegaR) (x : ℕ) :
    omegaRInv ζ x = if x = 0 then false else approxConfig ζ x x := rfl

@[simp, grind =]
theorem omegaRInv_zero (ζ : TildeOmegaR) : omegaRInv ζ 0 = false := rfl

private lemma omegaRInv_eq_approxConfig (ζ : TildeOmegaR) (M : ℕ) {y : ℕ}
    (hy : y ≤ reconN ζ M 0 + 1) : omegaRInv ζ y = approxConfig ζ M y := by
  rcases Nat.eq_zero_or_pos y with rfl | hy1
  · rw [omegaRInv_zero, (approxConfig_spec ζ M).1]
  · rw [omegaRInv_def, ite_eq_right (by omega : y ≠ 0)]
    rcases le_total y M with hyM | hMy
    · exact (approxConfig_compat ζ hyM y
        (by have := le_reconN ζ y 0; omega)).symm
    · exact approxConfig_compat ζ hMy y hy

/-- Every reconstructed configuration `omegaRInv ζ` has infinitely many records. -/
theorem hasInfinitelyManyRecords_omegaRInv (ζ : TildeOmegaR) :
    (omegaRInv ζ).HasInfinitelyManyRecords := by
  rw [BBSConfig.hasInfinitelyManyRecords_iff]
  refine Set.infinite_of_not_bddAbove fun ⟨B, hB⟩ ↦ ?_
  set R := reconN ζ B 0 + 1
  have hBR : B + 1 ≤ R := by have := le_reconN ζ B 0; omega
  have hrecR : isRecord (omegaRInv ζ) R = true := by
    rw [isRecord_congr (η₁ := omegaRInv ζ) (η₂ := approxConfig ζ B) (x := R)
      (fun y _ hyR ↦ omegaRInv_eq_approxConfig ζ B hyR)]
    exact (approxConfig_spec ζ B).2.1
  have hle : R ≤ B := hB ⟨by omega, hrecR⟩
  omega

/-- Left-inverse law: `omegaRInv` recovers any normalized $\eta \in \Omega_r$ from
`toTildeOmegaR η`. -/
@[simp, grind =]
theorem omegaRInv_toTildeOmegaR
    (η : {η : BBSConfig // η 0 = false ∧ η.HasInfinitelyManyRecords}) :
    omegaRInv (toTildeOmegaR η) = η.1 := by
  set ζ := toTildeOmegaR η
  funext y
  rcases Nat.eq_zero_or_pos y with rfl | hy1
  · rw [omegaRInv_zero, η.2.1]
  · obtain ⟨X₀, hrec₀, hsum₀⟩ := exists_record_at_index η.2.2 y
    obtain ⟨hX_eq, hf_η, hseq_η, _⟩ := kkrSeq_eq_rcAt_of_record (ζ := ζ) hrec₀ hsum₀
      (fun _ _ _ _ ↦ rfl)
      (fun k hgt i hi ↦ zeta_eq_zero_of_maxActiveSize_lt ζ hgt hi)
    subst hX_eq
    obtain ⟨_, _, hf_a, hseq_a, _, _⟩ := approxConfig_spec ζ y
    have hy_le : y ≤ reconN ζ y 0 + 1 := by have := le_reconN ζ y 0; omega
    rw [omegaRInv_def, ite_eq_right (by omega : y ≠ 0)]
    rcases eq_or_lt_of_le hy_le with hy_end | hy_lt
    · exact ((congrArg (approxConfig ζ y) hy_end).trans hf_a).trans
        ((congrArg η.1 hy_end).trans hf_η).symm
    · have h1 := kkrInvConfig_kkrSeq_apply (η := approxConfig ζ y) (X := reconN ζ y 0)
        hy1 (by omega)
      have h2 := kkrInvConfig_kkrSeq_apply (η := η.1) (X := reconN ζ y 0) hy1 (by omega)
      rw [← h1, ← h2, hseq_a, hseq_η]

/-- Right-inverse law: `toTildeOmegaR` of `omegaRInv ζ` recovers every table
$\zeta \in \tilde{\Omega}_r$. -/
@[simp, grind =]
theorem toTildeOmegaR_omegaRInv (ζ : TildeOmegaR) :
    toTildeOmegaR ⟨omegaRInv ζ, omegaRInv_zero ζ, hasInfinitelyManyRecords_omegaRInv ζ⟩ = ζ := by
  ext k i; rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [toTildeOmegaR_zeta]
    obtain ⟨_, _, _, _, hslot_a, hzeta_a⟩ := approxConfig_spec ζ i
    have hi_le : i ≤ reconN ζ i k := le_reconN ζ i k
    have hs_a_le : seatSlotPos k (i + 1) (approxConfig ζ i) ≤ ((reconN ζ i 0 + 1 : ℕ) : ℕ∞) :=
      (seatSlotPos_mono k (by omega : i + 1 ≤ reconN ζ i k + 1) (approxConfig ζ i)).trans_eq
        (hslot_a k)
    obtain ⟨s₂, hs₂_eq⟩ :=
      ENat.ne_top_iff_exists.mp (lt_of_le_of_lt hs_a_le (ENat.natCast_lt_top _)).ne
    have hs₂_le : s₂ ≤ reconN ζ i 0 + 1 := ENat.natCast_le_natCast.mp (hs₂_eq ▸ hs_a_le)
    have hcongr : ∀ y, 1 ≤ y → y ≤ reconN ζ i 0 + 1 → omegaRInv ζ y = approxConfig ζ i y :=
      fun y _ hy ↦ omegaRInv_eq_approxConfig ζ i hy
    have hξ_eq : effectivePos k (omegaRInv ζ) s₂ = i + 1 := by
      rw [effectivePos_congr (fun y hy1 hys ↦ hcongr y hy1 (le_trans hys hs₂_le)) k]
      exact effectivePos_seatSlotPos hs₂_eq.symm
    have hs_inv_le : seatSlotPos k (i + 1) (omegaRInv ζ) ≤ ((reconN ζ i 0 + 1 : ℕ) : ℕ∞) :=
      le_trans ((effectivePos_eq_iff_seatSlotPos.mp hξ_eq).1) (ENat.natCast_le_natCast.mpr hs₂_le)
    rw [← count_riggings_kkrSeq_eq_seatDecomp (omegaRInv ζ) hk i (reconN ζ i 0 + 1) hs_inv_le,
      kkrSeq_congr hcongr,
      count_riggings_kkrSeq_eq_seatDecomp (approxConfig ζ i) hk i (reconN ζ i 0 + 1) hs_a_le,
      hzeta_a k hk i hi_le]

/-- Canonical two-sided bijection between normalized infinite-record half-line configurations
`{η : BBSConfig // η 0 = false ∧ η.HasInfinitelyManyRecords}` ($\Omega_r$) and record-admissible
slot/seat decomposition tables `TildeOmegaR` ($\tilde{\Omega}_r$). -/
noncomputable def omegaREquiv :
    {η : BBSConfig // η 0 = false ∧ η.HasInfinitelyManyRecords} ≃ TildeOmegaR where
  toFun := toTildeOmegaR
  invFun ζ := ⟨omegaRInv ζ, omegaRInv_zero ζ, hasInfinitelyManyRecords_omegaRInv ζ⟩
  left_inv η := Subtype.ext (omegaRInv_toTildeOmegaR η)
  right_inv := toTildeOmegaR_omegaRInv

@[simp, grind =] theorem omegaREquiv_apply
    (η : {η : BBSConfig // η 0 = false ∧ η.HasInfinitelyManyRecords}) :
    omegaREquiv η = toTildeOmegaR η := rfl

@[simp, grind =] theorem omegaREquiv_symm_coe (ζ : TildeOmegaR) :
    (omegaREquiv.symm ζ).1 = omegaRInv ζ := rfl


end Papers.arxiv_2301_00132
