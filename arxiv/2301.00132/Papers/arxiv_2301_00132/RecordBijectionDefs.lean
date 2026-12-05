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

public import Papers.arxiv_2301_00132.KostyLinearization

/-!
# Admissible Slot-Table Space `TildeOmegaR` and Finite Prefix Reconstruction

Defines the record-admissible slot/seat table space `TildeOmegaR` ($\tilde{\Omega}_r$), the
forward map `toTildeOmegaR`, finite column/rigging reconstruction maps, and `rcAt`.
-/

@[expose] public section

namespace Papers.arxiv_2301_00132

/-! ### 4. Record-Space Bijection $\Omega_r \simeq \tilde{\Omega}_r$ -/

/-- Space $\tilde{\Omega}_r$ of record-admissible slot/seat decomposition tables
$(\zeta_k(i))_{k, i \in \mathbb{N}}$, normalized at $k = 0$ by $\zeta_0(i) = 0$ and having finitely
many active soliton sizes $k$ at every slot index $i \in \mathbb{N}$. -/
structure TildeOmegaR where
  /-- Multiplicity $\zeta_k(i)$ of $k$-solitons in the $i$-th $k$-slot. -/
  zeta : ℕ → ℕ → ℕ
  /-- Normalization at soliton size $k = 0$: $\zeta_0(i) = 0$. -/
  zeta_zero : ∀ i : ℕ, zeta 0 i = 0
  /-- At every slot index $i \in \mathbb{N}$, only finitely many soliton sizes $k$ satisfy
  $\zeta_k(i) > 0$. -/
  finite_pos : ∀ i : ℕ, {k : ℕ | 0 < zeta k i}.Finite

/-- Extensionality for `TildeOmegaR`. -/
@[ext]
theorem TildeOmegaR.ext {ζ₁ ζ₂ : TildeOmegaR}
    (h : ∀ k i : ℕ, ζ₁.zeta k i = ζ₂.zeta k i) : ζ₁ = ζ₂ := by
  cases ζ₁; cases ζ₂; congr 1; funext k i; exact h k i

@[simp, grind =] theorem TildeOmegaR.zeta_zero_eq (ζ : TildeOmegaR) (i : ℕ) : ζ.zeta 0 i = 0 :=
  ζ.zeta_zero i

/-- The identically zero decomposition table in `TildeOmegaR`. -/
def TildeOmegaR.zero : TildeOmegaR where
  zeta _ _ := 0
  zeta_zero _ := rfl
  finite_pos _ := by simp

theorem TildeOmegaR.zero_def :
    TildeOmegaR.zero = ⟨fun _ _ ↦ 0, fun _ ↦ rfl, fun _ ↦ by simp⟩ := rfl

@[simp, grind =] theorem TildeOmegaR.zero_zeta (k i : ℕ) : TildeOmegaR.zero.zeta k i = 0 := rfl

/-- `TildeOmegaR` is inhabited by `TildeOmegaR.zero`. -/
instance instInhabitedTildeOmegaR : Inhabited TildeOmegaR := ⟨.zero⟩

/-- Non-vacuity instance: `TildeOmegaR` has at least two distinct elements. -/
instance instNontrivialTildeOmegaR : Nontrivial TildeOmegaR := by
  let ζ₁ : TildeOmegaR :=
    { zeta := fun k i ↦ if k = 1 ∧ i = 0 then 1 else 0
      zeta_zero := fun _ ↦ rfl
      finite_pos := fun i ↦ (Set.finite_singleton 1).subset fun k hk ↦ by
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hk ⊢
        split_ifs at hk with h <;> [exact h.1; omega] }
  refine ⟨.zero, ζ₁, fun h ↦ ?_⟩
  have := congrArg (fun z ↦ z.zeta 1 0) h; simp [ζ₁] at this

private lemma exists_record_sum_ge {η : BBSConfig} (h : η.HasInfinitelyManyRecords) (m : ℕ) :
    ∃ x : ℕ, m ≤ ∑ y ∈ Finset.Icc 1 x, (isRecord η y).toNat := by
  rw [BBSConfig.hasInfinitelyManyRecords_iff] at h
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨x, hx⟩ := ih; obtain ⟨x', ⟨hx'1, hx'_rec⟩, hlt⟩ := h.exists_gt x
    have hsub : Finset.Icc 1 x ⊆ (Finset.Icc 1 x').erase x' := fun y hy ↦ by
      rw [Finset.mem_Icc] at hy
      exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨hy.1, by omega⟩⟩
    have hle_erase := Finset.sum_le_sum_of_subset (f := fun y ↦ (isRecord η y).toNat) hsub
    have hadd := Finset.add_sum_erase (Finset.Icc 1 x') (fun y ↦ (isRecord η y).toNat)
      (Finset.mem_Icc.mpr ⟨hx'1, le_rfl⟩)
    rw [hx'_rec, Bool.toNat_true] at hadd; exact ⟨x', by omega⟩

/-- Existence of a prefix `[1, X]` containing exactly `M` records before a record at `X + 1`. -/
theorem exists_record_at_index {η : BBSConfig} (h : η.HasInfinitelyManyRecords) (M : ℕ) :
    ∃ X : ℕ, isRecord η (X + 1) = true ∧ ∑ y ∈ Finset.Icc 1 X, (isRecord η y).toNat = M := by
  obtain ⟨Z, hZ⟩ := exists_record_sum_ge h (M + 1)
  suffices ∀ n : ℕ, M + 1 ≤ ∑ y ∈ Finset.Icc 1 n, (isRecord η y).toNat →
      ∃ X : ℕ, isRecord η (X + 1) = true ∧ ∑ y ∈ Finset.Icc 1 X, (isRecord η y).toNat = M from
    this Z hZ
  intro n; induction n with
  | zero => simp
  | succ n ih =>
    intro hn; by_cases hle : M + 1 ≤ ∑ y ∈ Finset.Icc 1 n, (isRecord η y).toNat
    · exact ih hle
    · rw [Finset.sum_Icc_succ_top (by omega)] at hn; cases hrec : isRecord η (n + 1)
      · rw [hrec, Bool.toNat_false, add_zero] at hn; omega
      · rw [hrec, Bool.toNat_true] at hn; exact ⟨n, hrec, by omega⟩

/-- Finiteness of active soliton sizes `{k : ℕ | 0 < seatDecomp k η i}` at any slot index `i` for
$\eta \in \Omega_r$. -/
theorem finite_pos_seatDecomp_of_records {η : BBSConfig} (h : η.HasInfinitelyManyRecords)
    (i : ℕ) : {k : ℕ | 0 < seatDecomp k η i}.Finite := by
  obtain ⟨X, hX⟩ := exists_record_sum_ge h (i + 1)
  refine (Finset.Icc 1 X).finite_toSet.subset fun k hk ↦ ?_
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Icc] at hk ⊢
  have hk1 : 1 ≤ k := by rcases Nat.eq_zero_or_pos k with rfl | hpos <;> [simp at hk; exact hpos]
  refine ⟨hk1, ?_⟩; by_contra hgt
  have hξ : i + 1 ≤ effectivePos k η X := by
    rw [effectivePos_eq_sum_gt_add_record k η le_rfl]; omega
  have hs₂_le : seatSlotPos k (i + 1) η ≤ (X : ℕ∞) := by
    by_contra hnotle; have hlt := lt_of_not_ge hnotle
    have hle_i : effectivePos k η X ≤ i := by
      by_contra hge
      obtain ⟨w, hwX, hw_eq⟩ : ∃ w ≤ X, effectivePos k η w = i + 1 := by
        have hgt_i : i + 1 ≤ effectivePos k η X := by omega
        clear hX hξ hlt hnotle hgt hge
        induction X with
        | zero => simp at hgt_i
        | succ z ih =>
          by_cases hz : i + 1 ≤ effectivePos k η z
          · obtain ⟨w, hwz, hw⟩ := ih hz; exact ⟨w, Nat.le_succ_of_le hwz, hw⟩
          · refine ⟨z + 1, le_rfl, ?_⟩; have := effectivePos_succ k η z; omega
      exact not_le_of_gt hlt (le_trans ((effectivePos_eq_iff_seatSlotPos.mp hw_eq).1)
        (ENat.natCast_le_natCast.mpr hwX))
    omega
  have hs₁_le : seatSlotPos k i η ≤ (X : ℕ∞) :=
    le_trans (seatSlotPos_mono k (Nat.le_succ i) η) hs₂_le
  obtain ⟨s₁, hs₁_eq⟩ :=
    ENat.ne_top_iff_exists.mp (lt_of_le_of_lt hs₁_le (ENat.natCast_lt_top X)).ne
  obtain ⟨s₂, hs₂_eq⟩ :=
    ENat.ne_top_iff_exists.mp (lt_of_le_of_lt hs₂_le (ENat.natCast_lt_top X)).ne
  have hs₂X : s₂ ≤ X := ENat.natCast_le_natCast.mp (hs₂_eq ▸ hs₂_le)
  rw [seatDecomp_eq_seatMult_sub hk1 .up hs₁_eq.symm hs₂_eq.symm, seatMult_of_pos hk1,
    seatCount_eq_zero_of_gt .up η (by omega : s₂ < k)] at hk; omega

/-- Forward decomposition map $\Omega_r \to \tilde{\Omega}_r$, sending $\eta \in \Omega_r$ to
$(\zeta_k(\eta, i))_{k, i \in \mathbb{N}}$. -/
noncomputable def toTildeOmegaR
    (η : {η : BBSConfig // η 0 = false ∧ η.HasInfinitelyManyRecords}) : TildeOmegaR where
  zeta k i := seatDecomp k η.1 i
  zeta_zero i := seatDecomp_zero_seat η.1 i
  finite_pos i := finite_pos_seatDecomp_of_records η.2.2 i

theorem toTildeOmegaR_def (η : {η : BBSConfig // η 0 = false ∧ η.HasInfinitelyManyRecords}) :
    (toTildeOmegaR η).zeta = fun k i ↦ seatDecomp k η.1 i := rfl

@[simp, grind =]
theorem toTildeOmegaR_zeta (η : {η : BBSConfig // η 0 = false ∧ η.HasInfinitelyManyRecords})
    (k i : ℕ) : (toTildeOmegaR η).zeta k i = seatDecomp k η.1 i := rfl

/-- On $\Omega_{<\infty} \subseteq \Omega_r$, `toTildeOmegaR` agrees entrywise with the
Takahashi–Satsuma slot decomposition `slotDecomp`. -/
theorem toTildeOmegaR_zeta_eq_slotDecomp {η : BBSConfig} (h0 : η 0 = false)
    (hfin : η.HasFiniteBalls) (k i : ℕ) :
    (toTildeOmegaR ⟨η, h0, hfin.hasInfinitelyManyRecords⟩).zeta k i = slotDecomp k η hfin i :=
  (slotDecomp_eq_seatDecomp hfin k i).symm

/-- Maximal active soliton size over $0 \le i \le M$ for $\zeta \in \tilde{\Omega}_r$. -/
noncomputable def maxActiveSize (ζ : TildeOmegaR) (M : ℕ) : ℕ :=
  (Finset.range (M + 1)).sup fun i ↦ (ζ.finite_pos i).toFinset.sup id

theorem maxActiveSize_def (ζ : TildeOmegaR) (M : ℕ) :
    maxActiveSize ζ M = (Finset.range (M + 1)).sup fun i ↦ (ζ.finite_pos i).toFinset.sup id := rfl

/-- Vanishing of `ζ.zeta k i` above `maxActiveSize ζ M` for `i ≤ M`. -/
theorem zeta_eq_zero_of_maxActiveSize_lt (ζ : TildeOmegaR) {M k i : ℕ}
    (hk : maxActiveSize ζ M < k) (hi : i ≤ M) : ζ.zeta k i = 0 := by
  by_contra hne
  have hle₁ : k ≤ (ζ.finite_pos i).toFinset.sup id :=
    Finset.le_sup (f := id) ((ζ.finite_pos i).mem_toFinset.mpr (Nat.pos_of_ne_zero hne))
  have hle₂ : (ζ.finite_pos i).toFinset.sup id ≤ maxActiveSize ζ M :=
    Finset.le_sup (f := fun j ↦ (ζ.finite_pos j).toFinset.sup id) (Finset.mem_range.mpr (by omega))
  omega

/-- Downward reconstruction step `(colLen, effectivePos)` from `maxActiveSize ζ M` down to `0`. -/
noncomputable def reconStep (ζ : TildeOmegaR) (M K : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, M)
  | d + 1 =>
    let p := reconStep ζ M K d
    let c := p.1 + ∑ i ∈ Finset.range (p.2 + 1), ζ.zeta (K - d) i
    (c, p.2 + 2 * c)

theorem reconStep_def (ζ : TildeOmegaR) (M K d : ℕ) :
    reconStep ζ M K d = match d with
      | 0 => (0, M)
      | n + 1 =>
        let p := reconStep ζ M K n
        let c := p.1 + ∑ i ∈ Finset.range (p.2 + 1), ζ.zeta (K - n) i
        (c, p.2 + 2 * c) := by cases d <;> rfl

@[simp, grind =] theorem reconStep_zero (ζ : TildeOmegaR) (M K : ℕ) :
    reconStep ζ M K 0 = (0, M) := rfl

theorem reconStep_succ (ζ : TildeOmegaR) (M K d : ℕ) :
    reconStep ζ M K (d + 1) =
      let p := reconStep ζ M K d
      let c := p.1 + ∑ i ∈ Finset.range (p.2 + 1), ζ.zeta (K - d) i
      (c, p.2 + 2 * c) := rfl

/-- Target column length `reconCol ζ M c` at column `c` before the $(M + 1)$-th record. -/
noncomputable def reconCol (ζ : TildeOmegaR) (M c : ℕ) : ℕ :=
  if c < maxActiveSize ζ M then (reconStep ζ M (maxActiveSize ζ M) (maxActiveSize ζ M - c)).1 else 0

theorem reconCol_def (ζ : TildeOmegaR) (M c : ℕ) :
    reconCol ζ M c = if c < maxActiveSize ζ M then
      (reconStep ζ M (maxActiveSize ζ M) (maxActiveSize ζ M - c)).1 else 0 := rfl

/-- Target effective position `reconN ζ M k` right before the $(M + 1)$-th record. -/
noncomputable def reconN (ζ : TildeOmegaR) (M k : ℕ) : ℕ :=
  if k ≤ maxActiveSize ζ M then (reconStep ζ M (maxActiveSize ζ M) (maxActiveSize ζ M - k)).2 else M

theorem reconN_def (ζ : TildeOmegaR) (M k : ℕ) :
    reconN ζ M k = if k ≤ maxActiveSize ζ M then
      (reconStep ζ M (maxActiveSize ζ M) (maxActiveSize ζ M - k)).2 else M := rfl

/-- Vanishing of `reconCol ζ M c` for `c ≥ maxActiveSize ζ M`. -/
theorem reconCol_of_ge (ζ : TildeOmegaR) {M c : ℕ} (hc : maxActiveSize ζ M ≤ c) :
    reconCol ζ M c = 0 := by rw [reconCol_def, ite_eq_right (by omega)]

/-- Stabilization `reconN ζ M k = M` for `k ≥ maxActiveSize ζ M`. -/
theorem reconN_of_ge (ζ : TildeOmegaR) {M k : ℕ} (hk : maxActiveSize ζ M ≤ k) :
    reconN ζ M k = M := by
  rw [reconN_def]; by_cases hle : k ≤ maxActiveSize ζ M
  · obtain rfl : k = maxActiveSize ζ M := by omega
    simp
  · simp [hle]

/-- Recurrence linking consecutive reconstructed column lengths and counts. -/
theorem reconCol_and_reconN_pred (ζ : TildeOmegaR) (M : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    reconCol ζ M (k - 1) =
        reconCol ζ M k + ∑ i ∈ Finset.range (reconN ζ M k + 1), ζ.zeta k i ∧
      reconN ζ M (k - 1) = reconN ζ M k + 2 * reconCol ζ M (k - 1) := by
  set K := maxActiveSize ζ M
  by_cases hkK : k ≤ K
  · have hpair : (reconCol ζ M k, reconN ζ M k) = reconStep ζ M K (K - k) := by
      by_cases hlt : k < K
      · rw [reconCol_def, reconN_def, ite_eq_left hlt, ite_eq_left hkK]
      · obtain rfl : k = K := by omega
        rw [reconCol_of_ge ζ le_rfl, reconN_of_ge ζ le_rfl, Nat.sub_self, reconStep_zero]
    have hstep : (reconCol ζ M (k - 1), reconN ζ M (k - 1)) = reconStep ζ M K ((K - k) + 1) := by
      rw [reconCol_def, reconN_def, ite_eq_left (by omega : k - 1 < K),
        ite_eq_left (by omega : k - 1 ≤ K), show K - (k - 1) = (K - k) + 1 by omega]
    rw [reconStep_succ, ← hpair, show K - (K - k) = k by omega] at hstep
    injection hstep with hc hn; exact ⟨hc, hn.trans (by rw [hc])⟩
  · have hsum0 : ∑ i ∈ Finset.range (M + 1), ζ.zeta k i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ zeta_eq_zero_of_maxActiveSize_lt ζ (M := M) (by omega)
        (by rw [Finset.mem_range] at hi; omega)
    rw [reconCol_of_ge ζ (by omega : K ≤ k - 1), reconCol_of_ge ζ (by omega : K ≤ k),
      reconN_of_ge ζ (by omega : K ≤ k - 1), reconN_of_ge ζ (by omega : K ≤ k), hsum0]; simp

/-- Antitonicity of `reconCol ζ M` across columns. -/
theorem reconCol_antitone (ζ : TildeOmegaR) (M : ℕ) : Antitone (reconCol ζ M) :=
  antitone_nat_of_succ_le fun c ↦ by
    have h := (reconCol_and_reconN_pred ζ M (k := c + 1) (by omega)).1
    simp only [Nat.add_sub_cancel] at h; omega

/-- Lower bound `M ≤ reconN ζ M k`. -/
theorem le_reconN (ζ : TildeOmegaR) (M k : ℕ) : M ≤ reconN ζ M k := by
  set K := maxActiveSize ζ M
  by_cases hk : K ≤ k
  · rw [reconN_of_ge ζ hk]
  · obtain ⟨d, hd⟩ : ∃ d, k = K - d := ⟨K - k, by omega⟩
    rw [hd]; clear hd hk k
    induction d with
    | zero => rw [Nat.sub_zero, reconN_of_ge ζ le_rfl]
    | succ d ih =>
      by_cases hdK : d < K
      · have hn := (reconCol_and_reconN_pred ζ M (k := K - d) (by omega)).2
        rw [show K - d - 1 = K - (d + 1) by omega] at hn
        omega
      · rw [show K - (d + 1) = 0 by omega]; rw [show K - d = 0 by omega] at ih; exact ih

/-- Monotonicity of `reconCol` and `reconN` in the record cutoff `M`. -/
theorem reconCol_and_reconN_mono {M₁ M₂ : ℕ} (ζ : TildeOmegaR) (hM : M₁ ≤ M₂) :
    (∀ c, reconCol ζ M₁ c ≤ reconCol ζ M₂ c) ∧ (∀ k, reconN ζ M₁ k ≤ reconN ζ M₂ k) := by
  have hmax_le : maxActiveSize ζ M₁ ≤ maxActiveSize ζ M₂ :=
    Finset.sup_mono (Finset.range_mono (by omega))
  set K := maxActiveSize ζ M₂
  have hstep : ∀ d : ℕ, reconCol ζ M₁ (K - d) ≤ reconCol ζ M₂ (K - d) ∧
      reconN ζ M₁ (K - d) ≤ reconN ζ M₂ (K - d) := fun d ↦ by
    induction d with
    | zero =>
      rw [Nat.sub_zero, reconCol_of_ge ζ hmax_le, reconCol_of_ge ζ le_rfl,
        reconN_of_ge ζ hmax_le, reconN_of_ge ζ le_rfl]
      exact ⟨le_rfl, hM⟩
    | succ d ih =>
      by_cases hdK : d < K
      · obtain ⟨hc₁, hn₁⟩ := reconCol_and_reconN_pred ζ M₁ (k := K - d) (by omega)
        obtain ⟨hc₂, hn₂⟩ := reconCol_and_reconN_pred ζ M₂ (k := K - d) (by omega)
        have hsum : ∑ i ∈ Finset.range (reconN ζ M₁ (K - d) + 1), ζ.zeta (K - d) i ≤
            ∑ i ∈ Finset.range (reconN ζ M₂ (K - d) + 1), ζ.zeta (K - d) i :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
        rw [show K - d - 1 = K - (d + 1) by omega] at hc₁ hn₁ hc₂ hn₂
        exact ⟨by omega, by omega⟩
      · rw [show K - (d + 1) = 0 by omega]; rw [show K - d = 0 by omega] at ih; exact ih
  refine ⟨fun c ↦ ?_, fun k ↦ ?_⟩
  · by_cases hc : K ≤ c
    · rw [reconCol_of_ge ζ (le_trans hmax_le hc), reconCol_of_ge ζ hc]
    · have := (hstep (K - c)).1; rwa [show K - (K - c) = c by omega] at this
  · by_cases hk : K ≤ k
    · rw [reconN_of_ge ζ (le_trans hmax_le hk), reconN_of_ge ζ hk]; exact hM
    · have := (hstep (K - k)).2; rwa [show K - (K - k) = k by omega] at this

/-- Young diagram constructed from a finitely supported antitone column-length sequence `f`. -/
def diagramOfAntitoneCol (f : ℕ → ℕ) (K : ℕ) (hf : Antitone f)
    (hzero : ∀ c, K ≤ c → f c = 0) : YoungDiagram where
  cells := (Finset.range (f 0) ×ˢ Finset.range K).filter fun p ↦ p.1 < f p.2
  isLowerSet := by
    rintro ⟨r₂, c₂⟩ ⟨r₁, c₁⟩ ⟨hr : r₁ ≤ r₂, hc : c₁ ≤ c₂⟩ hcell
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hcell ⊢
    have hr₁ : r₁ < f c₁ := lt_of_le_of_lt hr (lt_of_lt_of_le hcell.2 (hf hc))
    refine ⟨⟨lt_of_lt_of_le hr₁ (hf (Nat.zero_le c₁)), ?_⟩, hr₁⟩
    by_contra hge; rw [hzero c₁ (not_lt.mp hge)] at hr₁; omega

theorem diagramOfAntitoneCol_def (f : ℕ → ℕ) (K : ℕ) (hf : Antitone f)
    (hzero : ∀ c, K ≤ c → f c = 0) :
    (diagramOfAntitoneCol f K hf hzero).cells =
      (Finset.range (f 0) ×ˢ Finset.range K).filter fun p ↦ p.1 < f p.2 := rfl

private lemma colLen_diagramOfAntitoneCol (f : ℕ → ℕ) (K : ℕ) (hf : Antitone f)
    (hzero : ∀ c, K ≤ c → f c = 0) (c : ℕ) :
    (diagramOfAntitoneCol f K hf hzero).colLen c = f c := by
  set μ := diagramOfAntitoneCol f K hf hzero
  have hmem_iff : ∀ r c : ℕ, (r, c) ∈ μ ↔ r < f c := fun r d ↦ by
    simp only [μ, diagramOfAntitoneCol, ← YoungDiagram.mem_cells,
      Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨fun h ↦ h.2, fun hlt ↦ ⟨⟨lt_of_lt_of_le hlt (hf (Nat.zero_le d)), ?_⟩, hlt⟩⟩
    by_contra hge; rw [hzero d (not_lt.mp hge)] at hlt; omega
  refine le_antisymm ?_ ?_
  · rcases Nat.eq_zero_or_pos (μ.colLen c) with h0 | hpos
    · omega
    · have := (hmem_iff (μ.colLen c - 1) c).mp (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
      omega
  · rcases Nat.eq_zero_or_pos (f c) with h0 | hpos
    · omega
    · have := YoungDiagram.mem_iff_lt_colLen.mp ((hmem_iff (f c - 1) c).mpr (by omega))
      omega

/-- Sorted rigging list containing `w i` copies of `(i : ℤ) - (k : ℤ)` for `0 ≤ i < n`. -/
def riggingsFromCounts (w : ℕ → ℕ) (k n : ℕ) : List ℤ :=
  (List.range n).flatMap fun i ↦ List.replicate (w i) ((i : ℤ) - (k : ℤ))

theorem riggingsFromCounts_def (w : ℕ → ℕ) (k n : ℕ) :
    riggingsFromCounts w k n =
      (List.range n).flatMap fun i ↦ List.replicate (w i) ((i : ℤ) - (k : ℤ)) := rfl

/-- Length of `riggingsFromCounts w k n` equals the sum of counts over `Finset.range n`. -/
theorem length_riggingsFromCounts (w : ℕ → ℕ) (k n : ℕ) :
    (riggingsFromCounts w k n).length = ∑ i ∈ Finset.range n, w i := by
  induction n with
  | zero => simp [riggingsFromCounts_def]
  | succ n ih =>
    rw [riggingsFromCounts_def, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      ← riggingsFromCounts_def, List.length_append, ih, List.length_replicate,
      Finset.sum_range_succ]

/-- Membership characterization for `riggingsFromCounts w k n`. -/
theorem mem_riggingsFromCounts_iff {w : ℕ → ℕ} {k n : ℕ} {r : ℤ} :
    r ∈ riggingsFromCounts w k n ↔ ∃ i < n, 0 < w i ∧ r = (i : ℤ) - (k : ℤ) := by
  simp only [riggingsFromCounts_def, List.mem_flatMap, List.mem_range, List.mem_replicate]
  exact ⟨fun ⟨i, hi, hne, hr⟩ ↦ ⟨i, hi, Nat.pos_of_ne_zero hne, hr⟩,
    fun ⟨i, hi, hpos, hr⟩ ↦ ⟨i, hi, Nat.ne_of_gt hpos, hr⟩⟩

private lemma pairwise_riggingsFromCounts (w : ℕ → ℕ) (k n : ℕ) :
    (riggingsFromCounts w k n).Pairwise (· ≤ ·) := by
  induction n with
  | zero => simp [riggingsFromCounts_def]
  | succ n ih =>
    rw [riggingsFromCounts_def, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      ← riggingsFromCounts_def, List.pairwise_append]
    refine ⟨ih, List.pairwise_replicate.mpr (.inr le_rfl), fun a ha b hb ↦ ?_⟩
    obtain ⟨i, hi, _, rfl⟩ := mem_riggingsFromCounts_iff.mp ha
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp hb; omega

private lemma count_riggingsFromCounts (w : ℕ → ℕ) (k n m : ℕ) :
    (riggingsFromCounts w k n).count ((m : ℤ) - (k : ℤ)) = if m < n then w m else 0 := by
  induction n with
  | zero => simp [riggingsFromCounts_def]
  | succ n ih =>
    rw [riggingsFromCounts_def, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      ← riggingsFromCounts_def, List.count_append, ih]
    by_cases hmn : m = n
    · subst hmn; simp
    · have hne : ((m : ℤ) - (k : ℤ)) ≠ ((n : ℤ) - (k : ℤ)) := by omega
      have hc0 : (List.replicate (w n) ((n : ℤ) - (k : ℤ))).count ((m : ℤ) - (k : ℤ)) = 0 :=
        List.count_eq_zero.mpr fun hm ↦ hne (List.mem_replicate.mp hm).2
      rw [hc0, add_zero]; split_ifs <;> omega

/-- Reconstructed finite rigged configuration `rcAt ζ M` for the prefix preceding the $(M + 1)$-th
record of a table $\zeta \in \tilde{\Omega}_r$. -/
noncomputable def rcAt (ζ : TildeOmegaR) (M : ℕ) : RiggedConfig where
  shape := diagramOfAntitoneCol (reconCol ζ M) (maxActiveSize ζ M) (reconCol_antitone ζ M)
    (fun _ hc ↦ reconCol_of_ge ζ hc)
  riggings k := if k = 0 then [] else riggingsFromCounts (ζ.zeta k) k (reconN ζ M k + 1)
  riggings_zero := rfl
  length_riggings k hk := by
    rw [ite_eq_right (by omega : k ≠ 0), length_riggingsFromCounts]
    have hdiff := (diagramOfAntitoneCol (reconCol ζ M) (maxActiveSize ζ M) (reconCol_antitone ζ M)
      (fun _ hc ↦ reconCol_of_ge ζ hc)).colLen_sub_colLen_add_eq_sum_rowMult (k - 1) 1
    rw [Nat.sub_add_cancel hk, Finset.Icc_self, Finset.sum_singleton, Nat.sub_add_cancel hk,
      colLen_diagramOfAntitoneCol, colLen_diagramOfAntitoneCol] at hdiff
    have hc := (reconCol_and_reconN_pred ζ M hk).1; omega
  pairwise_le k := by
    split_ifs <;> [exact List.Pairwise.nil; exact pairwise_riggingsFromCounts _ _ _]
  lower_bound k hk r hr := by
    rw [ite_eq_right (by omega : k ≠ 0), mem_riggingsFromCounts_iff] at hr
    obtain ⟨_, _, _, rfl⟩ := hr; omega

theorem rcAt_def (ζ : TildeOmegaR) (M : ℕ) :
    (rcAt ζ M).shape = diagramOfAntitoneCol (reconCol ζ M) (maxActiveSize ζ M)
        (reconCol_antitone ζ M) (fun _ hc ↦ reconCol_of_ge ζ hc) ∧
      ∀ k, (rcAt ζ M).riggings k =
        if k = 0 then [] else riggingsFromCounts (ζ.zeta k) k (reconN ζ M k + 1) :=
  ⟨rfl, fun _ ↦ rfl⟩

@[simp, grind =]
theorem colLen_shape_rcAt (ζ : TildeOmegaR) (M c : ℕ) :
    (rcAt ζ M).shape.colLen c = reconCol ζ M c := by
  rw [(rcAt_def ζ M).1]; exact colLen_diagramOfAntitoneCol _ _ _ _ c

theorem count_riggings_rcAt (ζ : TildeOmegaR) (M : ℕ) {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    ((rcAt ζ M).riggings k).count ((i : ℤ) - (k : ℤ)) =
      if i ≤ reconN ζ M k then ζ.zeta k i else 0 := by
  rw [(rcAt_def ζ M).2 k, ite_eq_right (by omega : k ≠ 0), count_riggingsFromCounts]
  split_ifs <;> omega


end Papers.arxiv_2301_00132
