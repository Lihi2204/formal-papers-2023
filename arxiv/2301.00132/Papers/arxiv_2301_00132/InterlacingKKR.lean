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

public import Papers.arxiv_2301_00132.PolarizedRiggings
public import Papers.arxiv_2301_00132.SequentialKKR

/-!
# Seat-KKR Correspondence and Markovian Closure

Bundles `polarizedRiggedConfig`, identifies maximal singular lengths with interlacing indices,
proves `kkrSeq_eq_polarizedRiggedConfig_up`, and examines Markovian
closure of the downward projection (`downKKRStep`).
-/

@[expose] public section

namespace Papers.arxiv_2301_00132

/-- Polarized rigged configuration $(\mu^\sigma(x), \mathbf{J}^\sigma(x))$ for any
$\eta \in \Omega$, polarity $\sigma$, and site $x \in \mathbb{N}$. -/
noncomputable def polarizedRiggedConfig (σ : SeatPolarity) (η : BBSConfig) (x : ℕ) :
    RiggedConfig where
  shape := interlacingDiag σ η x
  riggings := polarizedRiggings σ η x
  riggings_zero := polarizedRiggings_zero_seat σ η x
  length_riggings k hk := by
    rw [polarizedRiggings_eq_map_lastSeatTime σ η x hk, List.length_map, List.length_range,
      seatMult_eq_rowMult_interlacingDiag]
  pairwise_le k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [polarizedRiggings_zero_seat]; exact List.Pairwise.nil
    · rw [polarizedRiggings_eq_map_lastSeatTime σ η x hk, List.pairwise_map]
      refine List.pairwise_lt_range.imp_of_mem fun {a b} ha hb hab ↦ ?_
      rw [List.mem_range] at ha hb
      have hlt := lastSeatTime_strictMono (σ := σ) (η := η) hk (by omega : 1 ≤ a + 1)
        (by omega : a + 1 < b + 1) (by omega : b + 1 ≤ seatMult k σ η x)
      have hseat := (lastSeatTime_mem (σ := σ) (η := η) hk (by omega : 1 ≤ a + 1)
        (by omega : a + 1 ≤ seatMult k σ η x)).2.2.2
      cases σ <;> [exact polarizedVacancy_up_le_of_isSeat hseat (le_of_lt hlt);
        exact polarizedVacancy_down_le_of_isSeat hseat (le_of_lt hlt)]
  lower_bound k hk r hr := by
    rw [polarizedRiggings_eq_map_lastSeatTime σ η x hk, List.mem_map] at hr
    obtain ⟨j, hj, rfl⟩ := hr; rw [List.mem_range] at hj
    have hseat := (lastSeatTime_mem (σ := σ) (η := η) hk (by omega : 1 ≤ j + 1)
      (by omega : j + 1 ≤ seatMult k σ η x)).2.2.2
    cases σ
    · rw [polarizedVacancy_up_of_isSeat hseat]; omega
    · rw [polarizedVacancy_down_of_isSeat hseat]; omega

theorem polarizedRiggedConfig_def (σ : SeatPolarity) (η : BBSConfig) (x : ℕ) :
    (polarizedRiggedConfig σ η x).shape = interlacingDiag σ η x ∧
      (polarizedRiggedConfig σ η x).riggings = polarizedRiggings σ η x := ⟨rfl, rfl⟩
@[simp, grind =] theorem shape_polarizedRiggedConfig (σ : SeatPolarity) (η : BBSConfig) (x : ℕ) :
    (polarizedRiggedConfig σ η x).shape = interlacingDiag σ η x := rfl
@[simp, grind =]
theorem riggings_polarizedRiggedConfig (σ : SeatPolarity) (η : BBSConfig) (x k : ℕ) :
    (polarizedRiggedConfig σ η x).riggings k = polarizedRiggings σ η x k := rfl
@[simp, grind =] theorem polarizedRiggedConfig_zero (σ : SeatPolarity) (η : BBSConfig) :
    polarizedRiggedConfig σ η 0 = .empty := by ext <;> simp

/-- Every polarized rigged configuration $(\mu^\sigma(x), \mathbf{J}^\sigma(x))$ is vacancy-
admissible at site $x$. -/
theorem polarizedRiggedConfig_isAdmissibleAt (σ : SeatPolarity) (η : BBSConfig) (x : ℕ) :
    (polarizedRiggedConfig σ η x).IsAdmissibleAt x := by
  rw [RiggedConfig.isAdmissibleAt_iff]; intro k hk r hr
  rw [riggings_polarizedRiggedConfig, polarizedRiggings_eq_map_lastSeatTime σ η x hk,
    List.mem_map] at hr
  obtain ⟨j, hj, rfl⟩ := hr; rw [List.mem_range] at hj
  obtain ⟨_, htx, _, hseat⟩ := lastSeatTime_mem (σ := σ) (η := η) hk (by omega : 1 ≤ j + 1)
    (by omega : j + 1 ≤ seatMult k σ η x)
  rw [shape_polarizedRiggedConfig, ← polarizedVacancy_def]
  cases σ <;> [exact polarizedVacancy_up_le_of_isSeat hseat htx;
    exact polarizedVacancy_down_le_of_isSeat hseat htx]

/-- Characterization of singular rows in `polarizedRiggedConfig σ η x` via `lastSeatTime`. -/
theorem isSingularRow_polarizedRiggedConfig_iff {σ : SeatPolarity} {η : BBSConfig} {k x : ℕ} :
    (polarizedRiggedConfig σ η x).IsSingularRow k x ↔
      1 ≤ k ∧ 1 ≤ seatMult k σ η x ∧
        polarizedVacancy σ k η (lastSeatTime k σ η x (seatMult k σ η x)) =
          polarizedVacancy σ k η x := by
  constructor
  · intro hsing
    have hmult : 1 ≤ seatMult k σ η x := by
      rw [seatMult_eq_rowMult_interlacingDiag, ← shape_polarizedRiggedConfig]
      exact hsing.pos_rowMult
    obtain ⟨n, hn⟩ : ∃ n, seatMult k σ η x = n + 1 := ⟨seatMult k σ η x - 1, by omega⟩
    have hlast := hsing.2
    rw [riggings_polarizedRiggedConfig, shape_polarizedRiggedConfig, ← polarizedVacancy_def,
      polarizedRiggings_eq_map_lastSeatTime σ η x hsing.1, hn, List.range_succ, List.map_append,
      List.map_singleton, List.getLast?_concat, Option.some.injEq, ← hn] at hlast
    exact ⟨hsing.1, hmult, hlast⟩
  · rintro ⟨hk, hmult, heq⟩
    obtain ⟨n, hn⟩ : ∃ n, seatMult k σ η x = n + 1 := ⟨seatMult k σ η x - 1, by omega⟩
    rw [RiggedConfig.isSingularRow_iff, riggings_polarizedRiggedConfig, shape_polarizedRiggedConfig,
      ← polarizedVacancy_def, polarizedRiggings_eq_map_lastSeatTime σ η x hk, hn, List.range_succ,
      List.map_append, List.map_singleton, List.getLast?_concat, Option.some.injEq, ← hn]
    exact ⟨hk, heq⟩

private theorem seatLoad_interval_sub {k x₀ x : ℕ} (η : BBSConfig) (hx : x₀ ≤ x) :
    (seatLoad k η x : ℤ) - (seatLoad k η x₀ : ℤ) =
      ∑ y ∈ Finset.Icc (x₀ + 1) x,
        (((isSeat k .up η y).toNat : ℤ) - ((isSeat k .down η y).toNat : ℤ)) := by
  have hunion : Finset.Icc 1 x = Finset.Icc 1 x₀ ∪ Finset.Icc (x₀ + 1) x := by
    ext y; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 x₀) (Finset.Icc (x₀ + 1) x) := by
    rw [Finset.disjoint_left]; intro y h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  rw [seatLoad_eq_sum_isSeat k η x, seatLoad_eq_sum_isSeat k η x₀, hunion,
    Finset.sum_union hdisj]; omega

private theorem seatMult_eq_of_forall_isSeat_false {k x₀ x : ℕ} {σ : SeatPolarity} {η : BBSConfig}
    (hk : 1 ≤ k) (hx : x₀ ≤ x) (h1 : ∀ y ∈ Finset.Icc (x₀ + 1) x, isSeat k σ η y = false)
    (h2 : ∀ y ∈ Finset.Icc (x₀ + 1) x, isSeat (k + 1) σ η y = false) :
    seatMult k σ η x₀ = seatMult k σ η x := by
  have hunion : Finset.Icc 1 x = Finset.Icc 1 x₀ ∪ Finset.Icc (x₀ + 1) x := by
    ext y; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 x₀) (Finset.Icc (x₀ + 1) x) := by
    rw [Finset.disjoint_left]; intro y hy1 hy2; simp only [Finset.mem_Icc] at hy1 hy2; omega
  have htail : ∑ y ∈ Finset.Icc (x₀ + 1) x,
      (((isSeat k σ η y).toNat : ℤ) - ((isSeat (k + 1) σ η y).toNat : ℤ)) = 0 :=
    Finset.sum_eq_zero fun y hy ↦ by rw [h1 y hy, h2 y hy]; rfl
  have hcast : (seatMult k σ η x : ℤ) = (seatMult k σ η x₀ : ℤ) := by
    rw [seatMult_cast_eq_sum_sub hk σ η x, seatMult_cast_eq_sum_sub hk σ η x₀, hunion,
      Finset.sum_union hdisj, htail, add_zero]
  exact Int.ofNat.inj hcast.symm

private theorem exists_max_isSeat {k x : ℕ} {σ : SeatPolarity} {η : BBSConfig}
    (hpos : 1 ≤ seatMult k σ η x) :
    ∃ x₀, 1 ≤ x₀ ∧ x₀ ≤ x ∧ isSeat k σ η x₀ = true ∧
      ∀ y ∈ Finset.Icc (x₀ + 1) x, isSeat k σ η y = false := by
  have hk : 1 ≤ k := by rcases Nat.eq_zero_or_pos k with rfl | hk <;> [simp at hpos; exact hk]
  have hcnt : 1 ≤ seatCount k σ η x := by rw [seatMult_of_pos hk] at hpos; omega
  set F := (Finset.Icc 1 x).filter fun y ↦ isSeat k σ η y = true
  have hFne : F.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : seatCount k σ η x = 0 := by
      rw [seatCount_def]; refine Finset.sum_eq_zero fun y hy ↦ ?_
      cases hs : isSeat k σ η y <;>
        [rfl; exact absurd (hemp ▸ Finset.mem_filter.mpr ⟨hy, hs⟩) (Finset.notMem_empty y)]
    omega
  have hm := Finset.max'_mem F hFne; rw [Finset.mem_filter, Finset.mem_Icc] at hm
  refine ⟨F.max' hFne, hm.1.1, hm.1.2, hm.2, fun y hy ↦ ?_⟩
  rw [Finset.mem_Icc] at hy; cases hs : isSeat k σ η y
  · rfl
  · have := Finset.le_max' F y (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hy.2⟩, hs⟩)
    omega

private theorem seatLoad_const_of_no_seats {l x₀ x : ℕ} {η : BBSConfig}
    (hno_up : ∀ y ∈ Finset.Icc (x₀ + 1) x, isSeat l .up η y = false)
    (hno_dn : ∀ y ∈ Finset.Icc (x₀ + 1) x, isSeat l .down η y = false) :
    ∀ z ∈ Finset.Icc x₀ x, seatLoad l η z = seatLoad l η x := fun z hz ↦ by
  have hsub_z := seatLoad_interval_sub (k := l) η (Finset.mem_Icc.mp hz).2
  have h0 : ∑ y ∈ Finset.Icc (z + 1) x,
      (((isSeat l .up η y).toNat : ℤ) - ((isSeat l .down η y).toNat : ℤ)) = 0 :=
    Finset.sum_eq_zero fun y hy ↦ by
      have hy' : y ∈ Finset.Icc (x₀ + 1) x := Finset.mem_Icc.mpr
        ⟨by have := (Finset.mem_Icc.mp hz).1; have := (Finset.mem_Icc.mp hy).1; omega,
          (Finset.mem_Icc.mp hy).2⟩
      rw [hno_up y hy', hno_dn y hy']; rfl
  rw [h0] at hsub_z; omega

private theorem interval_const_of_no_up {l x₀ x : ℕ} {η : BBSConfig} (hx : x₀ ≤ x)
    (hno_up : ∀ y ∈ Finset.Icc (x₀ + 1) x, isSeat l .up η y = false) (hend : seatLoad l η x = 1) :
    (∀ y ∈ Finset.Icc (x₀ + 1) x, isSeat l .down η y = false) ∧
      ∀ z ∈ Finset.Icc x₀ x, seatLoad l η z = 1 := by
  have hsub := seatLoad_interval_sub (k := l) η hx
  have hrew : ∑ z ∈ Finset.Icc (x₀ + 1) x,
      (((isSeat l .up η z).toNat : ℤ) - ((isSeat l .down η z).toNat : ℤ)) =
      - ∑ z ∈ Finset.Icc (x₀ + 1) x, ((isSeat l .down η z).toNat : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_eq_zero (fun z hz ↦ by rw [hno_up z hz]; rfl), zero_sub]
  rw [hrew, hend] at hsub
  have := seatLoad_le_one l η x₀
  have hnn : (0 : ℤ) ≤ ∑ z ∈ Finset.Icc (x₀ + 1) x, ((isSeat l .down η z).toNat : ℤ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hsum0 : ∑ z ∈ Finset.Icc (x₀ + 1) x, (isSeat l .down η z).toNat = 0 :=
    by exact_mod_cast (by omega : ∑ z ∈ Finset.Icc (x₀ + 1) x, ((isSeat l .down η z).toNat : ℤ) = 0)
  have hno_dn : ∀ y ∈ Finset.Icc (x₀ + 1) x, isSeat l .down η y = false := fun y hy ↦ by
    have hy0 := (Finset.sum_eq_zero_iff.mp hsum0) y hy
    cases hs : isSeat l .down η y <;> [rfl; simp [hs] at hy0]
  exact ⟨hno_dn, fun z hz ↦ (seatLoad_const_of_no_seats hno_up hno_dn z hz).trans hend⟩

private theorem interval_const_of_no_down {l x₀ x : ℕ} {η : BBSConfig} (hx : x₀ ≤ x)
    (hno_dn : ∀ y ∈ Finset.Icc (x₀ + 1) x, isSeat l .down η y = false) (hend : seatLoad l η x = 0) :
    (∀ y ∈ Finset.Icc (x₀ + 1) x, isSeat l .up η y = false) ∧
      ∀ z ∈ Finset.Icc x₀ x, seatLoad l η z = 0 := by
  have hsub := seatLoad_interval_sub (k := l) η hx
  have hrew : ∑ z ∈ Finset.Icc (x₀ + 1) x,
      (((isSeat l .up η z).toNat : ℤ) - ((isSeat l .down η z).toNat : ℤ)) =
      ∑ z ∈ Finset.Icc (x₀ + 1) x, ((isSeat l .up η z).toNat : ℤ) :=
    Finset.sum_congr rfl fun z hz ↦ by rw [hno_dn z hz]; simp
  rw [hrew, hend] at hsub
  have hnn : (0 : ℤ) ≤ ∑ z ∈ Finset.Icc (x₀ + 1) x, ((isSeat l .up η z).toNat : ℤ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hsum0 : ∑ z ∈ Finset.Icc (x₀ + 1) x, (isSeat l .up η z).toNat = 0 :=
    by exact_mod_cast (by omega : ∑ z ∈ Finset.Icc (x₀ + 1) x, ((isSeat l .up η z).toNat : ℤ) = 0)
  have hno_up : ∀ y ∈ Finset.Icc (x₀ + 1) x, isSeat l .up η y = false := fun y hy ↦ by
    have hy0 := (Finset.sum_eq_zero_iff.mp hsum0) y hy
    cases hs : isSeat l .up η y <;> [rfl; simp [hs] at hy0]
  exact ⟨hno_up, fun z hz ↦ (seatLoad_const_of_no_seats hno_up hno_dn z hz).trans hend⟩

private theorem lastSeatTime_eq_of_no_seat_after {k x₀ x : ℕ} {σ : SeatPolarity} {η : BBSConfig}
    (hx : x₀ ≤ x) (hm_eq : seatMult k σ η x₀ = seatMult k σ η x)
    (hs : isSeat k σ η x₀ = true) (hno : ∀ y ∈ Finset.Icc (x₀ + 1) x, isSeat k σ η y = false) :
    lastSeatTime k σ η x (seatMult k σ η x) = x₀ := by
  refine le_antisymm ?_ (le_lastSeatTime hx hm_eq hs)
  rw [lastSeatTime_def]; refine Finset.sup_le fun y hy ↦ ?_
  dsimp only [id_eq]; rw [Finset.mem_filter, Finset.mem_Icc] at hy; by_contra hgt
  exact Bool.false_ne_true ((hno y (Finset.mem_Icc.mpr ⟨by omega, hy.1.2⟩)).symm.trans hy.2.2)

private theorem no_record_of_stay_one {m x₀ x : ℕ} {η : BBSConfig}
    (hstay : ∀ z ∈ Finset.Icc x₀ x, seatLoad m η z = 1) :
    ∀ y ∈ Finset.Icc (x₀ + 1) x, isRecord η y = false := fun y hy ↦ by
  cases hr : isRecord η y
  · rfl
  · have := seatLoad_eq_zero_of_isRecord (k := m) hr
    have := hstay y (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hy).1; omega,
      (Finset.mem_Icc.mp hy).2⟩); omega

private theorem no_down_gt_of_stay_one {m x₀ x : ℕ} {η : BBSConfig} (hm : 1 ≤ m)
    (hstay : ∀ z ∈ Finset.Icc x₀ x, seatLoad m η z = 1) :
    ∀ l ≥ m + 1, ∀ y ∈ Finset.Icc (x₀ + 1) x, isSeat l .down η y = false := fun l hl y hy ↦ by
  cases hs : isSeat l .down η y
  · rfl
  · rw [Finset.mem_Icc] at hy
    have := seatLoad_pred_eq_zero_of_isSeat_down hs hm (by omega : m < l)
    have := hstay (y - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩); omega

private theorem no_up_gt_of_stay_zero {m x₀ x : ℕ} {η : BBSConfig} (hm : 1 ≤ m)
    (hstay : ∀ z ∈ Finset.Icc x₀ x, seatLoad m η z = 0) :
    ∀ l ≥ m + 1, ∀ y ∈ Finset.Icc (x₀ + 1) x, isSeat l .up η y = false := fun l hl y hy ↦ by
  cases hs : isSeat l .up η y
  · rfl
  · rw [Finset.mem_Icc] at hy
    have := seatLoad_pred_eq_one_of_isSeat_up hs hm (by omega : m < l)
    have := hstay (y - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩); omega

/-- Maximal singular row length characterization of the upward column-coincidence index:
$k^\uparrow(x) = \max \{k \ge 1 \mid k \text{ is singular in } (\mu^\uparrow(x),
\mathbf{J}^\uparrow(x))\}$. -/
theorem interlacedUpIndex_eq_maxSingularLen_polarizedRiggedConfig_up (η : BBSConfig) (x : ℕ) :
    (interlacingDiag .up η x).interlacedUpIndex (interlacingDiag .down η x) =
      (polarizedRiggedConfig .up η x).maxSingularLen x := by
  set k₀ := (interlacingDiag .up η x).interlacedUpIndex (interlacingDiag .down η x)
  set rc := polarizedRiggedConfig .up η x
  refine le_antisymm ?_ ?_
  · rcases Nat.eq_zero_or_pos k₀ with hk0 | hkpos
    · rw [hk0]; exact Nat.zero_le _
    · suffices hsing : rc.IsSingularRow k₀ x from rc.le_maxSingularLen_of_isSingularRow hsing
      have hint := interlacingDiag_interlacedBy η x
      have hmult : 1 ≤ seatMult k₀ .up η x := by
        rw [seatMult_eq_rowMult_interlacingDiag]
        exact PaperLib.YoungDiagram.pos_rowMult_of_lt_colLen_pred hkpos
          ((PaperLib.YoungDiagram.InterlacedBy.addable_interlacedUpIndex hint).resolve_left
            (by change k₀ ≠ 0; omega))
      obtain ⟨x₀, _, hx₀x, hs_x₀, hno_up_k₀⟩ := exists_max_isSeat hmult
      have hload_x_one : ∀ l ∈ Finset.Icc 1 k₀, seatLoad l η x = 1 := fun l hl ↦ by
        rw [Finset.mem_Icc] at hl
        have := PaperLib.YoungDiagram.InterlacedBy.colLen_eq_add_one_of_lt_interlacedUpIndex hint
          (by omega : l - 1 < k₀)
        rw [seatLoad_eq_colLen_interlacingDiag_sub hl.1]; omega
      have hload_x_kp1 : seatLoad (k₀ + 1) η x = 0 := by
        rw [seatLoad_succ_eq_colLen_interlacingDiag_sub]
        have hc := PaperLib.YoungDiagram.colLen_interlacedUpIndex
          (interlacingDiag .up η x) (interlacingDiag .down η x)
        change (interlacingDiag .up η x).colLen k₀ = (interlacingDiag .down η x).colLen k₀ at hc
        omega
      obtain ⟨_, hstay_k₀⟩ :=
        interval_const_of_no_up hx₀x hno_up_k₀ (hload_x_one k₀ (Finset.mem_Icc.mpr ⟨hkpos, le_rfl⟩))
      have hno_rec := no_record_of_stay_one hstay_k₀
      have hno_dn_gt := no_down_gt_of_stay_one hkpos hstay_k₀
      obtain ⟨hno_up_kp1, hstay_kp1⟩ :=
        interval_const_of_no_down hx₀x (hno_dn_gt (k₀ + 1) le_rfl) hload_x_kp1
      have hno_up_gt : ∀ l ≥ k₀ + 1, ∀ y ∈ Finset.Icc (x₀ + 1) x, isSeat l .up η y = false := by
        intro l hl y hy; rcases eq_or_lt_of_le hl with rfl | hlt
        · exact hno_up_kp1 y hy
        · exact no_up_gt_of_stay_zero (by omega : 1 ≤ k₀ + 1) hstay_kp1 l hlt y hy
      have hm_eq := seatMult_eq_of_forall_isSeat_false hkpos hx₀x hno_up_k₀ hno_up_kp1
      rw [isSingularRow_polarizedRiggedConfig_iff]; refine ⟨hkpos, hmult, ?_⟩
      rw [lastSeatTime_eq_of_no_seat_after hx₀x hm_eq hs_x₀ hno_up_k₀,
        polarizedVacancy_up_eq_iff_sum_of_isSeat hs_x₀ hx₀x (le_max_left x (k₀ + 1))]
      refine ⟨Finset.sum_eq_zero fun y hy ↦ ?_, (Finset.sum_congr rfl hload_x_one).trans (by simp)⟩
      have h0 : ∑ l ∈ Finset.Icc (k₀ + 1) (max x (k₀ + 1)),
          ((isSeat l .up η y).toNat + (isSeat l .down η y).toNat) = 0 :=
        Finset.sum_eq_zero fun l hl ↦ by
          rw [hno_up_gt l (Finset.mem_Icc.mp hl).1 y hy,
            hno_dn_gt l (Finset.mem_Icc.mp hl).1 y hy]; rfl
      rw [h0, hno_rec y hy]; rfl
  · rcases Nat.eq_zero_or_pos (rc.maxSingularLen x) with h0 | hpos
    · rw [h0]; exact Nat.zero_le _
    · set k := rc.maxSingularLen x
      obtain ⟨hk1, hmult, hvac_eq⟩ :=
        isSingularRow_polarizedRiggedConfig_iff.mp (rc.isSingularRow_maxSingularLen hpos)
      obtain ⟨_, htx, _, hseat⟩ :=
        lastSeatTime_mem (k := k) (σ := .up) (η := η) (x := x) hk1 hmult le_rfl
      have hW := ((polarizedVacancy_up_eq_iff_of_isSeat hseat htx).mp hvac_eq).2
      rw [carrierLoad_coe_eq_sum_seatLoad] at hW
      have hall1 : ∀ l ∈ Finset.Icc 1 k, seatLoad l η x = 1 := fun l hl ↦ by
        rcases seatLoad_eq_zero_or_one l η x with hl0 | hl1
        · exfalso
          have hlt_sum : ∑ j ∈ Finset.Icc 1 k, seatLoad j η x < ∑ _j ∈ Finset.Icc 1 k, 1 :=
            Finset.sum_lt_sum (fun j _ ↦ seatLoad_le_one j η x) ⟨l, hl, by omega⟩
          simp at hlt_sum; omega
        · exact hl1
      change k ≤ (interlacingDiag .up η x).interlacedUpIndex (interlacingDiag .down η x)
      rw [interlacedUpIndex_eq_sInf_seatLoad]
      refine le_csInf ⟨x, seatLoad_eq_zero_of_gt η (Nat.lt_succ_self x)⟩ fun m hm ↦ ?_
      simp only [Set.mem_ofPred_eq] at hm; by_contra hlt
      have := hall1 (m + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩); omega

/-- Maximal singular row length characterization of the downward column-strictness index when
$\mu^\uparrow(x) \ne \mu^\downarrow(x)$: $k^\downarrow(x) = \max \{k \ge 1 \mid k \text{ is singular
in } (\mu^\downarrow(x), \mathbf{J}^\downarrow(x))\}$. -/
theorem interlacedDownIndex_eq_maxSingularLen_polarizedRiggedConfig_down {η : BBSConfig} {x : ℕ}
    (hne : interlacingDiag .up η x ≠ interlacingDiag .down η x) :
    (interlacingDiag .up η x).interlacedDownIndex (interlacingDiag .down η x) =
      (((polarizedRiggedConfig .down η x).maxSingularLen x : ℕ) : ℕ∞) := by
  have hint := interlacingDiag_interlacedBy η x
  obtain ⟨k₀, hk₀_eq⟩ := ENat.ne_top_iff_exists.mp
    (mt (PaperLib.YoungDiagram.InterlacedBy.interlacedDownIndex_eq_top_iff hint).mp hne)
  have hk₀ : (interlacingDiag .up η x).interlacedDownIndex (interlacingDiag .down η x) =
      (k₀ : ℕ∞) := hk₀_eq.symm
  rw [hk₀, ENat.natCast_inj]; set rc := polarizedRiggedConfig .down η x
  have hload_x_zero : ∀ l ∈ Finset.Icc 1 k₀, seatLoad l η x = 0 := fun l hl ↦ by
    rw [Finset.mem_Icc] at hl
    have hc := PaperLib.YoungDiagram.InterlacedBy.colLen_eq_of_lt_of_interlacedDownIndex_eq_coe
      hint hk₀ (by omega : l - 1 < k₀)
    rw [seatLoad_eq_colLen_interlacingDiag_sub hl.1, hc, Nat.sub_self]
  have hload_x_kp1 : seatLoad (k₀ + 1) η x = 1 := by
    have := PaperLib.YoungDiagram.InterlacedBy.colLen_eq_add_one_of_interlacedDownIndex_eq_coe
      hint hk₀
    rw [seatLoad_succ_eq_colLen_interlacingDiag_sub]; omega
  refine le_antisymm ?_ ?_
  · rcases Nat.eq_zero_or_pos k₀ with hk0 | hkpos
    · rw [hk0]; exact Nat.zero_le _
    · suffices hsing : rc.IsSingularRow k₀ x from rc.le_maxSingularLen_of_isSingularRow hsing
      have hmult : 1 ≤ seatMult k₀ .down η x := by
        rw [seatMult_eq_rowMult_interlacingDiag]
        exact PaperLib.YoungDiagram.pos_rowMult_of_lt_colLen_pred hkpos
          ((PaperLib.YoungDiagram.InterlacedBy.addable_of_interlacedDownIndex_eq_coe
            hint hk₀).resolve_left (by omega))
      obtain ⟨x₀, _, hx₀x, hs_x₀, hno_dn_k₀⟩ := exists_max_isSeat hmult
      obtain ⟨_, hstay_k₀⟩ := interval_const_of_no_down hx₀x hno_dn_k₀
        (hload_x_zero k₀ (Finset.mem_Icc.mpr ⟨hkpos, le_rfl⟩))
      have hno_up_gt := no_up_gt_of_stay_zero hkpos hstay_k₀
      obtain ⟨hno_dn_kp1, hstay_kp1⟩ :=
        interval_const_of_no_up hx₀x (hno_up_gt (k₀ + 1) le_rfl) hload_x_kp1
      have hno_rec := no_record_of_stay_one hstay_kp1
      have hno_dn_gt : ∀ l ≥ k₀ + 1, ∀ y ∈ Finset.Icc (x₀ + 1) x, isSeat l .down η y = false := by
        intro l hl y hy; rcases eq_or_lt_of_le hl with rfl | hlt
        · exact hno_dn_kp1 y hy
        · exact no_down_gt_of_stay_one (by omega : 1 ≤ k₀ + 1) hstay_kp1 l hlt y hy
      have hm_eq := seatMult_eq_of_forall_isSeat_false hkpos hx₀x hno_dn_k₀ hno_dn_kp1
      rw [isSingularRow_polarizedRiggedConfig_iff]; refine ⟨hkpos, hmult, ?_⟩
      rw [lastSeatTime_eq_of_no_seat_after hx₀x hm_eq hs_x₀ hno_dn_k₀,
        polarizedVacancy_down_eq_iff_sum_of_isSeat hs_x₀ hx₀x (le_max_left x (k₀ + 1))]
      refine ⟨Finset.sum_eq_zero fun y hy ↦ ?_, Finset.sum_eq_zero hload_x_zero⟩
      have h0 : ∑ l ∈ Finset.Icc (k₀ + 1) (max x (k₀ + 1)),
          ((isSeat l .up η y).toNat + (isSeat l .down η y).toNat) = 0 :=
        Finset.sum_eq_zero fun l hl ↦ by
          rw [hno_up_gt l (Finset.mem_Icc.mp hl).1 y hy,
            hno_dn_gt l (Finset.mem_Icc.mp hl).1 y hy]; rfl
      rw [h0, hno_rec y hy]; rfl
  · rcases Nat.eq_zero_or_pos (rc.maxSingularLen x) with h0 | hpos
    · rw [h0]; exact Nat.zero_le _
    · set k := rc.maxSingularLen x
      obtain ⟨hk1, hmult, hvac_eq⟩ :=
        isSingularRow_polarizedRiggedConfig_iff.mp (rc.isSingularRow_maxSingularLen hpos)
      obtain ⟨_, htx, _, hseat⟩ :=
        lastSeatTime_mem (k := k) (σ := .down) (η := η) (x := x) hk1 hmult le_rfl
      have hW0 := ((polarizedVacancy_down_eq_iff_of_isSeat hseat htx).mp hvac_eq).2
      rw [carrierLoad_coe_eq_sum_seatLoad, Finset.sum_eq_zero_iff] at hW0
      by_contra hgt; have := hW0 (k₀ + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩); omega

/-! ### 5. Seat-KKR Coincidence and Local Markovian Closure -/

private theorem isSeat_up_interlacedUpIndex_of_eta_true {η : BBSConfig} {x : ℕ}
    (hη : η (x + 1) = true) :
    isSeat ((interlacingDiag .up η x).interlacedUpIndex (interlacingDiag .down η x) + 1)
      .up η (x + 1) = true := by
  set k₀ := (interlacingDiag .up η x).interlacedUpIndex (interlacingDiag .down η x)
  have hcol := colLen_interlacingDiag_eq_seatCount_succ .up η (x + 1) k₀
  rw [interlacingDiag_up_succ, hη, ite_eq_left rfl] at hcol
  dsimp only [YoungDiagram.incrementCol, YoungDiagram.interlacedUpIndex] at hcol
  rw [PaperLib.YoungDiagram.colLen_incrementCol
      (PaperLib.YoungDiagram.InterlacedBy.addable_interlacedUpIndex
        (interlacingDiag_interlacedBy η x)),
    ite_eq_left rfl, colLen_interlacingDiag_eq_seatCount_succ, seatCount_succ] at hcol
  cases hs : isSeat (k₀ + 1) .up η (x + 1) <;> [simp [hs] at hcol; rfl]

private theorem isSeat_down_of_interlacedDownIndex_eq_coe {η : BBSConfig} {x k₀ : ℕ}
    (hη : η (x + 1) = false)
    (hk₀ : (interlacingDiag .up η x).interlacedDownIndex (interlacingDiag .down η x) = (k₀ : ℕ∞)) :
    isSeat (k₀ + 1) .down η (x + 1) = true := by
  have hcol := colLen_interlacingDiag_eq_seatCount_succ .down η (x + 1) k₀
  rw [interlacingDiag_down_succ, hη, ite_eq_right Bool.false_ne_true, hk₀] at hcol
  dsimp only [YoungDiagram.incrementCol] at hcol
  rw [PaperLib.YoungDiagram.colLen_incrementCol
      (PaperLib.YoungDiagram.InterlacedBy.addable_of_interlacedDownIndex_eq_coe
        (interlacingDiag_interlacedBy η x) hk₀),
    ite_eq_left rfl, colLen_interlacingDiag_eq_seatCount_succ, seatCount_succ] at hcol
  cases hs : isSeat (k₀ + 1) .down η (x + 1) <;> [simp [hs] at hcol; rfl]

/-- Sequential KKR trajectory coincides unconditionally with the upward polarized rigged
configuration $(\mu^\uparrow(x), \mathbf{J}^\uparrow(x))$ for every $\eta \in \Omega$ and
$x \in \mathbb{N}$. -/
theorem kkrSeq_eq_polarizedRiggedConfig_up (η : BBSConfig) (x : ℕ) :
    kkrSeq η x = polarizedRiggedConfig .up η x := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [kkrSeq_succ, ih]; let rc := polarizedRiggedConfig .up η x
    have hadm := polarizedRiggedConfig_isAdmissibleAt .up η x
    cases hη : η (x + 1)
    · rw [kkrStep_false]
      have hall : ∀ m, isSeat m .up η (x + 1) = false := fun m ↦ by
        cases hs : isSeat m .up η (x + 1) <;>
          [rfl; exact absurd (hη.symm.trans (eta_eq_true_of_isSeat_up hs)) Bool.false_ne_true]
      refine RiggedConfig.ext ?_ fun l ↦ ?_
      · rw [shape_polarizedRiggedConfig, shape_polarizedRiggedConfig, interlacingDiag_up_succ,
          hη, ite_eq_right Bool.false_ne_true]
      · rw [riggings_polarizedRiggedConfig, riggings_polarizedRiggedConfig,
          polarizedRiggings_succ_of_forall_isSeat_false hall]
    · have hk₀ := interlacedUpIndex_eq_maxSingularLen_polarizedRiggedConfig_up η x
      have hseat : isSeat (rc.maxSingularLen x + 1) .up η (x + 1) = true :=
        hk₀ ▸ isSeat_up_interlacedUpIndex_of_eta_true hη
      have hshape : (kkrStep rc x true).shape = (polarizedRiggedConfig .up η (x + 1)).shape := by
        rw [kkrStep_true_shape hadm, shape_polarizedRiggedConfig, shape_polarizedRiggedConfig,
          interlacingDiag_up_succ, hη, ite_eq_left rfl, hk₀]
      refine RiggedConfig.ext hshape fun l ↦ ?_
      rw [kkrStep_true_riggings hadm l]; dsimp only; simp only [riggings_polarizedRiggedConfig]
      rw [polarizedRiggings_succ_of_isSeat hseat l, ← kkrStep_true_shape hadm, hshape,
        shape_polarizedRiggedConfig, ← polarizedVacancy_def]

/-- Conjugate column lengths of `(kkrSeq η x).shape` equal upward seat counts ($k \ge 1$). -/
theorem colLen_shape_kkrSeq (η : BBSConfig) (x : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (kkrSeq η x).shape.colLen (k - 1) = seatCount k .up η x := by
  rw [kkrSeq_eq_polarizedRiggedConfig_up, shape_polarizedRiggedConfig,
    colLen_interlacingDiag_eq_seatCount .up η x hk]

/-- Row multiplicities of `(kkrSeq η x).shape` equal upward seat multiplicities
$m_k^\uparrow(x)$. -/
theorem rowMult_shape_kkrSeq (η : BBSConfig) (x k : ℕ) :
    (kkrSeq η x).shape.rowMult k = seatMult k .up η x := by
  rw [kkrSeq_eq_polarizedRiggedConfig_up, shape_polarizedRiggedConfig,
    seatMult_eq_rowMult_interlacingDiag]

/-- $k$-energy `(kkrSeq η x).shape.colPrefixSum k` equals $\sum_{l=1}^k \sum_{y=1}^x
\eta_l^\uparrow(y)$. -/
theorem colPrefixSum_shape_kkrSeq (η : BBSConfig) (x k : ℕ) :
    (kkrSeq η x).shape.colPrefixSum k = ∑ l ∈ Finset.Icc 1 k, seatCount l .up η x := by
  rw [kkrSeq_eq_polarizedRiggedConfig_up, shape_polarizedRiggedConfig, ← polarizedEnergy_def,
    polarizedEnergy_eq_sum_seatCount]

/-- Vacancy formula for `(kkrSeq η x).shape`: $p_k(x) = x - 2 \sum_{l=1}^k \sum_{y=1}^x
\eta_l^\uparrow(y)$. -/
theorem vacancy_shape_kkrSeq (η : BBSConfig) (x k : ℕ) :
    vacancy (kkrSeq η x).shape k x =
      (x : ℤ) - 2 * ∑ l ∈ Finset.Icc 1 k, (seatCount l .up η x : ℤ) := by
  rw [vacancy_def, colPrefixSum_shape_kkrSeq, Nat.cast_sum]

/-- Explicit seat-time formula for `(kkrSeq η x).riggings k` ($k \ge 1$). -/
theorem riggings_kkrSeq (η : BBSConfig) (x : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (kkrSeq η x).riggings k =
      (List.range (seatMult k .up η x)).map fun j ↦
        vacancy (kkrSeq η (lastSeatTime k .up η x (j + 1))).shape k
          (lastSeatTime k .up η x (j + 1)) := by
  rw [kkrSeq_eq_polarizedRiggedConfig_up, riggings_polarizedRiggedConfig,
    polarizedRiggings_eq_map_lastSeatTime .up η x hk]
  refine List.map_congr_left fun j _ ↦ ?_
  rw [kkrSeq_eq_polarizedRiggedConfig_up, shape_polarizedRiggedConfig, polarizedVacancy_def]

/-- Local Markovian step function `downKKRStep` on `(rc_down, N) : RiggedConfig × ℕ` governing the
joint evolution of $(\mu^\downarrow(x), \mathbf{J}^\downarrow(x))$ and $N(x) = \sum_{y=1}^x
\eta(y)$. -/
def downKKRStep (st : RiggedConfig × ℕ) (x : ℕ) (b : Bool) : RiggedConfig × ℕ :=
  if b then (st.1, st.2 + 1)
  else if st.1.shape.card < st.2 then (kkrStep st.1 x true, st.2) else st

theorem downKKRStep_def (st : RiggedConfig × ℕ) (x : ℕ) (b : Bool) :
    downKKRStep st x b = if b then (st.1, st.2 + 1)
      else if st.1.shape.card < st.2 then (kkrStep st.1 x true, st.2) else st := rfl
@[simp, grind =] theorem downKKRStep_true (st : RiggedConfig × ℕ) (x : ℕ) :
    downKKRStep st x true = (st.1, st.2 + 1) := rfl
@[simp, grind =] theorem downKKRStep_false (st : RiggedConfig × ℕ) (x : ℕ) :
    downKKRStep st x false = if st.1.shape.card < st.2 then (kkrStep st.1 x true, st.2) else st :=
  rfl

/-- Local Markovian closure of $(\mu^\downarrow(x), \mathbf{J}^\downarrow(x), N(x))$ via
`downKKRStep`. -/
theorem polarizedRiggedConfig_down_succ_eq_downKKRStep (η : BBSConfig) (x : ℕ) :
    (polarizedRiggedConfig .down η (x + 1), ∑ y ∈ Finset.Icc 1 (x + 1), (η y).toNat) =
      downKKRStep
        (polarizedRiggedConfig .down η x, ∑ y ∈ Finset.Icc 1 x, (η y).toNat) x (η (x + 1)) := by
  rw [downKKRStep_def, Finset.sum_Icc_succ_top (by omega)]
  have hadm := polarizedRiggedConfig_isAdmissibleAt .down η x
  cases hη : η (x + 1)
  · rw [ite_eq_right Bool.false_ne_true, Bool.toNat_false, add_zero, shape_polarizedRiggedConfig,
      ← card_interlacingDiag_up]
    have hcard_le : (interlacingDiag .down η x).card ≤ (interlacingDiag .up η x).card :=
      Finset.card_le_card (interlacingDiag_interlacedBy η x).le
    have hdiff := card_interlacingDiag_up_sub_down η x
    by_cases hlt : (interlacingDiag .down η x).card < (interlacingDiag .up η x).card
    · rw [ite_eq_left hlt]
      have hne : interlacingDiag .up η x ≠ interlacingDiag .down η x := fun heq ↦
        lt_irrefl _ (heq ▸ hlt)
      have hk₀ := interlacedDownIndex_eq_maxSingularLen_polarizedRiggedConfig_down hne
      have hseat := isSeat_down_of_interlacedDownIndex_eq_coe hη hk₀
      have hshape : (polarizedRiggedConfig .down η (x + 1)).shape =
          (kkrStep (polarizedRiggedConfig .down η x) x true).shape := by
        rw [shape_polarizedRiggedConfig, interlacingDiag_down_succ, hη,
          ite_eq_right Bool.false_ne_true, hk₀, kkrStep_true_shape hadm,
          shape_polarizedRiggedConfig]
      refine Prod.ext (RiggedConfig.ext hshape fun l ↦ ?_) rfl
      rw [kkrStep_true_riggings hadm l]; dsimp only; simp only [riggings_polarizedRiggedConfig]
      rw [polarizedRiggings_succ_of_isSeat hseat l, ← kkrStep_true_shape hadm, ← hshape,
        shape_polarizedRiggedConfig, ← polarizedVacancy_def]
    · rw [ite_eq_right hlt]
      have hrec : isRecord η (x + 1) = true := by
        rw [isRecord_succ, hη, Bool.not_false, Bool.true_and, decide_eq_true_eq]; omega
      have hall : ∀ m, isSeat m .down η (x + 1) = false := fun m ↦ by
        cases hs : isSeat m .down η (x + 1) <;>
          [rfl; exact absurd ((not_isRecord_of_isSeat hs).symm.trans hrec) Bool.false_ne_true]
      refine Prod.ext (RiggedConfig.ext ?_ fun l ↦ ?_) rfl
      · rw [shape_polarizedRiggedConfig, shape_polarizedRiggedConfig,
          interlacingDiag_succ_of_isRecord .down hrec]
      · rw [riggings_polarizedRiggedConfig, riggings_polarizedRiggedConfig,
          polarizedRiggings_succ_of_forall_isSeat_false hall]
  · rw [ite_eq_left rfl, Bool.toNat_true]
    have hall : ∀ m, isSeat m .down η (x + 1) = false := fun m ↦ by
      cases hs : isSeat m .down η (x + 1) <;>
        [rfl; exact absurd ((eta_eq_false_of_isSeat_down hs).symm.trans hη) Bool.false_ne_true]
    refine Prod.ext (RiggedConfig.ext ?_ fun l ↦ ?_) rfl
    · rw [shape_polarizedRiggedConfig, shape_polarizedRiggedConfig, interlacingDiag_down_succ, hη,
        ite_eq_left rfl]
    · rw [riggings_polarizedRiggedConfig, riggings_polarizedRiggedConfig,
        polarizedRiggings_succ_of_forall_isSeat_false hall]

/-- Non-closure of $(\mu^\downarrow(x), \mathbf{J}^\downarrow(x))$ alone without $N(x)$: explicit
witnesses $\eta_1, \eta_2 \in \Omega_{<\infty}$ and nonexistence of any closed step function. -/
theorem exists_polarizedRiggedConfig_down_not_closed :
    (∃ η₁ η₂ : BBSConfig,
      η₁.HasFiniteBalls ∧ η₂.HasFiniteBalls ∧
        polarizedRiggedConfig .down η₁ 1 = polarizedRiggedConfig .down η₂ 1 ∧
        η₁ 2 = false ∧ η₂ 2 = false ∧
        polarizedRiggedConfig .down η₁ 2 ≠ polarizedRiggedConfig .down η₂ 2) ∧
    ¬ ∃ step : RiggedConfig → ℕ → Bool → RiggedConfig,
      ∀ (η : BBSConfig) (x : ℕ),
        polarizedRiggedConfig .down η (x + 1) =
          step (polarizedRiggedConfig .down η x) x (η (x + 1)) := by
  let η₂ : BBSConfig := fun y ↦ decide (y = 1)
  have hfin₂ : η₂.HasFiniteBalls :=
    BBSConfig.HasFiniteBalls.exists_forall_gt_eq_false.mpr ⟨1, fun y hy ↦ by simp [η₂]; omega⟩
  have hrc₁_1 : polarizedRiggedConfig .down emptyConfig 1 = .empty := by
    simpa [downKKRStep_def] using
      congrArg Prod.fst (polarizedRiggedConfig_down_succ_eq_downKKRStep emptyConfig 0)
  have hrc₂_1 : polarizedRiggedConfig .down η₂ 1 = .empty := by
    simpa [downKKRStep_def, η₂] using
      congrArg Prod.fst (polarizedRiggedConfig_down_succ_eq_downKKRStep η₂ 0)
  have hrc₁_2 : polarizedRiggedConfig .down emptyConfig 2 = .empty := by
    have h2 := congrArg Prod.fst (polarizedRiggedConfig_down_succ_eq_downKKRStep emptyConfig 1)
    rw [hrc₁_1] at h2; simpa [downKKRStep_def] using h2
  have hrc₂_2 : polarizedRiggedConfig .down η₂ 2 = kkrStep .empty 1 true := by
    have hsum₂ : ∑ y ∈ Finset.Icc 1 1, (η₂ y).toNat = 1 := by simp [η₂]
    have h2 := congrArg Prod.fst (polarizedRiggedConfig_down_succ_eq_downKKRStep η₂ 1)
    rw [hrc₂_1, hsum₂] at h2; simpa [downKKRStep_def, η₂] using h2
  have hne : polarizedRiggedConfig .down emptyConfig 2 ≠ polarizedRiggedConfig .down η₂ 2 := by
    intro heq; have hcard := congrArg (fun r ↦ r.shape.card) heq
    rw [hrc₁_2, hrc₂_2, kkrStep_true_shape (RiggedConfig.isAdmissibleAt_empty 1),
      RiggedConfig.maxSingularLen_empty, RiggedConfig.empty_shape] at hcard
    dsimp only [YoungDiagram.incrementCol] at hcard
    rw [PaperLib.YoungDiagram.card_incrementCol (.inl rfl)] at hcard; simp at hcard
  refine ⟨⟨emptyConfig, η₂, hasFiniteBalls_emptyConfig, hfin₂, hrc₁_1.trans hrc₂_1.symm, rfl, rfl,
    hne⟩, fun ⟨step, hstep⟩ ↦ hne (by rw [hstep emptyConfig 1, hstep η₂ 1, hrc₁_1, hrc₂_1]; rfl)⟩


/-- Computing `YoungDiagram.rowLen` from adjacent `colLen` inequalities. -/
theorem rowLen_eq_of_colLen {μ : YoungDiagram} {i r : ℕ}
    (hlo : r = 0 ∨ i < μ.colLen (r - 1)) (hhi : μ.colLen r ≤ i) :
    μ.rowLen i = r := by
  have hle : μ.rowLen i ≤ r := by
    by_contra hgt
    have hmem : (i, r) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.lt_of_not_ge hgt)
    exact not_lt_of_ge hhi (YoungDiagram.mem_iff_lt_colLen.mp hmem)
  rcases hlo with rfl | hlt
  · omega
  · have hpos : 1 ≤ r := by
      by_contra hr0; obtain rfl : r = 0 := by omega
      exact absurd hlt (not_lt_of_ge hhi)
    have hlt_row : r - 1 < μ.rowLen i :=
      YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hlt)
    omega

/-- Explicit `kkrSeq` rigging list in terms of `lastSeatTime` and `seatCount`. -/
theorem riggings_kkrSeq_eq (η : BBSConfig) (x : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (kkrSeq η x).riggings k =
      (List.range (seatMult k .up η x)).map fun j ↦
        (lastSeatTime k .up η x (j + 1) : ℤ) -
          2 * ∑ l ∈ Finset.Icc 1 k,
            (seatCount l .up η (lastSeatTime k .up η x (j + 1)) : ℤ) := by
  rw [riggings_kkrSeq η x hk]
  exact List.map_congr_left fun _ _ ↦ vacancy_shape_kkrSeq η _ k

end Papers.arxiv_2301_00132
