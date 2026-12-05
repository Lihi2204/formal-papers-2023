module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Wang, Guoce Xin, Yingrui Zhang,
   "Inverting the General Order Sweep Map", arXiv:2307.15357v1, https://arxiv.org/abs/2307.15357v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_15357.HPath
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Balanced Increasing Path Diagrams and Full Algorithm $\mathrm{HPath}^{\phi_k^{-1}}$

Formalization of Proposition 6, Corollary 7, full Algorithm $\mathrm{HPath}^{\phi_k^{-1}}$, and
Proposition 12 in Section 2 of Ying Wang, Guoce Xin, and Yingrui Zhang,
*"Inverting the General Order Sweep Map"* (`arXiv:2307.15357v1`), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2307_15357.isDyckPath_vpath_of_isIncreasing_of_isBalanced`: Proposition 6.
- `Papers.arxiv_2307_15357.isDyckPath_osweep_of_isDyckPath`, `isDyckPath_sweep_of_isDyckPath`,
  `osweepDyck`: Corollary 7.
- `Papers.arxiv_2307_15357.hpathDiagram`, `hpath`, `hpathDiagram_isStableDiagram`,
  `hpathDiagram_isIncreasing`, `hpathDiagram_isBalanced`, `pathType_hpath`: full Algorithm
  $\mathrm{HPath}^{\phi_k^{-1}}$ and stabilization invariants.
- `Papers.arxiv_2307_15357.hpath_isDyckPath`, `hib_hpath_eq`, `osweep_hpath_eq_vpath`:
  Proposition 12.

## Source correspondence

- `arXiv:2307.15357v1` (`1_OrderSweepGeneral.tex`), Section 2 (lines 310--458) and Figure 5
  (`VPathDyck.pdf`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_15357

/-! ### 1. V-Paths and Order Sweep Images of Dyck Paths -/

/-- The V-path of any increasing balanced path diagram is a general Dyck path. -/
theorem isDyckPath_vpath_of_isIncreasing_of_isBalanced {N : ℕ} {T : PathDiagram N}
    (hinc : T.IsIncreasing) (hbal : T.IsBalanced) : IsDyckPath T.vpath := by
  rw [isDyckPath_iff]
  obtain ⟨B, hB⟩ := T.exists_bot_bound
  obtain ⟨U, hU⟩ := T.exists_top_bound
  refine ⟨by rw [T.vpath_def, ← T.sum_rowCount_Ico hB hU]; exact Finset.sum_eq_zero fun j _ ↦
    (T.isBalanced_iff.mp hbal) j, fun k ↦ ?_⟩
  by_cases hk0 : (k : ℕ) = 0
  · rw [hk0, prefixSum_zero]
  · let i₀ : Fin N := ⟨(k : ℕ) - 1, by omega⟩
    let j : ℤ := T.rank i₀
    have hIco : Finset.Ico B U = (Finset.Ico B j).disjUnion (Finset.Ico j U)
        (Finset.Ico_disjoint_Ico_consecutive B j U) := by
      rw [Finset.disjUnion_eq_union]
      exact (Finset.Ico_union_Ico_eq_Ico (hB i₀).1 (hU i₀).1).symm
    let L := Finset.univ.filter fun a : Fin N ↦ (a : ℕ) < (k : ℕ)
    let R := Finset.univ.filter fun a : Fin N ↦ ¬ (a : ℕ) < (k : ℕ)
    rw [T.vpath_def, prefixSum_def]
    calc ∑ a ∈ L, T.path a
        = ∑ a ∈ L, ∑ m ∈ Finset.Ico B U, T.arrowRowContrib a m :=
            Finset.sum_congr rfl fun a _ ↦ (T.sum_arrowRowContrib_Ico a (hB a) (hU a)).symm
      _ = ∑ m ∈ Finset.Ico B U, ∑ a ∈ L, T.arrowRowContrib a m := Finset.sum_comm
      _ = (∑ m ∈ Finset.Ico B j, ∑ a ∈ L, T.arrowRowContrib a m) +
            (∑ m ∈ Finset.Ico j U, ∑ a ∈ L, T.arrowRowContrib a m) := by
            rw [hIco, Finset.sum_disjUnion]
      _ ≥ 0 := by
            refine add_nonneg (Finset.sum_nonneg fun m hm ↦ ?_)
              (Finset.sum_nonneg fun m hm ↦ Finset.sum_nonneg fun a ha ↦ ?_)
            · rw [Finset.mem_Ico] at hm
              have hsplit : (∑ a ∈ L, T.arrowRowContrib a m) +
                  (∑ a ∈ R, T.arrowRowContrib a m) = T.rowCount m := by
                rw [T.rowCount_eq_sum_arrowRowContrib]
                exact Finset.sum_filter_add_sum_filter_not Finset.univ
                  (fun a : Fin N ↦ (a : ℕ) < (k : ℕ)) (fun a ↦ T.arrowRowContrib a m)
              have hrow0 := (T.isBalanced_iff.mp hbal) m
              have hR : ∑ a ∈ R, T.arrowRowContrib a m ≤ 0 := Finset.sum_nonpos fun a ha ↦ by
                simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at ha
                have hrank : j ≤ T.rank a :=
                  (T.isIncreasing_iff.mp hinc) (Fin.le_def.mpr (by dsimp [i₀]; omega))
                rw [T.arrowRowContrib_def]
                have hr : ¬ T.HasRedSeg a m := by rw [T.hasRedSeg_iff]; omega
                rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr), zero_sub]
                split_ifs <;> omega
              omega
            · simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at ha
              rw [Finset.mem_Ico] at hm
              have hrank : T.rank a ≤ j :=
                (T.isIncreasing_iff.mp hinc) (Fin.le_def.mpr (by dsimp [i₀]; omega))
              rw [T.arrowRowContrib_def]
              have hb : ¬ T.HasBlueSeg a m := by rw [T.hasBlueSeg_iff]; omega
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hb), sub_zero]
              split_ifs <;> omega

/-- The Order sweep image of any general Dyck path is a general Dyck path. -/
theorem isDyckPath_osweep_of_isDyckPath {N : ℕ} (φ : PermSeq) {D : Fin N → ℤ}
    (hD : IsDyckPath D) : IsDyckPath (osweep φ D) := by
  rw [← vpath_hib φ D]
  exact isDyckPath_vpath_of_isIncreasing_of_isBalanced
    (hib_isIncreasing_of_nonneg_rank φ hD.pathRank_nonneg)
    (hib_isBalanced_of_isFreePath φ hD.isFreePath)

/-- The classical sweep image of a general Dyck path is a general Dyck path. -/
theorem isDyckPath_sweep_of_isDyckPath {N : ℕ} {D : Fin N → ℤ} (hD : IsDyckPath D) :
    IsDyckPath (sweep D) := by
  rw [← osweep_revPermSeq_eq_sweep]
  exact isDyckPath_osweep_of_isDyckPath revPermSeq hD

/-- The Order sweep map restricted as a self-map on `DyckPaths M`. -/
def osweepDyck (φ : PermSeq) {M : Multiset ℤ} (D : DyckPaths M) : DyckPaths M :=
  ⟨osweep φ D.1, by rw [pathType_osweep, D.2.1], isDyckPath_osweep_of_isDyckPath φ D.2.2⟩

@[simp]
theorem osweepDyck_coe (φ : PermSeq) {M : Multiset ℤ} (D : DyckPaths M) :
    (osweepDyck φ D).1 = osweep φ D.1 := by rfl

/-! ### 2. Full Algorithm $\mathrm{HPath}^{\phi_k^{-1}}$ and Right-Inversion Identity -/

/-- Repeated Step 3 iteration of Algorithm $\mathrm{HPath}^{\phi_k^{-1}}$ until `T` becomes
stable (or the rank sum stops decreasing on out-of-domain inputs). -/
def hpathDiagram {N : ℕ} (φInv : PermSeq) (T : PathDiagram N) : PathDiagram N :=
  if IsStableDiagram φInv T then T
  else
    let T' := hpathStep3 φInv T
    if _hdec : (∑ i : Fin N, (T'.rank i).toNat) < ∑ i : Fin N, (T.rank i).toNat then
      hpathDiagram φInv T'
    else T
termination_by ∑ i : Fin N, (T.rank i).toNat
decreasing_by assumption

/-- Full Algorithm $\mathrm{HPath}^{\phi_k^{-1}}$: stabilizes `T` via `hpathDiagram` and reads off
the labeled arrow sequence. -/
def hpath {N : ℕ} (φInv : PermSeq) (T : PathDiagram N) : Fin N → ℤ :=
  let T' := hpathDiagram φInv T
  let st := hpathStep2 φInv T'
  fun i ↦ if hi : i.1 < st.seq.length then T'.path (st.seq[i.1]) else T.path i

/-- When `T` is already stable, `hpathDiagram` returns `T` unchanged. -/
theorem hpathDiagram_eq_self_of_isStableDiagram {N : ℕ} (φInv : PermSeq) {T : PathDiagram N}
    (hstable : IsStableDiagram φInv T) :
    hpathDiagram φInv T = T := by
  conv_lhs => rw [hpathDiagram]; rw [ite_eq_left hstable]

private lemma hpathDiagram_step {N : ℕ} (φInv : PermSeq) {T : PathDiagram N}
    (hnot : ¬ IsStableDiagram φInv T)
    (hdec : (∑ i : Fin N, ((hpathStep3 φInv T).rank i).toNat) < ∑ i : Fin N, (T.rank i).toNat) :
    hpathDiagram φInv T = hpathDiagram φInv (hpathStep3 φInv T) := by
  conv_lhs => rw [hpathDiagram]; rw [ite_eq_right hnot, dite_eq_left hdec]

private lemma hpathDiagram_spec_aux {N : ℕ} (φInv : PermSeq) :
    ∀ m : ℕ, ∀ T : PathDiagram N, (∑ i : Fin N, (T.rank i).toNat) = m →
      T.IsIncreasing → T.IsBalanced → (∀ a : Fin N, 0 ≤ T.rank a) →
      IsStableDiagram φInv (hpathDiagram φInv T) ∧ (hpathDiagram φInv T).IsIncreasing ∧
        (hpathDiagram φInv T).IsBalanced ∧ (∀ a : Fin N, 0 ≤ (hpathDiagram φInv T).rank a) ∧
        (hpathDiagram φInv T).path = T.path := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro T hm hinc hbal hnonneg
    by_cases hstable : IsStableDiagram φInv T
    · rw [hpathDiagram_eq_self_of_isStableDiagram φInv hstable]
      exact ⟨hstable, hinc, hbal, hnonneg, rfl⟩
    · have hdec := hpathStep3_rank_sum_lt φInv hbal hnonneg hstable
      rw [hpathDiagram_step φInv hstable hdec]
      obtain ⟨hs', hi', hb', hn', hp'⟩ := ih (∑ i : Fin N, ((hpathStep3 φInv T).rank i).toNat)
        (hm ▸ hdec) (hpathStep3 φInv T) rfl (hpathStep3_isIncreasing φInv hinc hbal)
        (hpathStep3_isBalanced φInv hbal) (hpathStep3_rank_nonneg φInv hbal hnonneg)
      exact ⟨hs', hi', hb', hn', by simp [hp']⟩

/-- `hpathDiagram` terminates at a stable diagram on increasing balanced nonnegative inputs. -/
theorem hpathDiagram_isStableDiagram {N : ℕ} (φInv : PermSeq) {T : PathDiagram N}
    (hinc : T.IsIncreasing) (hbal : T.IsBalanced) (hnonneg : ∀ a : Fin N, 0 ≤ T.rank a) :
    IsStableDiagram φInv (hpathDiagram φInv T) :=
  (hpathDiagram_spec_aux φInv _ T rfl hinc hbal hnonneg).1

/-- `hpathDiagram` preserves `IsIncreasing`. -/
theorem hpathDiagram_isIncreasing {N : ℕ} (φInv : PermSeq) {T : PathDiagram N}
    (hinc : T.IsIncreasing) (hbal : T.IsBalanced) (hnonneg : ∀ a : Fin N, 0 ≤ T.rank a) :
    (hpathDiagram φInv T).IsIncreasing :=
  (hpathDiagram_spec_aux φInv _ T rfl hinc hbal hnonneg).2.1

/-- `hpathDiagram` preserves `IsBalanced`. -/
theorem hpathDiagram_isBalanced {N : ℕ} (φInv : PermSeq) {T : PathDiagram N}
    (hinc : T.IsIncreasing) (hbal : T.IsBalanced) (hnonneg : ∀ a : Fin N, 0 ≤ T.rank a) :
    (hpathDiagram φInv T).IsBalanced :=
  (hpathDiagram_spec_aux φInv _ T rfl hinc hbal hnonneg).2.2.1

/-- `hpathDiagram` preserves nonnegativity of starting ranks. -/
theorem hpathDiagram_rank_nonneg {N : ℕ} (φInv : PermSeq) {T : PathDiagram N}
    (hinc : T.IsIncreasing) (hbal : T.IsBalanced) (hnonneg : ∀ a : Fin N, 0 ≤ T.rank a) :
    ∀ a : Fin N, 0 ≤ (hpathDiagram φInv T).rank a :=
  (hpathDiagram_spec_aux φInv _ T rfl hinc hbal hnonneg).2.2.2.1

/-- `hpathDiagram` preserves the arrow displacement sequence `T.path`. -/
theorem hpathDiagram_path {N : ℕ} (φInv : PermSeq) {T : PathDiagram N}
    (hinc : T.IsIncreasing) (hbal : T.IsBalanced) (hnonneg : ∀ a : Fin N, 0 ≤ T.rank a) :
    (hpathDiagram φInv T).path = T.path :=
  (hpathDiagram_spec_aux φInv _ T rfl hinc hbal hnonneg).2.2.2.2

/-- `hpathDiagram` preserves `T.vpath`. -/
theorem hpathDiagram_vpath {N : ℕ} (φInv : PermSeq) {T : PathDiagram N}
    (hinc : T.IsIncreasing) (hbal : T.IsBalanced) (hnonneg : ∀ a : Fin N, 0 ≤ T.rank a) :
    (hpathDiagram φInv T).vpath = T.vpath := by
  rw [PathDiagram.vpath_def, PathDiagram.vpath_def, hpathDiagram_path φInv hinc hbal hnonneg]

theorem hpath_def {N : ℕ} (φInv : PermSeq) (T : PathDiagram N) :
    hpath φInv T = fun i ↦
      let T' := hpathDiagram φInv T; let st := hpathStep2 φInv T'
      if hi : i.1 < st.seq.length then T'.path (st.seq[i.1]) else T.path i := by rfl

/-- Evaluation of `hpath` on a stable diagram. -/
theorem hpath_apply_of_isStableDiagram {N : ℕ} (φInv : PermSeq) {T : PathDiagram N}
    (hstable : IsStableDiagram φInv T) (i : Fin N) :
    hpath φInv T i = T.path ((hpathStep2 φInv T).seq[i.1]'(by
      rw [(isStableDiagram_iff φInv T).mp hstable]; exact i.2)) := by
  have hdiag := hpathDiagram_eq_self_of_isStableDiagram φInv hstable
  have hlen : (hpathStep2 φInv (hpathDiagram φInv T)).seq.length = N := by
    rw [hdiag]; exact (isStableDiagram_iff φInv T).mp hstable
  rw [hpath_def]; dsimp only
  rw [dite_eq_left (show i.1 < (hpathStep2 φInv (hpathDiagram φInv T)).seq.length by
    rw [hlen]; exact i.2)]
  congr 1; simp [hdiag]

private noncomputable def seqPerm {N : ℕ} (L : List (Fin N)) (hlen : L.length = N)
    (hnodup : L.Nodup) : Equiv.Perm (Fin N) :=
  Equiv.ofBijective (fun a : Fin N ↦ L[a.1]'(by rw [hlen]; exact a.2))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ hab ↦ Fin.ext (hnodup.getElem_inj_iff.mp hab), rfl⟩)

/-- `hpath` preserves the multiset type of an increasing balanced nonnegative diagram. -/
theorem pathType_hpath {N : ℕ} (φInv : PermSeq) {T : PathDiagram N}
    (hinc : T.IsIncreasing) (hbal : T.IsBalanced) (hnonneg : ∀ a : Fin N, 0 ≤ T.rank a) :
    pathType (hpath φInv T) = pathType T.path := by
  set T' := hpathDiagram φInv T
  have hstable := hpathDiagram_isStableDiagram φInv hinc hbal hnonneg
  have hlen : (hpathStep2 φInv T').seq.length = N := (isStableDiagram_iff φInv T').mp hstable
  have hinv := hpathStep2_inv φInv T'
  let τ : Equiv.Perm (Fin N) := seqPerm (hpathStep2 φInv T').seq hlen hinv.nodup
  have hEq : hpath φInv T = T.path ∘ τ := by
    funext i
    rw [hpath_def]; dsimp only
    rw [dite_eq_left (show i.1 < (hpathStep2 φInv T').seq.length by rw [hlen]; exact i.2)]
    rw [hpathDiagram_path φInv hinc hbal hnonneg]
    rfl
  rw [hEq, pathType_comp_perm]

/-- For any increasing balanced path diagram `T` with nonnegative starting ranks, `hpath φInv T`
is a general Dyck path. -/
theorem hpath_isDyckPath {N : ℕ} (φInv : PermSeq) {T : PathDiagram N}
    (hinc : T.IsIncreasing) (hbal : T.IsBalanced) (hnonneg : ∀ a : Fin N, 0 ≤ T.rank a) :
    IsDyckPath (hpath φInv T) := by
  set T' := hpathDiagram φInv T
  have hstable := hpathDiagram_isStableDiagram φInv hinc hbal hnonneg
  have hlen : (hpathStep2 φInv T').seq.length = N := (isStableDiagram_iff φInv T').mp hstable
  have hdyck := isDyckPath_hpathLabeledPath φInv (hpathDiagram_isBalanced φInv hinc hbal hnonneg)
    (hpathDiagram_rank_nonneg φInv hinc hbal hnonneg)
  let e : Fin N ≃ Fin (hpathStep2 φInv T').seq.length := (Fin.castOrderIso hlen.symm).toEquiv
  have hEq : hpath φInv T = hpathLabeledPath (hpathStep2 φInv T') T' ∘ e := by
    funext i; rw [hpath_def]; dsimp only
    rw [dite_eq_left (show i.1 < (hpathStep2 φInv T').seq.length by rw [hlen]; exact i.2)]
    rw [Function.comp_apply, hpathLabeledPath_apply]; rfl
  rw [hEq, isDyckPath_iff]
  refine ⟨?_, fun i ↦ ?_⟩
  · change (∑ x : Fin N, hpathLabeledPath (hpathStep2 φInv T') T' (e x)) = 0
    rw [e.sum_comp]; exact hdyck.sum_eq_zero
  · have hpref : prefixSum (hpathLabeledPath (hpathStep2 φInv T') T' ∘ e) i.1 =
        prefixSum (hpathLabeledPath (hpathStep2 φInv T') T') i.1 := by
      simp only [prefixSum_def]
      exact Finset.sum_bij (fun q _ ↦ e q) (fun q hq ↦ by simpa [e] using hq)
        (fun _ _ _ _ h ↦ e.injective h) (fun q hq ↦ ⟨e.symm q, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩, e.apply_symm_apply q⟩) (fun _ _ ↦ rfl)
    rw [hpref]; exact hdyck.prefixSum_nonneg i.1

private lemma zeroRankEnum_symm_val {N : ℕ} (D : Fin N → ℤ) (r : Fin N)
    (hr0 : pathRank D r = 0) :
    ((zeroRankEnum D).symm ⟨r, (mem_zeroRankSet D r).mpr hr0⟩ : ℕ) =
      ((zeroRankSet D).filter fun y ↦ y < r).card := by
  have hset : (zeroRankSet D).filter (fun y ↦ y < r) =
      Finset.image (fun m : Fin (zeroRankCard D) ↦ (zeroRankEnum D m).1)
        (Finset.univ.filter fun m : Fin (zeroRankCard D) ↦
          (m : ℕ) < ((zeroRankEnum D).symm ⟨r, (mem_zeroRankSet D r).mpr hr0⟩ : ℕ)) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hy0, hyr⟩
      exact ⟨(zeroRankEnum D).symm ⟨y, hy0⟩,
        Fin.lt_def.mp ((zeroRankEnum D).symm.strictMono (Subtype.mk_lt_mk.mpr hyr)), by simp⟩
    · rintro ⟨m, hm, rfl⟩
      have hmono := (zeroRankEnum D).strictMono (Fin.lt_def.mpr hm)
      rw [(zeroRankEnum D).apply_symm_apply] at hmono; exact ⟨(zeroRankEnum D m).2, hmono⟩
  set k : Fin (zeroRankCard D) := (zeroRankEnum D).symm ⟨r, (mem_zeroRankSet D r).mpr hr0⟩
  have hcard : (Finset.univ.filter fun m : Fin (zeroRankCard D) ↦ (m : ℕ) < k.1).card =
      (Finset.range k.1).card :=
    Finset.card_bij (fun m _ ↦ m.1) (fun m hm ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hm).2)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ⟨⟨m, lt_trans (Finset.mem_range.mp hm) k.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
  change k.1 = ((zeroRankSet D).filter fun y ↦ y < r).card
  rw [hset, Finset.card_image_of_injective _ (fun (a b : Fin (zeroRankCard D)) h ↦
    (zeroRankEnum D).injective (Subtype.ext h))]
  exact (hcard.trans (Finset.card_range k.1)).symm

/-- For any increasing balanced path diagram `T` with nonnegative starting ranks,
`hib φ (hpath φ.inv T) = hpathDiagram φ.inv T`. -/
theorem hib_hpath_eq {N : ℕ} (φ : PermSeq) {T : PathDiagram N}
    (hinc : T.IsIncreasing) (hbal : T.IsBalanced) (hnonneg : ∀ a : Fin N, 0 ≤ T.rank a) :
    hib φ (hpath φ.inv T) = hpathDiagram φ.inv T := by
  classical
  set T' := hpathDiagram φ.inv T; set st := hpathStep2 φ.inv T'; set D := hpath φ.inv T
  have hstable := hpathDiagram_isStableDiagram φ.inv hinc hbal hnonneg
  have hinc' := hpathDiagram_isIncreasing φ.inv hinc hbal hnonneg
  have hnonneg' := hpathDiagram_rank_nonneg φ.inv hinc hbal hnonneg
  have hinv := hpathStep2_inv φ.inv T'
  have hlen : st.seq.length = N := (isStableDiagram_iff φ.inv T').mp hstable
  let τ : Equiv.Perm (Fin N) := seqPerm st.seq hlen hinv.nodup
  have hτ_val : ∀ i : Fin N, τ i = st.seq[i.1]'(by rw [hlen]; exact i.2) := fun _ ↦ rfl
  have hD_eq : ∀ i : Fin N, D i = T'.path (τ i) := fun i ↦ by
    change hpath φ.inv T i = T'.path (st.seq[i.1]'(by rw [hlen]; exact i.2))
    rw [hpath_def]; dsimp only
    rw [dite_eq_left (show i.1 < st.seq.length by rw [hlen]; exact i.2)]
  have hD_dyck := hpath_isDyckPath φ.inv hinc hbal hnonneg
  have hrank_D : ∀ i : Fin N, pathRank D i = T'.rank (τ i) := fun i ↦ by
    rw [hD_dyck.pathRank_eq_prefixSum, prefixSum_def]
    have hi_len : i.1 < st.seq.length := by rw [hlen]; exact i.2
    have hsum : (∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ (q : ℕ) < (i : ℕ)), D q) =
        ∑ q : Fin i.1, T'.path (st.seq[q.1]'(lt_trans q.2 hi_len)) :=
      Finset.sum_bij (fun q hq ↦ ⟨q.1, (Finset.mem_filter.mp hq).2⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun q _ ↦ ⟨⟨q.1, lt_trans q.2 i.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩, rfl⟩)
        (fun q _ ↦ hD_eq q)
    rw [hsum]; exact hpath_prefix_path_sum T' st.seq hinv.rank_head hinv.rank_succ i.1 hi_len
  have hcard_eq : zeroRankCard D = zeroStartCard T' := by
    rw [zeroRankCard_def, zeroStartCard_def]
    refine Finset.card_bij (fun p _ ↦ τ p) (fun p hp ↦
        (mem_zeroStartSet T' _).mpr ((hrank_D p).symm.trans ((mem_zeroRankSet D p).mp hp)))
      (fun _ _ _ _ h ↦ τ.injective h) (fun x hx ↦ ?_)
    refine ⟨τ.symm x, (mem_zeroRankSet D _).mpr ((hrank_D (τ.symm x)).trans ?_),
      τ.apply_symm_apply x⟩
    rw [τ.apply_symm_apply]
    exact (mem_zeroStartSet T' x).mp hx
  have hstrict : StrictMono (osweepKey φ D ∘ τ.symm) := fun a b hab ↦ by
    let p := τ.symm a; let q := τ.symm b
    have hτp := τ.apply_symm_apply a; have hτq := τ.apply_symm_apply b
    have hrp : pathRank D p = T'.rank a := by rw [hrank_D p, hτp]
    have hrq : pathRank D q = T'.rank b := by rw [hrank_D q, hτq]
    have hrank_le : T'.rank a ≤ T'.rank b := (T'.isIncreasing_iff.mp hinc') hab.le
    rw [Function.comp_apply, Function.comp_apply, osweepKey_def, osweepKey_def,
      sweepRankGroup_of_nonneg (by rw [hrp]; exact hnonneg' a),
      sweepRankGroup_of_nonneg (by rw [hrq]; exact hnonneg' b)]
    refine Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, Prod.Lex.lt_iff.mpr ?_⟩)
    rcases lt_or_eq_of_le hrank_le with hlt | heq
    · exact Or.inl (by change pathRank D p < pathRank D q; rw [hrp, hrq]; exact hlt)
    · refine Or.inr ⟨by change pathRank D p = pathRank D q; rw [hrp, hrq, heq], ?_⟩
      dsimp only [ofLex_toLex]
      have hp_lt : p.1 < st.seq.length := by rw [hlen]; exact p.2
      have hq_lt : q.1 < st.seq.length := by rw [hlen]; exact q.2
      have hsp : st.seq[p.1]'hp_lt = a := (hτ_val p).symm.trans hτp
      have hsq : st.seq[q.1]'hq_lt = b := (hτ_val q).symm.trans hτq
      by_cases ha0 : T'.rank a = 0
      · have hp0 : pathRank D p = 0 := hrp.trans ha0
        have hq0 : pathRank D q = 0 := hrq.trans (heq.symm.trans ha0)
        rw [dite_eq_left hp0, dite_eq_left hq0]
        obtain ⟨hltp, hpickp⟩ := hinv.zero_pick p.1 hp_lt (hsp.symm ▸ ha0)
        obtain ⟨hltq, hpickq⟩ := hinv.zero_pick q.1 hq_lt (hsq.symm ▸ heq.symm.trans ha0)
        rw [hsp] at hpickp; rw [hsq] at hpickq
        have hep_lt : φ.inv (zeroStartCard T') ⟨_, hltp⟩ < φ.inv (zeroStartCard T') ⟨_, hltq⟩ :=
          (zeroStartEnum T').strictMono.lt_iff_lt.mp
            (Subtype.coe_lt_coe.mp (by rw [← hpickp, ← hpickq]; exact hab))
        have hidx_eq : ∀ (r : Fin N) (hr0 : pathRank D r = 0),
            ((zeroRankEnum D).symm ⟨r, (mem_zeroRankSet D r).mpr hr0⟩ : ℕ) =
              ((st.seq.take r.1).filter fun x ↦ decide (T'.rank x = 0)).length := fun r hr0 ↦ by
          rw [zeroRankEnum_symm_val D r hr0]
          have hr_len : r.1 < st.seq.length := by rw [hlen]; exact r.2
          have htake_len : (st.seq.take r.1).length = r.1 := List.length_take_of_le hr_len.le
          rw [← List.toFinset_card_of_nodup ((hinv.nodup.sublist (List.take_sublist _ _)).filter _)]
          refine Finset.card_bij (fun y _ ↦ τ y)
            (fun y hy ↦ by
              rw [Finset.mem_filter, mem_zeroRankSet, hrank_D, hτ_val y] at hy
              rw [List.mem_toFinset, List.mem_filter, hτ_val y]
              refine ⟨?_, by simpa using hy.1⟩
              have hy_len : y.1 < st.seq.length := by rw [hlen]; exact y.2
              have hget : (st.seq.take r.1)[y.1]'(by rw [htake_len]; exact hy.2) =
                  st.seq[y.1]'hy_len := List.getElem_take
              rw [← hget]; exact List.getElem_mem _)
            (fun _ _ _ _ h ↦ τ.injective h) (fun x hx ↦ by
              rw [List.mem_toFinset, List.mem_filter] at hx
              obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx.1
              have hk_lt : k < r.1 := htake_len ▸ hk
              have hget : (st.seq.take r.1)[k]'hk = st.seq[k]'(lt_trans hk_lt hr_len) :=
                List.getElem_take
              exact ⟨⟨k, lt_trans hk_lt r.2⟩, by
                rw [Finset.mem_filter, mem_zeroRankSet, hrank_D, hτ_val, ← hget]
                exact ⟨by simpa using hx.2, hk_lt⟩, by rw [hτ_val, ← hget]⟩)
        have hcast : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (x : Fin k₂) (y : Fin k₁),
            y.1 = x.1 → ((φ k₁).symm y : ℕ) = ((φ.inv k₂) x : ℕ) := by
          rintro k _ rfl x y hy; rw [Fin.ext hy, PermSeq.inv_apply]
        rw [hcast _ _ hcard_eq ⟨_, hltp⟩ _ (hidx_eq p hp0),
          hcast _ _ hcard_eq ⟨_, hltq⟩ _ (hidx_eq q hq0)]
        exact Fin.lt_def.mp hep_lt
      · have hp0 : pathRank D p ≠ 0 := by rw [hrp]; exact ha0
        have hq0 : pathRank D q ≠ 0 := by rw [hrq, ← heq]; exact ha0
        rw [dite_eq_right hp0, dite_eq_right hq0]
        have hqp : q < p := by
          by_contra hle; rcases eq_or_lt_of_le (le_of_not_gt hle) with hp_eq_q | hp_lt_q
          · have hpeq : a = b := by rw [← hτp, ← hτq]; exact congrArg τ hp_eq_q
            exact absurd hpeq (ne_of_lt hab)
          · have hmem := hinv.step_max p.1 hp_lt (hsp.symm ▸ ha0) b (hsp.symm ▸ hab)
              (by rw [hsp]; exact heq.symm)
            obtain ⟨r, hr_lt, hreq⟩ := List.mem_iff_getElem.mp hmem
            have hr_take : r < p.1 := by
              rw [List.length_take] at hr_lt; exact lt_of_lt_of_le hr_lt (Nat.min_le_left _ _)
            have hget : (st.seq.take p.1)[r]'hr_lt = st.seq[r]'(lt_trans hr_take hp_lt) :=
              List.getElem_take
            rw [hget, ← hsq] at hreq
            have hrq_eq := hinv.nodup.getElem_inj_iff.mp hreq; omega
        exact Fin.lt_def.mpr (Fin.rev_lt_rev.mpr hqp)
  have hperm : osweepPerm φ D = τ.symm := (eq_osweepPerm_of_strictMono hstrict).symm
  ext i
  · rw [hib_path, osweep_apply, hperm, hD_eq (τ.symm i), τ.apply_symm_apply i]
  · rw [hib_rank, hperm, hrank_D (τ.symm i), τ.apply_symm_apply i]

/-- For any increasing balanced path diagram `T` with nonnegative starting ranks,
`osweep φ (hpath φ.inv T) = T.vpath`. -/
theorem osweep_hpath_eq_vpath {N : ℕ} (φ : PermSeq) {T : PathDiagram N}
    (hinc : T.IsIncreasing) (hbal : T.IsBalanced) (hnonneg : ∀ a : Fin N, 0 ≤ T.rank a) :
    osweep φ (hpath φ.inv T) = T.vpath := by
  calc osweep φ (hpath φ.inv T)
      = (hib φ (hpath φ.inv T)).vpath := (vpath_hib φ _).symm
    _ = (hpathDiagram φ.inv T).vpath := by rw [hib_hpath_eq φ hinc hbal hnonneg]
    _ = T.vpath := hpathDiagram_vpath φ.inv hinc hbal hnonneg

end Papers.arxiv_2307_15357
