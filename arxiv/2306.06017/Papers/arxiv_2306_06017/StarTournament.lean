module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Elise Dettling, Darren B. Parker, "The
   Lights Out Game on Directed Graphs", arXiv:2306.06017, https://arxiv.org/abs/2306.06017v1, DOI:
   https://doi.org/10.2140/involve.2026.19.33. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06017.FeedbackInterval

/-!
# Winnability in Strongly Connected Tournaments with Directed-Star Feedback Arc Sets

This module formalizes the repaired directed-star tournament winnability theorem from Section 5
of T. Elise Dettling and Darren B. Parker, *The Lights Out Game on Directed
Graphs* (`arXiv:2306.06017v1`), together with two non-degenerate $7$-vertex strongly connected
tournament witnesses illustrating sensitivity to feedback-interval splitting versus merging,
verified under standard Lean axioms inside `namespace Papers.arxiv_2306_06017`.

## Main declarations

- `Papers.arxiv_2306_06017.isAlwaysWinnable_iff_gcd_feedbackIntervalCount_eq_one`,
  `Papers.arxiv_2306_06017.isAlwaysWinnable_iff_gcd_eq_one_of_feedbackIntervalCount_eq`
- `Papers.arxiv_2306_06017.starSplitArcSetFinSeven`,
  `Papers.arxiv_2306_06017.starSplitTournamentFinSeven`,
  `Papers.arxiv_2306_06017.feedbackIntervalCount_starSplitTournamentFinSeven`,
  `Papers.arxiv_2306_06017.starSplitTournamentFinSeven_witness`
- `Papers.arxiv_2306_06017.starMergedArcSetFinSeven`,
  `Papers.arxiv_2306_06017.starMergedTournamentFinSeven`,
  `Papers.arxiv_2306_06017.feedbackIntervalCount_starMergedTournamentFinSeven`,
  `Papers.arxiv_2306_06017.starMergedTournamentFinSeven_witness`

## Source correspondence

- `Dettling-Parker_arXiv.tex` (`arXiv:2306.06017v1`):
  - Section 5, Theorem 5.4 (`lines 351–411`):
    `isAlwaysWinnable_iff_gcd_feedbackIntervalCount_eq_one`,
    `isAlwaysWinnable_iff_gcd_eq_one_of_feedbackIntervalCount_eq`.
  - Section 6, Remark on ordering sensitivity (`line 419`):
    `starSplitTournamentFinSeven_witness`, `starMergedTournamentFinSeven_witness`.

## Formalization Notes

1. **Theorem 5.4 (`Dettling-Parker_arXiv.tex`, lines 351–353, `arXiv:2306.06017v1`) tournament
   hypothesis omission**: Line 351 states "strongly connected digraph" rather than "strongly
   connected tournament" (refuted on `Fin 4` by `errata_thm_five_four_counterexample` in
   `Papers/arxiv_2306_06017/DirectedStar.lean`). Adding `hD : D.IsTournament` yields the sharp
   characterization `isAlwaysWinnable_iff_gcd_feedbackIntervalCount_eq_one` for all `(s, t)`-stars.
-/

public section

namespace Papers.arxiv_2306_06017

open Digraph Finset Function Relation
open scoped Matrix

/-! ### 1. Toggle Action and Lifting Lemmas for Directed-Star Tournaments -/

section StarTournamentHelpers
variable {V : Type*}

private lemma applyToggles_eq_add_applyToggles_zero [Fintype V] (D : Digraph V) {k : ℕ}
    (x lam : V → ZMod k) : applyToggles D x lam = lam + applyToggles D x 0 := by
  rw [applyToggles_eq_add_vecMul, applyToggles_eq_add_vecMul, zero_add]

private lemma applyToggles_add_zero [Fintype V] (D : Digraph V) {k : ℕ} (x y : V → ZMod k) :
    applyToggles D (x + y) 0 = applyToggles D x 0 + applyToggles D y 0 := by
  rw [applyToggles_add, applyToggles_eq_add_applyToggles_zero]

private lemma applyToggles_sum_zero [Fintype V] {ι : Type*} (D : Digraph V) {k : ℕ}
    (s : Finset ι) (f : ι → V → ZMod k) :
    applyToggles D (∑ i ∈ s, f i) 0 = ∑ i ∈ s, applyToggles D (f i) 0 := by
  classical
  induction s using Finset.induction_on <;> simp [applyToggles_add_zero, *]

private lemma applyToggles_single_zero_of_iff [Fintype V] [DecidableEq V] {D : Digraph V} {k : ℕ}
    {u w : V} {P : Prop} [Decidable P] (hiff : (u = w ∨ D.Adj u w) ↔ P) (val : ZMod k) :
    applyToggles D (Pi.single u val) 0 w = if P then val else 0 := by
  classical
  by_cases hP : P <;> simp [applyToggles_single, hiff, hP]

private lemma isUnit_iff_forall_exists_mulVec_eq_neg {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] (A : Matrix n n R) :
    IsUnit A ↔ ∀ b : n → R, ∃ x : n → R, A *ᵥ x = -b := by
  refine ⟨fun ⟨u, hu⟩ b ↦ ⟨(↑u⁻¹ : Matrix n n R) *ᵥ (-b), ?_⟩, fun h ↦ ?_⟩
  · rw [← hu, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  · have hex : ∀ j : n, ∃ x : n → R, A *ᵥ x = Pi.single j 1 := fun j ↦ by
      simpa only [neg_neg] using h (-Pi.single j 1)
    let B : Matrix n n R := Matrix.of fun i j ↦ Classical.choose (hex j) i
    have hAB : A * B = 1 := by
      ext i j; change (A *ᵥ Classical.choose (hex j)) i = (1 : Matrix n n R) i j
      rw [Classical.choose_spec (hex j), Pi.single_apply, Matrix.one_apply, eq_comm]
    exact (Matrix.isUnit_iff_isUnit_det A).mpr
      (.of_mul_eq_one B.det (by rw [← Matrix.det_mul, hAB, Matrix.det_one]))

private lemma star_eq_or_adj_iff [Fintype V] {D : Digraph V} (hD : D.IsTournament)
    {σ : Fin (Fintype.card V) ≃ V} {S : Set (V × V)} (hS : feedbackArcSetOf D σ = S)
    {c : Fin (Fintype.card V)} {W U : Set (Fin (Fintype.card V))}
    (hW_gap : ∀ w ∈ W, (w : ℕ) + 2 ≤ (c : ℕ)) (hU_gap : ∀ u ∈ U, (c : ℕ) + 2 ≤ (u : ℕ))
    (hS_iff : ∀ x y : V, (x, y) ∈ S ↔ (σ.symm x ∈ U ∧ y = σ c) ∨ (x = σ c ∧ σ.symm y ∈ W))
    (j : Fin (Fintype.card V)) :
    (∀ i ∈ W, (σ i = σ j ∨ D.Adj (σ i) (σ j)) ↔ (i ≤ j ∧ j ≠ c)) ∧
    (∀ i, ((i < c ∧ i ∉ W) ∨ (c < i ∧ i ∉ U)) → ((σ i = σ j ∨ D.Adj (σ i) (σ j)) ↔ i ≤ j)) ∧
    ((σ c = σ j ∨ D.Adj (σ c) (σ j)) ↔ (j ∈ W ∨ j = c ∨ (c < j ∧ j ∉ U))) ∧
    (∀ i ∈ U, (σ i = σ j ∨ D.Adj (σ i) (σ j)) ↔ (j = c ∨ i ≤ j)) := by
  have hmem : ∀ a b, (σ a, σ b) ∈ S ↔ (a ∈ U ∧ b = c) ∨ (a = c ∧ b ∈ W) := fun a b ↦ by
    rw [hS_iff]; simp [σ.injective.eq_iff]
  have hbase : ∀ i : Fin (Fintype.card V), (σ i = σ j ∨ D.Adj (σ i) (σ j)) ↔
      i = j ∨ (i < j ∧ ¬ ((j ∈ U ∧ i = c) ∨ (j = c ∧ i ∈ W))) ∨
        (j < i ∧ ((i ∈ U ∧ j = c) ∨ (i = c ∧ j ∈ W))) := fun i ↦ by
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hne : σ i ≠ σ j := σ.injective.ne hij.ne
      have hadj : D.Adj (σ i) (σ j) ↔ (σ j, σ i) ∉ S := by
        rw [hD.adj_iff_not_adj hne, ← hS, apply_mem_feedbackArcSetOf_iff]; simp [hij]
      simp [hij, hij.ne, not_lt_of_gt hij, hne, hadj, hmem]
    · simp
    · have hne : σ i ≠ σ j := σ.injective.ne hji.ne'
      have hadj : D.Adj (σ i) (σ j) ↔ (σ i, σ j) ∈ S := by
        rw [← hS, apply_mem_feedbackArcSetOf_iff]; simp [hji]
      simp [hji, hji.ne', not_lt_of_gt hji, hne, hadj, hmem]
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, ?_, fun i hi ↦ ?_⟩
  · rw [hbase i]
    have hi_ne_c : i ≠ c := fun h ↦ by have := hW_gap i hi; subst h; omega
    have hi_not_U : i ∉ U := fun hU ↦ by have := hW_gap i hi; have := hU_gap i hU; omega
    simp only [hi, hi_ne_c, hi_not_U, false_and, and_false, and_true, false_or, or_false,
      le_iff_eq_or_lt]
    exact ⟨fun h ↦ h.elim (fun hEq ↦ ⟨.inl hEq, hEq ▸ hi_ne_c⟩) fun ⟨hlt, hjc⟩ ↦ ⟨.inr hlt, hjc⟩,
      fun ⟨hle, hjc⟩ ↦ hle.elim .inl fun hlt ↦ .inr ⟨hlt, hjc⟩⟩
  · rw [hbase i]
    have hi_ne_c : i ≠ c := hi.elim (fun h ↦ h.1.ne) (fun h ↦ h.1.ne')
    have hi_not_W : i ∉ W := hi.elim And.right fun h hW ↦ by
      have := hW_gap i hW; have : (c : ℕ) < (i : ℕ) := h.1; omega
    have hi_not_U : i ∉ U := hi.elim (fun h hU ↦ by
      have := hU_gap i hU; have : (i : ℕ) < (c : ℕ) := h.1; omega) And.right
    simp [hi_ne_c, hi_not_W, hi_not_U, le_iff_eq_or_lt]
  · rw [hbase c]
    have hc_not_W : c ∉ W := fun hW ↦ by have := hW_gap c hW; omega
    have hc_not_U : c ∉ U := fun hU ↦ by have := hU_gap c hU; omega
    have hw_lt : j ∈ W → j < c := fun hjW ↦ by have := hW_gap j hjW; rw [Fin.lt_def]; omega
    simp only [hc_not_W, hc_not_U, false_and, and_false, and_true, true_and, false_or, or_false,
      eq_comm (a := c) (b := j)]
    exact ⟨fun h ↦ h.elim (.inr ∘ .inl) fun h' ↦ h'.elim (.inr ∘ .inr) fun ⟨_, hjW⟩ ↦ .inl hjW,
      fun h ↦ h.elim (fun hjW ↦ .inr (.inr ⟨hw_lt hjW, hjW⟩))
        fun h' ↦ h'.elim .inl (.inr ∘ .inl)⟩
  · rw [hbase i]
    have hc_lt_i : c < i := by have := hU_gap i hi; rw [Fin.lt_def]; omega
    have hi_not_W : i ∉ W := fun hW ↦ by have := hU_gap i hi; have := hW_gap i hW; omega
    simp only [hi, hc_lt_i.ne', hi_not_W, false_and, and_false, true_and, or_self,
      not_false_eq_true, and_true, or_false, le_iff_eq_or_lt]
    exact ⟨fun h ↦ h.elim (.inr ∘ .inl) fun h' ↦ h'.elim (.inr ∘ .inr) fun ⟨_, hjc⟩ ↦ .inl hjc,
      fun h ↦ h.elim (fun hjc ↦ .inr (.inr ⟨hjc ▸ hc_lt_i, hjc⟩))
        fun hle ↦ hle.elim .inl (.inr ∘ .inl)⟩

private lemma exists_centerTailToggle [Fintype V] {D : Digraph V} (hD : D.IsTournament)
    (hsc : D.IsStronglyConnected) (hnt : Nontrivial V) (hcard3 : 3 ≤ Fintype.card V)
    {σ : Fin (Fintype.card V) ≃ V} {S : Set (V × V)} (hS : feedbackArcSetOf D σ = S)
    {c : Fin (Fintype.card V)} {W U : Set (Fin (Fintype.card V))}
    (hW_gap : ∀ w ∈ W, (w : ℕ) + 2 ≤ (c : ℕ)) (hU_gap : ∀ u ∈ U, (c : ℕ) + 2 ≤ (u : ℕ))
    (hS_iff : ∀ x y : V, (x, y) ∈ S ↔ (σ.symm x ∈ U ∧ y = σ c) ∨ (x = σ c ∧ σ.symm y ∈ W))
    (htail : ∀ x : V, IsTailFeedbackVertex S x ↔ (W.Nonempty ∧ x = σ c) ∨ σ.symm x ∈ U)
    {s : ℕ} {p d : Fin s → Fin (Fintype.card V)} (hpd_le : ∀ j, p j ≤ d j)
    (hpd_mem : ∀ j t, p j ≤ t → t ≤ d j → t ∈ U)
    (hd_right : ∀ j (k : Fin (Fintype.card V)), (d j : ℕ) + 1 = (k : ℕ) → k ∉ U)
    (hU_gap_int : ∀ i j, i < j → (d i : ℕ) + 2 ≤ (p j : ℕ))
    (hU_iff : ∀ t, t ∈ U ↔ ∃ j, p j ≤ t ∧ t ≤ d j) (k : ℕ) :
    ∃ centerTailToggle : ZMod k → V → ZMod k,
      (∀ xc, centerTailToggle xc (σ c) = xc) ∧
      (∀ xc w, w ∈ W → centerTailToggle xc (σ w) = 0) ∧
      (∀ xc, applyToggles D (centerTailToggle xc) 0 (σ c) = ((s + 1 : ℕ) : ZMod k) * xc) ∧
      (∀ xc j, j ∈ W → applyToggles D (centerTailToggle xc) 0 (σ j) = xc) ∧
      (∀ xc j, j ≠ c → j ∉ W → applyToggles D (centerTailToggle xc) 0 (σ j) = 0) := by
  classical
  have hAdj := star_eq_or_adj_iff hD hS hW_gap hU_gap hS_iff
  let jMax : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
  have htail_max : IsTailFeedbackVertex S (σ jMax) :=
    hS ▸ @isTailFeedbackVertex_of_succ_eq_card V _ hnt D hsc σ jMax (by simp [jMax]; omega)
  rcases eq_or_ne s 0 with rfl | hs_ne
  · have hjMax_eq_c : jMax = c := by
      rcases (htail (σ jMax)).mp htail_max with ⟨_, hEq⟩ | hU
      · exact σ.injective hEq
      · obtain ⟨m, _⟩ := (hU_iff jMax).mp (by simpa using hU); exact m.elim0
    have hnot_gt_c : ∀ j : Fin (Fintype.card V), ¬ c < j := fun j ↦ by
      have := j.isLt; rw [Fin.lt_def, ← hjMax_eq_c]; simp [jMax]; omega
    let ct0 : ZMod k → V → ZMod k := fun xc ↦ Pi.single (σ c) xc
    refine ⟨ct0, fun xc ↦ by simp [ct0],
      fun xc w hw ↦ by
        simp [ct0, σ.injective.ne fun hwc : w = c ↦ by have := hW_gap w hw; subst hwc; omega],
      fun xc ↦ by dsimp [ct0]; rw [applyToggles_single_zero_of_iff (hAdj c).2.2.1]; simp,
      fun xc j hjW ↦ by
        dsimp [ct0]; rw [applyToggles_single_zero_of_iff (hAdj j).2.2.1]; simp [hjW],
      fun xc j hjc hjW ↦ by
        dsimp [ct0]; rw [applyToggles_single_zero_of_iff (hAdj j).2.2.1]
        simp [hjc, hjW, hnot_gt_c j]⟩
  · let j0 : Fin s := ⟨0, Nat.pos_of_ne_zero hs_ne⟩
    let jLast : Fin s := ⟨s - 1, by omega⟩
    have hc_add_two : (c : ℕ) + 2 ≤ Fintype.card V :=
      (hU_gap (p j0) (hpd_mem j0 (p j0) le_rfl (hpd_le j0))).trans (p j0).isLt.le
    let cNext : Fin (Fintype.card V) := ⟨(c : ℕ) + 1, by omega⟩
    have hc_lt_next : c < cNext := by rw [Fin.lt_def]; simp [cNext]
    have hcNext_not_U : cNext ∉ U := fun hU ↦ by have := hU_gap cNext hU; simp [cNext] at this
    have hjMax_U : jMax ∈ U := by
      rcases (htail (σ jMax)).mp htail_max with ⟨_, hEq⟩ | hU
      · exfalso; have := congrArg Fin.val (σ.injective hEq); simp [jMax] at this; omega
      · simpa using hU
    have hd_last : (d jLast : ℕ) + 1 = Fintype.card V := by
      obtain ⟨m, _, hjm⟩ := (hU_iff jMax).mp hjMax_U
      have hm_le : m ≤ jLast := by rw [Fin.le_def]; simp [jLast]; have := m.isLt; omega
      rcases eq_or_lt_of_le hm_le with rfl | hlt
      · have := (d jLast).isLt; have : Fintype.card V - 1 ≤ (d jLast : ℕ) := hjm; omega
      · exfalso; have := hU_gap_int m jLast hlt; have : (p jLast : ℕ) ≤ (d jLast : ℕ) := hpd_le _
        have := (d jLast).isLt; have : Fintype.card V - 1 ≤ (d m : ℕ) := hjm; omega
    have hq_bound : ∀ m : Fin s, (m : ℕ) + 1 < s → (d m : ℕ) + 1 < Fintype.card V := fun m hm ↦ by
      have := hU_gap_int m ⟨(m : ℕ) + 1, hm⟩ (by rw [Fin.lt_def]; simp)
      have := (p ⟨(m : ℕ) + 1, hm⟩).isLt; omega
    let tailBlock : Fin s → ZMod k → V → ZMod k := fun m xc ↦
      if hm : (m : ℕ) + 1 < s then
        Pi.single (σ (p m)) xc + Pi.single (σ ⟨(d m : ℕ) + 1, hq_bound m hm⟩) (-xc)
      else Pi.single (σ (p m)) xc
    let ct : ZMod k → V → ZMod k := fun xc ↦
      (Pi.single (σ c) xc + Pi.single (σ cNext) (-xc)) + ∑ m : Fin s, tailBlock m xc
    have hval_le_c : ∀ xc (idx : Fin (Fintype.card V)), idx ≤ c →
        ct xc (σ idx) = if idx = c then xc else 0 := fun xc idx hle ↦ by
      have hle_val : (idx : ℕ) ≤ (c : ℕ) := hle
      have hne_next : σ idx ≠ σ cNext := σ.injective.ne fun h ↦ by
        have := congrArg Fin.val h; simp [cNext] at this; omega
      have hsum0 : (∑ m : Fin s, tailBlock m xc) (σ idx) = 0 := by
        rw [Finset.sum_apply]; refine Finset.sum_eq_zero fun m _ ↦ ?_
        have hc_pm := hU_gap (p m) (hpd_mem m (p m) le_rfl (hpd_le m))
        have hne_p : σ idx ≠ σ (p m) := σ.injective.ne fun h ↦ by have := congrArg Fin.val h; omega
        by_cases hm : (m : ℕ) + 1 < s
        · have : (p m : ℕ) ≤ (d m : ℕ) := hpd_le m
          have hne_q : σ idx ≠ σ ⟨(d m : ℕ) + 1, hq_bound m hm⟩ := σ.injective.ne fun h ↦ by
            have := congrArg Fin.val h; simp at this; omega
          simp [tailBlock, hm, hne_p, hne_q]
        · simp [tailBlock, hm, hne_p]
      simp [ct, hsum0, Pi.single_eq_of_ne hne_next, Pi.single_apply, σ.injective.eq_iff]
    have htail_app : ∀ xc (m : Fin s) (j : Fin (Fintype.card V)),
        applyToggles D (tailBlock m xc) 0 (σ j) =
          if j = c then xc else if p m ≤ j ∧ j ≤ d m then xc else 0 := fun xc m j ↦ by
      have hpm_U : p m ∈ U := hpd_mem m (p m) le_rfl (hpd_le m)
      have hc_pm := hU_gap (p m) hpm_U
      have hpm_le_dm : (p m : ℕ) ≤ (d m : ℕ) := hpd_le m
      by_cases hm : (m : ℕ) + 1 < s
      · simp only [tailBlock, hm, ↓reduceDIte]
        let qm : Fin (Fintype.card V) := ⟨(d m : ℕ) + 1, hq_bound m hm⟩
        have hc_lt_qm : c < qm := by rw [Fin.lt_def]; simp [qm]; omega
        rw [applyToggles_add_zero, Pi.add_apply,
          applyToggles_single_zero_of_iff ((hAdj j).2.2.2 (p m) hpm_U),
          applyToggles_single_zero_of_iff ((hAdj j).2.1 qm (.inr ⟨hc_lt_qm, hd_right m qm rfl⟩))]
        rcases eq_or_ne j c with rfl | hjc
        · simp [hc_lt_qm.not_ge]
        · have hqm_iff : qm ≤ j ↔ ¬ j ≤ d m := by rw [Fin.le_def, Fin.le_def]; simp [qm]
          by_cases hpj : p m ≤ j
          · by_cases hjd : j ≤ d m <;> simp [hjc, hpj, hjd, hqm_iff]
          · simp [hjc, hpj, hqm_iff, show j ≤ d m from (le_of_not_ge hpj).trans (hpd_le m)]
      · simp only [tailBlock, hm, ↓reduceDIte]
        rw [applyToggles_single_zero_of_iff ((hAdj j).2.2.2 (p m) hpm_U)]
        have hm_eq : m = jLast := Fin.ext (by simp [jLast]; have := m.isLt; omega)
        subst hm_eq; have hj_le_d : j ≤ d jLast := by rw [Fin.le_def]; have := j.isLt; omega
        by_cases hjc : j = c <;> simp [hjc, hj_le_d]
    have hexpand : ∀ xc (j : Fin (Fintype.card V)), applyToggles D (ct xc) 0 (σ j) =
        (if j ∈ W ∨ j = c ∨ (c < j ∧ j ∉ U) then xc else 0) + (if c < j then -xc else 0) +
          ∑ m : Fin s, if j = c then xc else if p m ≤ j ∧ j ≤ d m then xc else 0 := fun xc j ↦ by
      simp only [ct]; rw [applyToggles_add_zero, applyToggles_add_zero, applyToggles_sum_zero]
      simp only [Pi.add_apply, Finset.sum_apply, htail_app]
      rw [applyToggles_single_zero_of_iff (hAdj j).2.2.1,
        applyToggles_single_zero_of_iff ((hAdj j).2.1 cNext (.inr ⟨hc_lt_next, hcNext_not_U⟩))]
      have hcNext_le : cNext ≤ j ↔ c < j := by rw [Fin.le_def, Fin.lt_def]; simp [cNext]
      simp only [hcNext_le]
    refine ⟨ct, fun xc ↦ by simpa using hval_le_c xc c le_rfl,
      fun xc w hw ↦ by
        have := hW_gap w hw; simpa [show w ≠ c from fun h ↦ by subst h; omega] using
          hval_le_c xc w (by rw [Fin.le_def]; omega),
      fun xc ↦ by
        rw [hexpand]; simp only [or_true, true_or, ↓reduceIte, lt_irrefl, add_zero,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
          Nat.cast_one]; ring,
      fun xc j hjW ↦ ?_, fun xc j hjc hjW ↦ ?_⟩
    · rw [hexpand]; have := hW_gap j hjW
      simp [hjW, show j ≠ c from fun h ↦ by subst h; omega, show ¬ c < j by rw [Fin.lt_def]; omega,
        show ∀ m : Fin s, ¬ (p m ≤ j ∧ j ≤ d m) from fun m ⟨h1, h2⟩ ↦ by
          have := hU_gap j (hpd_mem m j h1 h2); omega]
    · rw [hexpand]
      by_cases hjU : j ∈ U
      · have hc_lt_j : c < j := by rw [Fin.lt_def]; have := hU_gap j hjU; omega
        obtain ⟨m₀, hm₀1, hm₀2⟩ := (hU_iff j).mp hjU
        have hsum_U : (∑ m : Fin s,
            if j = c then xc else if p m ≤ j ∧ j ≤ d m then xc else 0) = xc := by
          rw [Finset.sum_eq_single m₀]
          · simp [hjc, hm₀1, hm₀2]
          · intro m _ hne
            have hnot : ¬ (p m ≤ j ∧ j ≤ d m) := fun ⟨h1, h2⟩ ↦ by
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have := hU_gap_int m m₀ hlt
                have : (j : ℕ) ≤ (d m : ℕ) := h2; have : (p m₀ : ℕ) ≤ (j : ℕ) := hm₀1; omega
              · have := hU_gap_int m₀ m hgt
                have : (j : ℕ) ≤ (d m₀ : ℕ) := hm₀2; have : (p m : ℕ) ≤ (j : ℕ) := h1; omega
            simp [hjc, hnot]
          · exact fun hm₀ ↦ (hm₀ (Finset.mem_univ m₀)).elim
        rw [hsum_U]; simp [hjc, hjW, hjU, hc_lt_j]
      · have hno : ∀ m : Fin s, ¬ (p m ≤ j ∧ j ≤ d m) := fun m ⟨h1, h2⟩ ↦ hjU (hpd_mem m j h1 h2)
        by_cases hcj : c < j <;> simp [hjc, hjW, hjU, hcj, hno]

private lemma applyToggles_headBlock_zero [Fintype V] [DecidableEq V] {D : Digraph V}
    (hD : D.IsTournament) {σ : Fin (Fintype.card V) ≃ V} {S : Set (V × V)}
    (hS : feedbackArcSetOf D σ = S) {c : Fin (Fintype.card V)}
    {W U : Set (Fin (Fintype.card V))} (hW_gap : ∀ w ∈ W, (w : ℕ) + 2 ≤ (c : ℕ))
    (hU_gap : ∀ u ∈ U, (c : ℕ) + 2 ≤ (u : ℕ))
    (hS_iff : ∀ x y : V, (x, y) ∈ S ↔ (σ.symm x ∈ U ∧ y = σ c) ∨ (x = σ c ∧ σ.symm y ∈ W))
    {a₀ b₀ : Fin (Fintype.card V)} (hab_le : a₀ ≤ b₀) (hab_mem : ∀ t, a₀ ≤ t → t ≤ b₀ → t ∈ W)
    (hb_right : ∀ k : Fin (Fintype.card V), (b₀ : ℕ) + 1 = (k : ℕ) → k ∉ W)
    {k : ℕ} (y : Fin ((b₀ : ℕ) - (a₀ : ℕ) + 1) → ZMod k) (j : Fin (Fintype.card V)) :
    let hLen₀ := (b₀ : ℕ) - (a₀ : ℕ) + 1
    let hIdx₀ : Fin hLen₀ → Fin (Fintype.card V) := fun t ↦ ⟨(a₀ : ℕ) + t.1, by
      have := b₀.isLt; have : (a₀ : ℕ) ≤ (b₀ : ℕ) := hab_le
      have : t.1 < (b₀ : ℕ) - (a₀ : ℕ) + 1 := t.isLt; omega⟩
    let q₀ : Fin (Fintype.card V) := ⟨(b₀ : ℕ) + 1, by
      have := hW_gap b₀ (hab_mem b₀ hab_le le_rfl); have := c.isLt; omega⟩
    applyToggles D ((∑ t : Fin hLen₀, Pi.single (σ (hIdx₀ t)) (y t)) +
        Pi.single (σ q₀) (-∑ t : Fin hLen₀, y t)) 0 (σ j) =
      if j = c then -∑ t : Fin hLen₀, y t
      else if a₀ ≤ j ∧ j ≤ b₀ then ∑ t : Fin hLen₀, if hIdx₀ t ≤ j then y t else 0 else 0 := by
  classical
  intro hLen₀ hIdx₀ q₀
  have hAdj := star_eq_or_adj_iff hD hS hW_gap hU_gap hS_iff j
  have hai_bi : (a₀ : ℕ) ≤ (b₀ : ℕ) := hab_le
  have hbi_c : (b₀ : ℕ) + 2 ≤ (c : ℕ) := hW_gap b₀ (hab_mem b₀ hab_le le_rfl)
  have hIdx_mem : ∀ t : Fin hLen₀, hIdx₀ t ∈ W := fun t ↦
    hab_mem (hIdx₀ t) (by rw [Fin.le_def]; simp [hIdx₀])
      (by rw [Fin.le_def]; simp [hIdx₀]; have : t.1 < (b₀ : ℕ) - (a₀ : ℕ) + 1 := t.isLt; omega)
  have hq_lt_c : q₀ < c := by rw [Fin.lt_def]; simp [q₀]; omega
  rw [applyToggles_add_zero, applyToggles_sum_zero, Pi.add_apply, Finset.sum_apply,
    applyToggles_single_zero_of_iff (hAdj.2.1 q₀ (.inl ⟨hq_lt_c, hb_right q₀ rfl⟩))]
  simp_rw [fun t : Fin hLen₀ ↦ applyToggles_single_zero_of_iff (hAdj.1 (hIdx₀ t) (hIdx_mem t))
    (y t)]
  rcases eq_or_ne j c with rfl | hjc
  · simp [hq_lt_c.le]
  · by_cases hqj : q₀ ≤ j
    · have hall_le : ∀ t : Fin hLen₀, hIdx₀ t ≤ j := fun t ↦ by
        rw [Fin.le_def] at hqj ⊢; simp [hIdx₀, q₀] at hqj ⊢
        have : t.1 < (b₀ : ℕ) - (a₀ : ℕ) + 1 := t.isLt; omega
      have hnot_in : ¬ (a₀ ≤ j ∧ j ≤ b₀) := fun ⟨_, hjb⟩ ↦ by
        rw [Fin.le_def] at hqj hjb; simp [q₀] at hqj; omega
      simp [hjc, hqj, hall_le, hnot_in]
    · by_cases haj : a₀ ≤ j
      · simp [hjc, hqj, haj, show j ≤ b₀ by rw [Fin.le_def] at hqj ⊢; simp [q₀] at hqj; omega]
      · simp [hjc, hqj, haj, show ∀ t : Fin hLen₀, ¬ hIdx₀ t ≤ j from fun t hle ↦ by
          rw [Fin.le_def] at haj hle; simp [hIdx₀] at hle; omega]

private lemma exists_star_liftToggle [Fintype V] {D : Digraph V} (hD : D.IsTournament)
    (hsc : D.IsStronglyConnected) {σ : Fin (Fintype.card V) ≃ V} {S : Set (V × V)}
    (hS : feedbackArcSetOf D σ = S) (hmin : IsMinFeedbackArcSet D S)
    (hstar : IsDirectedStar (arcInduced D S)) (k : ℕ) :
    ∃ (StarVar : V → Prop) (r : ℕ) (hLen : Fin r → ℕ) (s : ℕ)
      (param : ((Σ i : Fin r, Fin (hLen i)) ⊕ Unit) → V)
      (liftToggle : (((Σ i : Fin r, Fin (hLen i)) ⊕ Unit) → ZMod k) → V → ZMod k),
      feedbackIntervalCount D σ = r + s + 1 ∧ (∀ i, 1 ≤ hLen i) ∧
      (∀ v, IsHeadFeedbackVertex (feedbackArcSetOf D σ) v → StarVar v) ∧ Injective param ∧
      (∀ v, StarVar v ↔ ∃ z, param z = v) ∧ (∀ X z, liftToggle X (param z) = X z) ∧
      (∀ X v, ¬ StarVar v → applyToggles D (liftToggle X) 0 v = 0) ∧
      (∀ X z, applyToggles D (liftToggle X) 0 (param z) =
        (starSystemMatrix hLen s (ZMod k) *ᵥ X) z) := by
  classical
  have hSne : S.Nonempty := nonempty_of_isDirectedStar_arcInduced hstar
  have hcard3 : 3 ≤ Fintype.card V := by
    obtain ⟨⟨x₀, y₀⟩, hxy₀⟩ := hSne
    have := index_add_two_le_of_mem_minFeedbackArcSet hD hmin hS
      (i := σ.symm y₀) (j := σ.symm x₀) (by simpa using hxy₀)
    have := (σ.symm x₀).isLt; omega
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨c, W, U, hWU, hW_gap, hU_gap, hS_iff, hhead, htail⟩ :=
    exists_star_center_structure hD hS hmin hstar hSne
  obtain ⟨r, a, b, hab_le, hab_mem, ha_left, hb_right, hW_gap_int, hW_iff⟩ :=
    exists_maximal_fin_intervals (· ∈ W)
  obtain ⟨s, p, d, hpd_le, hpd_mem, hp_left, hd_right, hU_gap_int, hU_iff⟩ :=
    exists_maximal_fin_intervals (· ∈ U)
  let hLen : Fin r → ℕ := fun i ↦ (b i : ℕ) - (a i : ℕ) + 1
  let hIdx : ∀ i : Fin r, Fin (hLen i) → Fin (Fintype.card V) := fun i t ↦ ⟨(a i : ℕ) + t.1, by
    have := (b i).isLt; have : (a i : ℕ) ≤ (b i : ℕ) := hab_le i
    have : t.1 < (b i : ℕ) - (a i : ℕ) + 1 := t.isLt; omega⟩
  have hhIdx_mem : ∀ (i : Fin r) (t : Fin (hLen i)), a i ≤ hIdx i t ∧ hIdx i t ≤ b i := fun i t ↦ by
    have : (a i : ℕ) ≤ (b i : ℕ) := hab_le i; have : t.1 < (b i : ℕ) - (a i : ℕ) + 1 := t.isLt
    exact ⟨by rw [Fin.le_def]; simp [hIdx], by rw [Fin.le_def]; simp [hIdx]; omega⟩
  have hhIdx_W : ∀ (i : Fin r) (t : Fin (hLen i)), hIdx i t ∈ W :=
    fun i t ↦ hab_mem i (hIdx i t) (hhIdx_mem i t).1 (hhIdx_mem i t).2
  have hhIdx_ne_c : ∀ (i : Fin r) (t : Fin (hLen i)), hIdx i t ≠ c := fun i t hEq ↦ by
    have := hW_gap (hIdx i t) (hhIdx_W i t); rw [hEq] at this; omega
  have hhIdx_eq : ∀ {i₁ i₂} {t₁ : Fin (hLen i₁)} {t₂ : Fin (hLen i₂)},
      hIdx i₁ t₁ = hIdx i₂ t₂ → (⟨i₁, t₁⟩ : Σ i, Fin (hLen i)) = ⟨i₂, t₂⟩ := by
    intro i₁ i₂ t₁ t₂ heq
    have hv : (a i₁ : ℕ) + (t₁ : ℕ) = (a i₂ : ℕ) + (t₂ : ℕ) := congrArg Fin.val heq
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exfalso; have := hW_gap_int i₁ i₂ hlt
      have : (a i₁ : ℕ) + (t₁ : ℕ) ≤ (b i₁ : ℕ) := (hhIdx_mem i₁ t₁).2; omega
    · exact congrArg (Sigma.mk i₁) (Fin.ext (by omega))
    · exfalso; have := hW_gap_int i₂ i₁ hgt
      have : (a i₂ : ℕ) + (t₂ : ℕ) ≤ (b i₂ : ℕ) := (hhIdx_mem i₂ t₂).2; omega
  let qHead : Fin r → Fin (Fintype.card V) := fun i ↦ ⟨(b i : ℕ) + 1, by
    have := hW_gap (b i) (hab_mem i (b i) (hab_le i) le_rfl); have := c.isLt; omega⟩
  let param : ((Σ i : Fin r, Fin (hLen i)) ⊕ Unit) → V
    | .inl ⟨i, t⟩ => σ (hIdx i t)
    | .inr () => σ c
  have hparam_inj : Injective param := by
    rintro (⟨i₁, t₁⟩ | ⟨⟩) (⟨i₂, t₂⟩ | ⟨⟩) heq
    exacts [congrArg Sum.inl (hhIdx_eq (σ.injective heq)),
      (hhIdx_ne_c i₁ t₁ (σ.injective heq)).elim,
      (hhIdx_ne_c i₂ t₂ (σ.injective heq).symm).elim, rfl]
  have hparam_ne_q : ∀ z (i : Fin r), param z ≠ σ (qHead i) := by
    rintro (⟨i₀, t₀⟩ | ⟨⟩) i h
    · exact hb_right i (qHead i) rfl (σ.injective h ▸ hhIdx_W i₀ t₀)
    · have := hW_gap (b i) (hab_mem i (b i) (hab_le i) le_rfl)
      have hv := congrArg Fin.val (σ.injective h); simp only [qHead] at hv; omega
  have hStarVar_iff : ∀ v : V, (σ.symm v ∈ W ∨ v = σ c) ↔ ∃ z, param z = v := fun v ↦ by
    refine ⟨?_, fun ⟨z, hz⟩ ↦ ?_⟩
    · rintro (hvW | rfl)
      · obtain ⟨i, hai, hbi⟩ := (hW_iff (σ.symm v)).mp hvW
        have : (a i : ℕ) ≤ (σ.symm v : ℕ) := hai; have : (σ.symm v : ℕ) ≤ (b i : ℕ) := hbi
        exact ⟨.inl ⟨i, ⟨(σ.symm v : ℕ) - (a i : ℕ), by simp [hLen]; omega⟩⟩,
          by simp [param, show hIdx i ⟨(σ.symm v : ℕ) - (a i : ℕ), _⟩ = σ.symm v from
            Fin.ext (by simp [hIdx]; omega)]⟩
      · exact ⟨.inr (), rfl⟩
    · subst hz; rcases z with ⟨i, t⟩ | ⟨⟩
      exacts [.inl (by simpa [param] using hhIdx_W i t), .inr rfl]
  obtain ⟨centerTailToggle, hct_c, hct_W, hct_app_c, hct_app_W, hct_app_out⟩ :=
    exists_centerTailToggle hD hsc hnt hcard3 hS hW_gap hU_gap hS_iff htail
      hpd_le hpd_mem hd_right hU_gap_int hU_iff k
  let headBlock : Fin r → (((Σ i : Fin r, Fin (hLen i)) ⊕ Unit) → ZMod k) → V → ZMod k :=
    fun i X ↦ (∑ t : Fin (hLen i), Pi.single (σ (hIdx i t)) (X (.inl ⟨i, t⟩))) +
      Pi.single (σ (qHead i)) (-∑ t : Fin (hLen i), X (.inl ⟨i, t⟩))
  let liftToggle : (((Σ i : Fin r, Fin (hLen i)) ⊕ Unit) → ZMod k) → V → ZMod k :=
    fun X ↦ (∑ i : Fin r, headBlock i X) + centerTailToggle (X (.inr ()))
  refine ⟨fun v ↦ σ.symm v ∈ W ∨ v = σ c, r, hLen, s, param, liftToggle,
    feedbackIntervalCount_eq_of_star_intervals hS hWU hW_gap hU_gap hhead htail
      hab_le hab_mem ha_left hb_right hW_gap_int hW_iff
      hpd_le hpd_mem hp_left hd_right hU_gap_int hU_iff,
    fun _ ↦ Nat.le_add_left 1 _, fun v hv ↦ ((hhead v).mp (hS ▸ hv)).imp id And.right,
    hparam_inj, hStarVar_iff, ?_, ?_, ?_⟩
  · intro X z
    have hsum : (∑ i : Fin r, headBlock i X) (param z) =
        ∑ x : Σ i : Fin r, Fin (hLen i), if z = .inl x then X (.inl x) else 0 := by
      rw [Finset.sum_apply, Fintype.sum_sigma]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [headBlock, Pi.add_apply, Finset.sum_apply,
        Pi.single_eq_of_ne (hparam_ne_q z i), add_zero]
      exact Finset.sum_congr rfl fun t _ ↦ by
        rw [show σ (hIdx i t) = param (.inl ⟨i, t⟩) from rfl, Pi.single_apply]
        simp [hparam_inj.eq_iff]
    simp only [liftToggle, Pi.add_apply, hsum]
    rcases z with ⟨i₀, t₀⟩ | ⟨⟩
    · simp [Sum.inl.injEq, param, hct_W _ _ (hhIdx_W i₀ t₀)]
    · simp [param, hct_c]
  · intro X v hv
    obtain ⟨j, rfl⟩ := σ.surjective v
    have hj_not_W : j ∉ W := fun hjW ↦ hv (.inl (by simpa using hjW))
    have hj_ne_c : j ≠ c := fun hjc ↦ hv (.inr (congrArg σ hjc))
    rw [show liftToggle X = _ from rfl, applyToggles_add_zero, applyToggles_sum_zero,
      Pi.add_apply, Finset.sum_apply, hct_app_out _ j hj_ne_c hj_not_W, add_zero]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [applyToggles_headBlock_zero hD hS hW_gap hU_gap hS_iff (hab_le i) (hab_mem i) (hb_right i)
      (fun t ↦ X (.inl ⟨i, t⟩)) j]
    simp [hj_ne_c, show ¬ (a i ≤ j ∧ j ≤ b i) from fun ⟨h1, h2⟩ ↦ hj_not_W (hab_mem i j h1 h2)]
  · rintro X (⟨i₀, t₀⟩ | ⟨⟩)
    · simp only [liftToggle, param]
      rw [applyToggles_add_zero, applyToggles_sum_zero, Pi.add_apply, Finset.sum_apply,
        hct_app_W _ _ (hhIdx_W i₀ t₀)]
      have hhead_sum : (∑ i : Fin r, applyToggles D (headBlock i X) 0 (σ (hIdx i₀ t₀))) =
          ∑ t : Fin (hLen i₀), if t ≤ t₀ then X (.inl ⟨i₀, t⟩) else 0 := by
        rw [Finset.sum_eq_single i₀]
        · rw [applyToggles_headBlock_zero hD hS hW_gap hU_gap hS_iff (hab_le i₀) (hab_mem i₀)
            (hb_right i₀) (fun t ↦ X (.inl ⟨i₀, t⟩)) (hIdx i₀ t₀)]
          simp only [hhIdx_ne_c i₀ t₀, (hhIdx_mem i₀ t₀).1, (hhIdx_mem i₀ t₀).2, and_self,
            ↓reduceIte]
          exact Finset.sum_congr rfl fun t _ ↦
            if_congr (by rw [Fin.le_def, Fin.le_def]; simp [hIdx]) rfl rfl
        · intro i _ hne
          rw [applyToggles_headBlock_zero hD hS hW_gap hU_gap hS_iff (hab_le i) (hab_mem i)
            (hb_right i) (fun t ↦ X (.inl ⟨i, t⟩)) (hIdx i₀ t₀)]
          have hnot : ¬ (a i ≤ hIdx i₀ t₀ ∧ hIdx i₀ t₀ ≤ b i) := fun ⟨h1, h2⟩ ↦ by
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have := hW_gap_int i i₀ hlt; have : (hIdx i₀ t₀ : ℕ) ≤ (b i : ℕ) := h2
              have : (a i₀ : ℕ) ≤ (hIdx i₀ t₀ : ℕ) := (hhIdx_mem i₀ t₀).1; omega
            · have := hW_gap_int i₀ i hgt; have : (a i : ℕ) ≤ (hIdx i₀ t₀ : ℕ) := h1
              have : (hIdx i₀ t₀ : ℕ) ≤ (b i₀ : ℕ) := (hhIdx_mem i₀ t₀).2; omega
          simp [hhIdx_ne_c i₀ t₀, hnot]
        · exact fun hi₀ ↦ (hi₀ (Finset.mem_univ i₀)).elim
      rw [hhead_sum, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma]
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
        starSystemMatrix_inl_inl, starSystemMatrix_inl_inr, one_mul]
      congr 1; rw [Finset.sum_eq_single i₀]
      exacts [Finset.sum_congr rfl fun t _ ↦ by
          simp only [Matrix.blockDiagonal'_apply_eq, lowerOnesMatrix_apply]
          by_cases hle : t ≤ t₀ <;> simp [hle],
        fun i _ hne ↦ Finset.sum_eq_zero fun t _ ↦ by
          simp [Matrix.blockDiagonal'_apply_ne _ _ _ hne.symm],
        fun hi₀ ↦ (hi₀ (Finset.mem_univ i₀)).elim]
    · simp only [liftToggle, param]
      rw [applyToggles_add_zero, applyToggles_sum_zero, Pi.add_apply, Finset.sum_apply, hct_app_c]
      have hhead_c : ∀ i : Fin r, applyToggles D (headBlock i X) 0 (σ c) =
          -∑ t : Fin (hLen i), X (.inl ⟨i, t⟩) := fun i ↦ by
        rw [applyToggles_headBlock_zero hD hS hW_gap hU_gap hS_iff (hab_le i) (hab_mem i)
          (hb_right i) (fun t ↦ X (.inl ⟨i, t⟩)) c]; simp; rfl
      simp_rw [hhead_c]
      rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma]
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
        starSystemMatrix_inr_inl, starSystemMatrix_inr_inr, neg_one_mul, Finset.sum_neg_distrib]

end StarTournamentHelpers

/-! ### 2. Repaired Directed-Star Tournament Winnability Theorem -/

section StarTournamentTheorem
variable {V : Type*}

/-- **Repaired winnability criterion for strongly connected tournaments with directed-star
feedback arc sets**: let `D` be a strongly connected finite tournament, `σ` be a vertex ordering of
`D`, and `S = feedbackArcSetOf D σ` be a minimum feedback arc set of `D` whose arc-induced
subdigraph `arcInduced D S` is a directed star. Then for every modulus `k : ℕ`, `D` is `k`-Always
Winnable if and only if `Nat.gcd k (feedbackIntervalCount D σ) = 1`. -/
theorem isAlwaysWinnable_iff_gcd_feedbackIntervalCount_eq_one [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) (hsc : D.IsStronglyConnected) {σ : Fin (Fintype.card V) ≃ V}
    {S : Set (V × V)} (hS : feedbackArcSetOf D σ = S) (hmin : IsMinFeedbackArcSet D S)
    (hstar : IsDirectedStar (arcInduced D S)) (k : ℕ) :
    IsAlwaysWinnable D k ↔ Nat.gcd k (feedbackIntervalCount D σ) = 1 := by
  classical
  obtain ⟨StarVar, r, hLen, s, param, liftToggle, hcount, hlen_pos, hStarVar_superset,
    hparam_inj, hStarVar_iff, hlift_param, hlift_outside, hlift_matrix⟩ :=
      exists_star_liftToggle hD hsc hS hmin hstar k
  have hwinnable_iff : ∀ lam : V → ZMod k, (∀ v : V, ¬ StarVar v → lam v = 0) →
      (IsWinnable D k lam ↔ ∃ X : ((Σ i : Fin r, Fin (hLen i)) ⊕ Unit) → ZMod k,
        starSystemMatrix hLen s (ZMod k) *ᵥ X = -fun z ↦ lam (param z)) := fun lam hlam ↦ by
    rw [isWinnable_iff]; refine ⟨?_, ?_⟩
    · rintro ⟨x, hx⟩
      let X : ((Σ i : Fin r, Fin (hLen i)) ⊕ Unit) → ZMod k := fun z ↦ x (param z)
      have hx_eq : x = liftToggle X :=
        eq_of_applyToggles_eq_outside_superset (D := D) σ hStarVar_superset (lam := lam)
          (fun v hv ↦ let ⟨z, hz⟩ := (hStarVar_iff v).mp hv; hz ▸ (hlift_param X z).symm)
          fun v hv ↦ by
            rw [hx, Pi.zero_apply, applyToggles_eq_add_applyToggles_zero, Pi.add_apply,
              hlam v hv, hlift_outside X v hv, add_zero]
      refine ⟨X, funext fun z ↦ ?_⟩
      have hz0 : applyToggles D (liftToggle X) lam (param z) = 0 := by
        rw [← hx_eq, hx, Pi.zero_apply]
      rw [applyToggles_eq_add_applyToggles_zero, Pi.add_apply, hlift_matrix, add_comm] at hz0
      rw [Pi.neg_apply]; exact add_eq_zero_iff_eq_neg.mp hz0
    · rintro ⟨X, hX⟩
      refine ⟨liftToggle X, funext fun v ↦ ?_⟩
      rw [applyToggles_eq_add_applyToggles_zero, Pi.add_apply, Pi.zero_apply]
      by_cases hv : StarVar v
      · obtain ⟨z, rfl⟩ := (hStarVar_iff v).mp hv
        rw [hlift_matrix, congrFun hX z, Pi.neg_apply, add_neg_cancel]
      · rw [hlam v hv, hlift_outside X v hv, add_zero]
  rw [isAlwaysWinnable_iff_forall_eq_zero_outside_superset D σ hStarVar_superset, hcount,
    ← isUnit_starSystemMatrix_zmod_iff hlen_pos s k, isUnit_iff_forall_exists_mulVec_eq_neg]
  refine ⟨fun hAW b ↦ ?_, fun hsurj lam hlam ↦ (hwinnable_iff lam hlam).mpr (hsurj _)⟩
  let lam : V → ZMod k := ∑ z : (Σ i : Fin r, Fin (hLen i)) ⊕ Unit, Pi.single (param z) (b z)
  have hlam_outside : ∀ v : V, ¬ StarVar v → lam v = 0 := fun v hv ↦ by
    simp only [lam, Finset.sum_apply]; exact Finset.sum_eq_zero fun z _ ↦ by
      simp [show v ≠ param z from fun hEq ↦ hv ((hStarVar_iff v).mpr ⟨z, hEq.symm⟩)]
  have hlam_param : (fun z ↦ lam (param z)) = b := funext fun z ↦ by
    simp only [lam, Finset.sum_apply]; rw [Finset.sum_eq_single z]
    exacts [by simp, fun z' _ hne ↦ by simp [hparam_inj.ne hne.symm],
      fun hz ↦ (hz (Finset.mem_univ z)).elim]
  rw [← hlam_param]; exact (hwinnable_iff lam hlam_outside).mp (hAW lam hlam_outside)

/-- Explicit interval-count specialization of
`isAlwaysWinnable_iff_gcd_feedbackIntervalCount_eq_one` when `feedbackIntervalCount D σ = m`. -/
theorem isAlwaysWinnable_iff_gcd_eq_one_of_feedbackIntervalCount_eq [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) (hsc : D.IsStronglyConnected) {σ : Fin (Fintype.card V) ≃ V}
    {S : Set (V × V)} (hS : feedbackArcSetOf D σ = S) (hmin : IsMinFeedbackArcSet D S)
    (hstar : IsDirectedStar (arcInduced D S)) {m : ℕ} (hm : feedbackIntervalCount D σ = m)
    (k : ℕ) : IsAlwaysWinnable D k ↔ Nat.gcd k m = 1 := by
  rw [← hm]; exact isAlwaysWinnable_iff_gcd_feedbackIntervalCount_eq_one hD hsc hS hmin hstar k

end StarTournamentTheorem

/-! ### 3. Two Non-Degenerate Intended-Domain Witnesses on `Fin 7` -/

section FinSevenWitnesses

private def finSevenTournamentOfBackward (B : Fin 7 → Fin 7 → Prop) : Digraph (Fin 7) where
  Adj u v := B u v ∨ (u < v ∧ ¬ B v u)

private lemma finSevenStar_core {D : Digraph (Fin 7)} {S : Set (Fin 7 × Fin 7)} (w₀ : Fin 7)
    (hw₀ : w₀ = 1 ∨ w₀ = 2) (hS : S = {(6, 4), (4, w₀), (4, 0)})
    (hadj : ∀ u v : Fin 7, D.Adj u v ↔
      ((u = 6 ∧ v = 4) ∨ (u = 4 ∧ v = w₀) ∨ (u = 4 ∧ v = 0)) ∨
        (u < v ∧ ¬ ((v = 6 ∧ u = 4) ∨ (v = 4 ∧ u = w₀) ∨ (v = 4 ∧ u = 0)))) :
    let σ := finCongr (Fintype.card_fin 7)
    D.IsTournament ∧ D.IsStronglyConnected ∧ feedbackArcSetOf D σ = S ∧ IsMinFeedbackArcSet D S ∧
      S.ncard = 3 ∧ IsDirectedStarOf (arcInduced D S) 1 2 := by
  dsimp only
  let σ : Fin (Fintype.card (Fin 7)) ≃ Fin 7 := finCongr (Fintype.card_fin 7)
  have hw0 : w₀ ≠ 0 := by rcases hw₀ with rfl | rfl <;> decide
  have hw4 : w₀ ≠ 4 := by rcases hw₀ with rfl | rfl <;> decide
  have hw6 : w₀ ≠ 6 := by rcases hw₀ with rfl | rfl <;> decide
  have hT : D.IsTournament := by
    rw [isTournament_iff_isLoopless_and_forall_ne, isLoopless_iff]
    refine ⟨fun u ↦ by rw [hadj]; rcases hw₀ with rfl | rfl <;> fin_cases u <;> decide, ?_⟩
    rcases hw₀ with rfl | rfl <;>
      (intro u v; rw [hadj, hadj]; fin_cases u <;> fin_cases v <;> decide)
  have hsc : D.IsStronglyConnected := by
    rw [isStronglyConnected_iff_forall_reflTransGen]
    have step : ∀ a b : Fin 7, ((a = 6 ∧ b = 4) ∨ (a = 4 ∧ b = 0) ∨
        (a < b ∧ ¬ ((b = 6 ∧ a = 4) ∨ (b = 4 ∧ a = w₀) ∨ (b = 4 ∧ a = 0)))) →
          ReflTransGen D.Adj a b := fun a b h ↦
      .single ((hadj a b).mpr (h.elim (.inl ∘ .inl) fun h' ↦ h'.elim (.inl ∘ .inr ∘ .inr) .inr))
    have hs : ∀ a : Fin 6, ReflTransGen D.Adj a.castSucc a.succ := fun a ↦
      step _ _ (by rcases hw₀ with rfl | rfl <;> fin_cases a <;> decide)
    have r64 := step 6 4 (.inl ⟨rfl, rfl⟩); have r40 := step 4 0 (.inr (.inl ⟨rfl, rfl⟩))
    have h0v : ∀ v : Fin 7, ReflTransGen D.Adj 0 v := fun v ↦ by
      fin_cases v; exacts [.refl, hs 0, (hs 0).trans (hs 1), ((hs 0).trans (hs 1)).trans (hs 2),
        (((hs 0).trans (hs 1)).trans (hs 2)).trans (hs 3),
        ((((hs 0).trans (hs 1)).trans (hs 2)).trans (hs 3)).trans (hs 4),
        (((((hs 0).trans (hs 1)).trans (hs 2)).trans (hs 3)).trans (hs 4)).trans (hs 5)]
    have hu0 : ∀ u : Fin 7, ReflTransGen D.Adj u 0 := fun u ↦ by
      fin_cases u; exacts [.refl, (((hs 1).trans (hs 2)).trans (hs 3)).trans r40,
        ((hs 2).trans (hs 3)).trans r40, (hs 3).trans r40, r40, ((hs 5).trans r64).trans r40,
        r64.trans r40]
    exact fun u v ↦ (hu0 u).trans (h0v v)
  have hfas : feedbackArcSetOf D σ = S := by
    subst hS; ext ⟨u, v⟩; rw [mem_feedbackArcSetOf_iff, hadj]
    rcases hw₀ with rfl | rfl <;> fin_cases u <;> fin_cases v <;> decide
  have hncard : S.ncard = 3 := by
    subst hS; rw [Set.ncard_insert_of_notMem (by simp),
      Set.ncard_insert_of_notMem (by simp [hw0]), Set.ncard_singleton]
  let cyc : Fin 3 → Fin 7 × Fin 7 × Fin 7 :=
    if w₀ = 1 then ![(4, 5, 6), (1, 3, 4), (0, 2, 4)] else ![(4, 5, 6), (2, 3, 4), (0, 1, 4)]
  obtain ⟨hmin, -⟩ := isMinFeedbackArcSet_of_disjoint_threeCycles hT.isLoopless (σ := σ) (m := 3)
    (by rw [hfas, hncard]) cyc
    (fun r ↦ by rw [hadj, hadj, hadj]; rcases hw₀ with rfl | rfl <;> fin_cases r <;> decide)
    (fun r₁ r₂ hne ↦ by
      rw [Set.disjoint_left]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      revert r₁ r₂ hne; rcases hw₀ with rfl | rfl <;> decide)
  rw [hfas] at hmin
  have hstarOf : IsDirectedStarOf (arcInduced D S) 1 2 := by
    subst hS
    have hmem : ∀ u : Fin 7, u ∈ arcIncidentVerts ({(6, 4), (4, w₀), (4, 0)} : Set _) ↔
        u = 4 ∨ u = 6 ∨ u = 0 ∨ u = w₀ := fun u ↦ by
      simp only [mem_arcIncidentVerts_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      rcases hw₀ with rfl | rfl <;> fin_cases u <;> decide
    let toV : Unit ⊕ Fin 1 ⊕ Fin 2 → arcIncidentVerts ({(6, 4), (4, w₀), (4, 0)} : Set _)
      | .inl () => ⟨4, (hmem 4).mpr (.inl rfl)⟩
      | .inr (.inl _) => ⟨6, (hmem 6).mpr (.inr (.inl rfl))⟩
      | .inr (.inr j) => if j = 0 then ⟨0, (hmem 0).mpr (.inr (.inr (.inl rfl)))⟩
        else ⟨w₀, (hmem w₀).mpr (.inr (.inr (.inr rfl)))⟩
    let invV : arcIncidentVerts ({(6, 4), (4, w₀), (4, 0)} : Set _) → Unit ⊕ Fin 1 ⊕ Fin 2 :=
      fun ⟨u, _⟩ ↦ if u = 4 then .inl () else if u = 6 then .inr (.inl 0)
        else if u = 0 then .inr (.inr 0) else .inr (.inr 1)
    refine isDirectedStarOf_iff.mpr ⟨⟨toV, invV, fun x ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩, fun a b ↦ ?_⟩
    · rcases x with ⟨⟩ | ⟨i | j⟩
      exacts [rfl, by fin_cases i; rfl, by fin_cases j <;> simp [toV, invV, hw4, hw6, hw0]]
    · rcases (hmem u).mp hu with rfl | rfl | rfl | rfl <;> simp [toV, invV, hw4, hw6, hw0]
    · rw [arcInduced_adj_of_subset hmin.subset_arcSet]
      rcases a with ⟨⟩ | ⟨i | j⟩ <;> rcases b with ⟨⟩ | ⟨i' | j'⟩
      all_goals (try fin_cases i); (try fin_cases j); (try fin_cases i'); (try fin_cases j')
      all_goals simp [toV, hw0, hw4, hw6, hw0.symm, hw4.symm, hw6.symm]
  exact ⟨hT, hsc, hfas, hmin, hncard, hstarOf⟩

/-- The $3$-arc feedback arc set `{(6, 4), (4, 2), (4, 0)}` on `Fin 7` (`[0, 0]`, `[2, 2]`). -/
def starSplitArcSetFinSeven : Set (Fin 7 × Fin 7) := {(6, 4), (4, 2), (4, 0)}

lemma starSplitArcSetFinSeven_def : starSplitArcSetFinSeven = {(6, 4), (4, 2), (4, 0)} := by rfl

@[simp, grind =] theorem mem_starSplitArcSetFinSeven_iff {p : Fin 7 × Fin 7} :
    p ∈ starSplitArcSetFinSeven ↔
      (p.1 = 6 ∧ p.2 = 4) ∨ (p.1 = 4 ∧ p.2 = 2) ∨ (p.1 = 4 ∧ p.2 = 0) := by
  rcases p with ⟨u, v⟩; simp [starSplitArcSetFinSeven_def]

/-- Tournament on `Fin 7` reversing `(6, 4)`, `(4, 2)`, and `(4, 0)` from `u < v`. -/
def starSplitTournamentFinSeven : Digraph (Fin 7) :=
  finSevenTournamentOfBackward fun u v ↦ (u = 6 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨ (u = 4 ∧ v = 0)

@[simp, grind =] theorem starSplitTournamentFinSeven_adj (u v : Fin 7) :
    starSplitTournamentFinSeven.Adj u v ↔
      ((u = 6 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨ (u = 4 ∧ v = 0)) ∨
        (u < v ∧ ¬ ((v = 6 ∧ u = 4) ∨ (v = 4 ∧ u = 2) ∨ (v = 4 ∧ u = 0))) := by rfl

/-- Decidable adjacency instance for `starSplitTournamentFinSeven`. -/
instance instDecidableRelStarSplitTournamentFinSevenAdj :
    DecidableRel starSplitTournamentFinSeven.Adj :=
  fun u v ↦ decidable_of_iff _ (starSplitTournamentFinSeven_adj u v).symm

/-- Along `finCongr (Fintype.card_fin 7)`, `starSplitTournamentFinSeven` has `4` feedback intervals
(`[0, 0]`, `[2, 2]`, `{4}`, and `[6, 6]`). -/
theorem feedbackIntervalCount_starSplitTournamentFinSeven :
    feedbackIntervalCount starSplitTournamentFinSeven (finCongr (Fintype.card_fin 7)) = 4 := by
  let σ : Fin (Fintype.card (Fin 7)) ≃ Fin 7 := finCongr (Fintype.card_fin 7)
  let idx : Fin 7 → Fin (Fintype.card (Fin 7)) := σ.symm
  have hfas :=
    (finSevenStar_core 2 (.inr rfl) starSplitArcSetFinSeven_def starSplitTournamentFinSeven_adj
      ).2.2.1
  exact feedbackIntervalCount_eq_of_star_intervals (c := idx 4) (W := {idx 0, idx 2})
    (U := {idx 6}) (r := 2) (a := ![idx 0, idx 2]) (b := ![idx 0, idx 2]) (s := 1)
    (p := ![idx 6]) (d := ![idx 6]) hfas (.inl ⟨idx 0, .inl rfl⟩) (by decide) (by decide)
    (fun x ↦ by simp only [isHeadFeedbackVertex_iff, mem_starSplitArcSetFinSeven_iff, Set.Nonempty,
      Set.mem_insert_iff, Set.mem_singleton_iff, idx, σ]; fin_cases x <;> decide)
    (fun x ↦ by simp only [isTailFeedbackVertex_iff, mem_starSplitArcSetFinSeven_iff, Set.Nonempty,
      Set.mem_insert_iff, Set.mem_singleton_iff, idx, σ]; fin_cases x <;> decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Split-interval intended-domain witness on `Fin 7` (`m = 4`)**: strongly connected tournament
whose minimum feedback arc set `{(6, 4), (4, 2), (4, 0)}` of size `3` arc-induces a `(1, 2)`-star
with `4` feedback intervals, so it is `3`-Always Winnable and not `2`-Always Winnable. -/
theorem starSplitTournamentFinSeven_witness :
    let σ := finCongr (Fintype.card_fin 7)
    starSplitTournamentFinSeven.IsTournament ∧ starSplitTournamentFinSeven.IsStronglyConnected ∧
      feedbackArcSetOf starSplitTournamentFinSeven σ = starSplitArcSetFinSeven ∧
      IsMinFeedbackArcSet starSplitTournamentFinSeven starSplitArcSetFinSeven ∧
      starSplitArcSetFinSeven.ncard = 3 ∧
      IsDirectedStarOf (arcInduced starSplitTournamentFinSeven starSplitArcSetFinSeven) 1 2 ∧
      IsDirectedStar (arcInduced starSplitTournamentFinSeven starSplitArcSetFinSeven) ∧
      feedbackIntervalCount starSplitTournamentFinSeven σ = 4 ∧
      IsAlwaysWinnable starSplitTournamentFinSeven 3 ∧
      ¬ IsAlwaysWinnable starSplitTournamentFinSeven 2 := by
  obtain ⟨hT, hsc, hfas, hmin, hncard, hstarOf⟩ :=
    finSevenStar_core 2 (.inr rfl) starSplitArcSetFinSeven_def starSplitTournamentFinSeven_adj
  have hcount := feedbackIntervalCount_starSplitTournamentFinSeven
  have hAW := fun k : ℕ ↦ isAlwaysWinnable_iff_gcd_eq_one_of_feedbackIntervalCount_eq hT hsc hfas
    hmin hstarOf.isDirectedStar hcount k
  exact ⟨hT, hsc, hfas, hmin, hncard, hstarOf, hstarOf.isDirectedStar, hcount,
    (hAW 3).mpr (by decide), by rw [hAW 2]; decide⟩

/-- The $3$-arc feedback arc set `{(6, 4), (4, 1), (4, 0)}` on `Fin 7` (merged interval `[0, 1]`).
-/
def starMergedArcSetFinSeven : Set (Fin 7 × Fin 7) := {(6, 4), (4, 1), (4, 0)}

lemma starMergedArcSetFinSeven_def : starMergedArcSetFinSeven = {(6, 4), (4, 1), (4, 0)} := by rfl

@[simp, grind =] theorem mem_starMergedArcSetFinSeven_iff {p : Fin 7 × Fin 7} :
    p ∈ starMergedArcSetFinSeven ↔
      (p.1 = 6 ∧ p.2 = 4) ∨ (p.1 = 4 ∧ p.2 = 1) ∨ (p.1 = 4 ∧ p.2 = 0) := by
  rcases p with ⟨u, v⟩; simp [starMergedArcSetFinSeven_def]

/-- Tournament on `Fin 7` reversing `(6, 4)`, `(4, 1)`, and `(4, 0)` from `u < v`. -/
def starMergedTournamentFinSeven : Digraph (Fin 7) :=
  finSevenTournamentOfBackward fun u v ↦ (u = 6 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨ (u = 4 ∧ v = 0)

@[simp, grind =] theorem starMergedTournamentFinSeven_adj (u v : Fin 7) :
    starMergedTournamentFinSeven.Adj u v ↔
      ((u = 6 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨ (u = 4 ∧ v = 0)) ∨
        (u < v ∧ ¬ ((v = 6 ∧ u = 4) ∨ (v = 4 ∧ u = 1) ∨ (v = 4 ∧ u = 0))) := by rfl

/-- Decidable adjacency instance for `starMergedTournamentFinSeven`. -/
instance instDecidableRelStarMergedTournamentFinSevenAdj :
    DecidableRel starMergedTournamentFinSeven.Adj :=
  fun u v ↦ decidable_of_iff _ (starMergedTournamentFinSeven_adj u v).symm

/-- Along `finCongr (Fintype.card_fin 7)`, `starMergedTournamentFinSeven` has `3` feedback
intervals (`[0, 1]`, `{4}`, and `[6, 6]`). -/
theorem feedbackIntervalCount_starMergedTournamentFinSeven :
    feedbackIntervalCount starMergedTournamentFinSeven (finCongr (Fintype.card_fin 7)) = 3 := by
  let σ : Fin (Fintype.card (Fin 7)) ≃ Fin 7 := finCongr (Fintype.card_fin 7)
  let idx : Fin 7 → Fin (Fintype.card (Fin 7)) := σ.symm
  have hfas :=
    (finSevenStar_core 1 (.inl rfl) starMergedArcSetFinSeven_def starMergedTournamentFinSeven_adj
      ).2.2.1
  exact feedbackIntervalCount_eq_of_star_intervals (c := idx 4) (W := {idx 0, idx 1})
    (U := {idx 6}) (r := 1) (a := ![idx 0]) (b := ![idx 1]) (s := 1) (p := ![idx 6])
    (d := ![idx 6]) hfas (.inl ⟨idx 0, .inl rfl⟩) (by decide) (by decide)
    (fun x ↦ by simp only [isHeadFeedbackVertex_iff, mem_starMergedArcSetFinSeven_iff, Set.Nonempty,
      Set.mem_insert_iff, Set.mem_singleton_iff, idx, σ]; fin_cases x <;> decide)
    (fun x ↦ by simp only [isTailFeedbackVertex_iff, mem_starMergedArcSetFinSeven_iff, Set.Nonempty,
      Set.mem_insert_iff, Set.mem_singleton_iff, idx, σ]; fin_cases x <;> decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Merged-interval intended-domain witness on `Fin 7` (`m = 3`)**: strongly connected tournament
whose minimum feedback arc set `{(6, 4), (4, 1), (4, 0)}` of size `3` also arc-induces a
`(1, 2)`-star yet merges its head leaves into `3` feedback intervals (`2`-AW and not `3`-AW). -/
theorem starMergedTournamentFinSeven_witness :
    let σ := finCongr (Fintype.card_fin 7)
    starMergedTournamentFinSeven.IsTournament ∧ starMergedTournamentFinSeven.IsStronglyConnected ∧
      feedbackArcSetOf starMergedTournamentFinSeven σ = starMergedArcSetFinSeven ∧
      IsMinFeedbackArcSet starMergedTournamentFinSeven starMergedArcSetFinSeven ∧
      starMergedArcSetFinSeven.ncard = 3 ∧
      IsDirectedStarOf (arcInduced starMergedTournamentFinSeven starMergedArcSetFinSeven) 1 2 ∧
      IsDirectedStar (arcInduced starMergedTournamentFinSeven starMergedArcSetFinSeven) ∧
      feedbackIntervalCount starMergedTournamentFinSeven σ = 3 ∧
      IsAlwaysWinnable starMergedTournamentFinSeven 2 ∧
      ¬ IsAlwaysWinnable starMergedTournamentFinSeven 3 := by
  obtain ⟨hT, hsc, hfas, hmin, hncard, hstarOf⟩ :=
    finSevenStar_core 1 (.inl rfl) starMergedArcSetFinSeven_def starMergedTournamentFinSeven_adj
  have hcount := feedbackIntervalCount_starMergedTournamentFinSeven
  have hAW := fun k : ℕ ↦ isAlwaysWinnable_iff_gcd_eq_one_of_feedbackIntervalCount_eq hT hsc hfas
    hmin hstarOf.isDirectedStar hcount k
  exact ⟨hT, hsc, hfas, hmin, hncard, hstarOf, hstarOf.isDirectedStar, hcount,
    (hAW 2).mpr (by decide), by rw [hAW 3]; decide⟩

end FinSevenWitnesses

end Papers.arxiv_2306_06017
