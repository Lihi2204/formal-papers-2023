module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guilherme D. da Fonseca, Yan Gerard,
   Bastien Rivier, "Short Flip Sequences to Untangle Segments in the Plane", arXiv:2307.00853,
   https://arxiv.org/abs/2307.00853. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00853.CriticalTangent
public import Papers.arxiv_2307_00853.LiberateLine
public import Papers.arxiv_2307_00853.SeparatedRI

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4.3: Points Outside a Convex (Theorem 4.3, `thm:nearConvexRI`)

This module formalizes **Theorem 4.3 (`thm:nearConvexRI`)**: given a matching `S` of `n` segments
on `P = C ∪ T` where `C` is in convex position and every point of `T` lies outside `convexHull ℝ C`,
there exists a removal-and-insertion-choice untangle sequence of length at most
`n + 35 * |T|³ * n = O(t³ n)`.
-/

public section

namespace Papers.arxiv_2307_00853

private theorem linePotential_eq_card_filter {L : AffineSubspace ℝ Point}
    {S : Multiset (Sym2 Point)} [DecidablePred (LineCrossSeg L)] :
    linePotential L S = (S.filter (LineCrossSeg L)).card := by
  induction S using Multiset.induction_on with
  | empty => rw [linePotential_zero, Multiset.filter_zero, Multiset.card_zero]
  | cons s R ih =>
    rw [linePotential_cons, Multiset.filter_cons, ih]
    split_ifs <;> simp [add_comm]

/-- General vertical-order RI untangling for any valid multigraph on a finite general-position
point set `P`, in at most `S.card * P.card` flips (used for the small-convex case `|C₀| ≤ 2`). -/
private theorem untangleRI_vert_order {P : Finset Point} {S : Multiset (Sym2 Point)}
    (hv : IsValidMultigraph P S) : UntangleRI S (S.card * P.card) := by
  classical
  obtain ⟨p, hpinj, hpimg, hpord⟩ := exists_vert_order P
  have hmem_p : ∀ x ∈ P, ∃ i : Fin P.card, p i = x := fun x hx ↦ by
    rw [← hpimg, Finset.mem_image] at hx; obtain ⟨i, _, hi⟩ := hx; exact ⟨i, hi⟩
  let idxOf : Point → ℕ := fun x ↦ if h : ∃ i : Fin P.card, p i = x then h.choose.val else 0
  have hidx_eq : ∀ i : Fin P.card, idxOf (p i) = i.val := fun i ↦ by
    have hex : ∃ j : Fin P.card, p j = p i := ⟨i, rfl⟩
    simp only [idxOf, hex, ↓reduceDIte]
    exact congrArg Fin.val (hpinj hex.choose_spec)
  have hidx_lt : ∀ x ∈ P, idxOf x < P.card := fun x hx ↦ by
    obtain ⟨i, rfl⟩ := hmem_p x hx; rw [hidx_eq i]; exact i.isLt
  let segEta : Sym2 Point → ℕ := fun s ↦
    let a := idxOf s.out.1
    let b := idxOf s.out.2
    if a ≤ b then b - a else a - b
  have hsegEta_mk : ∀ a b : Point,
      segEta s(a, b) = if idxOf a ≤ idxOf b then idxOf b - idxOf a else idxOf a - idxOf b := by
    intro a b
    dsimp only [segEta]
    rcases Sym2.eq_iff.mp (Quot.out_eq s(a, b)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [show (Quot.out s(a, b)).1 = a from h1, show (Quot.out s(a, b)).2 = b from h2]
    · rw [show (Quot.out s(a, b)).1 = b from h1, show (Quot.out s(a, b)).2 = a from h2]
      split_ifs <;> omega
  let etaAll : Multiset (Sym2 Point) → ℕ := fun M ↦ (M.map segEta).sum
  have hetaAll_le : ∀ M : Multiset (Sym2 Point), IsValidMultigraph P M →
      etaAll M ≤ M.card * P.card := by
    intro M
    induction M using Multiset.induction_on with
    | empty => intro _; simp [etaAll]
    | cons s R ih =>
      intro hvM
      have hvR : IsValidMultigraph P R := by
        rw [isValidMultigraph_iff]
        exact ⟨hvM.generalPosition, fun r hr ↦
          ⟨hvM.not_isDiag (Multiset.mem_cons_of_mem hr),
            fun z hz ↦ hvM.mem_endpoints (Multiset.mem_cons_of_mem hr) hz⟩⟩
      have h1 := ih hvR
      have hs_le : segEta s ≤ P.card := by
        induction s using Sym2.ind with | _ a b =>
        rw [hsegEta_mk]
        have ha := hidx_lt a (hvM.mem_endpoints (Multiset.mem_cons_self _ _) (by simp))
        have hb := hidx_lt b (hvM.mem_endpoints (Multiset.mem_cons_self _ _) (by simp))
        split_ifs <;> omega
      dsimp only [etaAll] at h1 ⊢
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
      nlinarith
  -- Key step: any crossing pair `(s₁, s₂)` has a flip outcome strictly decreasing `etaAll`!
  have hstep_lt : ∀ {M R : Multiset (Sym2 Point)} {s₁ s₂ : Sym2 Point},
      IsValidMultigraph P M → M = s₁ ::ₘ s₂ ::ₘ R → SegCross s₁ s₂ →
      ∃ t₁ t₂ : Sym2 Point, IsFlipOutcome s₁ s₂ t₁ t₂ ∧
        etaAll (t₁ ::ₘ t₂ ::ₘ R) < etaAll M := by
    intro M R s₁ s₂ hvM hM hcr
    induction s₁ using Sym2.ind with | _ a b =>
    induction s₂ using Sym2.ind with | _ c d =>
    have hpc : ProperCross a b c d := (segCross_mk ..).mp hcr
    have hs₁M : s(a, b) ∈ M := by rw [hM]; exact Multiset.mem_cons_self _ _
    have hs₂M : s(c, d) ∈ M := by
      rw [hM]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
    obtain ⟨ia, rfl⟩ := hmem_p a (hvM.mem_endpoints hs₁M (by simp))
    obtain ⟨ib, rfl⟩ := hmem_p b (hvM.mem_endpoints hs₁M (by simp))
    obtain ⟨ic, rfl⟩ := hmem_p c (hvM.mem_endpoints hs₂M (by simp))
    obtain ⟨id', rfl⟩ := hmem_p d (hvM.mem_endpoints hs₂M (by simp))
    have hne_ab : ia ≠ ib := fun h ↦ hpc.ne_12 (congrArg p h)
    have hne_ac : ia ≠ ic := fun h ↦ hpc.ne_13 (congrArg p h)
    have hne_ad : ia ≠ id' := fun h ↦ hpc.ne_14 (congrArg p h)
    have hne_bc : ib ≠ ic := fun h ↦ hpc.ne_23 (congrArg p h)
    have hne_bd : ib ≠ id' := fun h ↦ hpc.ne_24 (congrArg p h)
    have hne_cd : ic ≠ id' := fun h ↦ hpc.ne_34 (congrArg p h)
    -- Two segments with `max(ia, ib) < min(ic, id')` cannot cross under `hpord` + general position.
    have hnot_sep : ∀ {i₁ i₂ i₃ i₄ : Fin P.card}, i₁ < i₂ → i₂ < i₃ → i₃ < i₄ →
        ¬ ProperCross (p i₁) (p i₂) (p i₃) (p i₄) := by
      intro i₁ i₂ i₃ i₄ h12 h23 h34 hpc'
      have hpP : ∀ i : Fin P.card, p i ∈ (P : Set Point) := fun i ↦
        Finset.mem_coe.mpr (by rw [← hpimg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
      exact not_segCross_of_vertLT hvM.generalPosition (hpP i₁) (hpP i₂) (hpP i₃) (hpP i₄)
        (hpord i₁ i₂ h12) (hpord i₂ i₃ h23) (hpord i₃ i₄ h34) ((segCross_mk ..).mpr hpc')
    -- Check whichever of the two flip outcomes `{s(p ia, p ic), s(p ib, p id')}` or
    -- `{s(p ia, p id'), s(p ib, p ic)}` drops `segEta`!
    have hsum_drop :
        segEta s(p ia, p ic) + segEta s(p ib, p id') <
          segEta s(p ia, p ib) + segEta s(p ic, p id') ∨
        segEta s(p ia, p id') + segEta s(p ib, p ic) <
          segEta s(p ia, p ib) + segEta s(p ic, p id') := by
      simp only [hsegEta_mk, hidx_eq]
      by_contra hboth; push Not at hboth
      have hsep_or : (max ia ib < min ic id') ∨ (max ic id' < min ia ib) := by
        rcases hboth with ⟨h1, h2⟩
        split_ifs at h1 h2 <;> simp only [Fin.lt_def, max_lt_iff, lt_min_iff] <;> omega
      rcases hsep_or with hlt | hlt
      · rcases lt_or_gt_of_ne hne_ab with hab | hba <;>
          rcases lt_or_gt_of_ne hne_cd with hcd | hdc
        · exact hnot_sep hab ((le_max_right ia ib).trans_lt (hlt.trans_le (min_le_left ic id')))
            hcd hpc
        · exact hnot_sep hab ((le_max_right ia ib).trans_lt (hlt.trans_le (min_le_right ic id')))
            hdc hpc.swap_right
        · exact hnot_sep hba ((le_max_left ia ib).trans_lt (hlt.trans_le (min_le_left ic id')))
            hcd hpc.swap_left
        · exact hnot_sep hba ((le_max_left ia ib).trans_lt (hlt.trans_le (min_le_right ic id')))
            hdc hpc.swap_left.swap_right
      · rcases lt_or_gt_of_ne hne_cd with hcd | hdc <;>
          rcases lt_or_gt_of_ne hne_ab with hab | hba
        · exact hnot_sep hcd ((le_max_right ic id').trans_lt (hlt.trans_le (min_le_left ia ib)))
            hab hpc.symm
        · exact hnot_sep hcd ((le_max_right ic id').trans_lt (hlt.trans_le (min_le_right ia ib)))
            hba hpc.symm.swap_right
        · exact hnot_sep hdc ((le_max_left ic id').trans_lt (hlt.trans_le (min_le_left ia ib)))
            hab hpc.symm.swap_left
        · exact hnot_sep hdc ((le_max_left ic id').trans_lt (hlt.trans_le (min_le_right ia ib)))
            hba hpc.symm.swap_left.swap_right
    rcases hsum_drop with h1 | h2
    · refine ⟨s(p ia, p ic), s(p ib, p id'),
        (isFlipOutcome_iff ..).mpr ⟨hcr, p ia, p ib, p ic, p id', rfl, rfl, Or.inl rfl⟩, ?_⟩
      dsimp only [etaAll]; rw [hM, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons,
        Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_cons,
        Multiset.sum_cons]; omega
    · refine ⟨s(p ia, p id'), s(p ib, p ic),
        (isFlipOutcome_iff ..).mpr ⟨hcr, p ia, p ib, p ic, p id', rfl, rfl, Or.inr rfl⟩, ?_⟩
      dsimp only [etaAll]; rw [hM, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons,
        Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_cons,
        Multiset.sum_cons]; omega
  -- Strong induction on `etaAll M`!
  suffices hind : ∀ (k : ℕ) (M : Multiset (Sym2 Point)),
      etaAll M ≤ k → IsValidMultigraph P M → UntangleRI M k by
    exact hind (S.card * P.card) S (hetaAll_le S hv) hv
  intro k
  induction k with
  | zero =>
    intro M hk hvM
    refine ReachableRI.done ?_
    rw [crossingFree_iff]; intro s₁ hs₁ s₂ hs₂ hcr
    have hne : s₁ ≠ s₂ := fun h ↦ not_segCross_self _ (h ▸ hcr)
    have hM : M = s₁ ::ₘ s₂ ::ₘ (M.erase s₁).erase s₂ := by
      rw [Multiset.cons_erase ((Multiset.mem_erase_of_ne hne.symm).mpr hs₂),
        Multiset.cons_erase hs₁]
    obtain ⟨_, _, _, hlt⟩ := hstep_lt hvM hM hcr; omega
  | succ k ih =>
    intro M hk hvM
    by_cases hcf : CrossingFree M
    · exact (ReachableRI.done hcf).mono_budget (Nat.zero_le _)
    · have hex : ∃ s₁ ∈ M, ∃ s₂ ∈ M, SegCross s₁ s₂ := by
        by_contra hno; push Not at hno; apply hcf; rw [crossingFree_iff]; exact hno
      obtain ⟨s₁, hs₁, s₂, hs₂, hcr⟩ := hex
      have hne : s₁ ≠ s₂ := fun h ↦ not_segCross_self _ (h ▸ hcr)
      set R := (M.erase s₁).erase s₂
      have hM : M = s₁ ::ₘ s₂ ::ₘ R := by
        rw [Multiset.cons_erase ((Multiset.mem_erase_of_ne hne.symm).mpr hs₂),
          Multiset.cons_erase hs₁]
      obtain ⟨t₁, t₂, hf, hlt⟩ := hstep_lt hvM hM hcr
      exact ReachableRI.step (flipStep_iff.mpr ⟨R, s₁, s₂, t₁, t₂, hM, rfl, hf⟩)
        (ih (t₁ ::ₘ t₂ ::ₘ R) (by omega) (hf.validMultigraph (hM ▸ hvM)))

/-- In a matching `W` on `P = C₀ ∪ T` (`T ∩ C₀ = ∅`), the number of segments incident to `T'`
(`T' ⊆ T`) is at most `T'.card`. -/
private theorem card_filter_exists_mem_le_of_matching {T' : Finset Point}
    {W : Multiset (Sym2 Point)} (hM : IsMatching W) :
    (W.filter (fun s ↦ ∃ q ∈ T', q ∈ s)).card ≤ T'.card := by
  classical
  have h1 : (W.filter (fun s ↦ ∃ q ∈ T', q ∈ s)).card ≤ ∑ q ∈ T', vertexDegree W q := by
    revert hM
    induction W using Multiset.induction_on with
    | empty => intro _; simp
    | cons s R ih =>
      intro hM
      rw [Multiset.filter_cons]
      split_ifs with h
      · obtain ⟨q₀, hq₀T, hq₀s⟩ := h
        rw [Multiset.card_add, Multiset.card_singleton]
        have hsum : ∑ q ∈ T', vertexDegree (s ::ₘ R) q =
            (∑ q ∈ T', if q ∈ s then 1 else 0) + ∑ q ∈ T', vertexDegree R q := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun q _ ↦ ?_)
          rw [vertexDegree_cons]
        have hpos : 1 ≤ ∑ q ∈ T', (if q ∈ s then (1 : ℕ) else 0) := by
          have hmem := Finset.single_le_sum (f := fun q ↦ if q ∈ s then (1 : ℕ) else 0)
            (fun _ _ ↦ Nat.zero_le _) hq₀T
          simp only [hq₀s, ↓reduceIte] at hmem; exact hmem
        have hMR : IsMatching R := by
          rw [isMatching_iff_vertexDegree_le_one] at hM ⊢
          intro x; have := hM x; rw [vertexDegree_cons] at this; omega
        have := ih hMR; omega
      · rw [zero_add]
        have hsum : ∑ q ∈ T', vertexDegree R q ≤ ∑ q ∈ T', vertexDegree (s ::ₘ R) q := by
          refine Finset.sum_le_sum (fun q _ ↦ ?_)
          rw [vertexDegree_cons]; split_ifs <;> omega
        have hMR : IsMatching R := by
          rw [isMatching_iff_vertexDegree_le_one] at hM ⊢
          intro x; have := hM x; rw [vertexDegree_cons] at this; omega
        exact (ih hMR).trans hsum
  have h2 : ∑ q ∈ T', vertexDegree W q ≤ ∑ _q ∈ T', (1 : ℕ) :=
    Finset.sum_le_sum (fun q _ ↦ isMatching_iff_vertexDegree_le_one.mp hM q)
  simpa using h1.trans h2

/-- Handshaking inequality: the set of active endpoints `C₀` of a multigraph `S` satisfies
`C₀.card ≤ 2 * S.card`. -/
private theorem card_active_le_two_mul {C : Finset Point} {S : Multiset (Sym2 Point)}
    [DecidablePred (fun c : Point ↦ ∃ s ∈ S, c ∈ s)] :
    (C.filter (fun c ↦ ∃ s ∈ S, c ∈ s)).card ≤ 2 * S.card := by
  classical
  let C₀ := C.filter (fun c ↦ ∃ s ∈ S, c ∈ s)
  have h1 : C₀.card ≤ ∑ c ∈ C₀, vertexDegree S c := by
    have hle : ∑ _c ∈ C₀, (1 : ℕ) ≤ ∑ c ∈ C₀, vertexDegree S c := by
      refine Finset.sum_le_sum (fun c hc ↦ ?_)
      obtain ⟨s, hsS, hcs⟩ := (Finset.mem_filter.mp hc).2
      rw [vertexDegree_eq_card_filter]
      exact Multiset.card_pos_iff_exists_mem.mpr ⟨s, Multiset.mem_filter.mpr ⟨hsS, hcs⟩⟩
    simpa using hle
  have h2 : ∀ (M : Multiset (Sym2 Point)), ∑ c ∈ C₀, vertexDegree M c ≤ 2 * M.card := by
    intro M
    induction M using Multiset.induction_on with
    | empty => simp
    | cons s R ih =>
      induction s using Sym2.ind with | _ a b =>
      have hsum : ∑ c ∈ C₀, vertexDegree (s(a, b) ::ₘ R) c =
          (∑ c ∈ C₀, if c ∈ s(a, b) then 1 else 0) + ∑ c ∈ C₀, vertexDegree R c := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun c _ ↦ ?_)
        rw [vertexDegree_cons]
      have hle2 : ∑ c ∈ C₀, (if c ∈ s(a, b) then (1 : ℕ) else 0) ≤ 2 := by
        have hfilt : ∑ c ∈ C₀, (if c ∈ s(a, b) then (1 : ℕ) else 0) =
            (C₀.filter (fun c ↦ c ∈ s(a, b))).card := by
          rw [Finset.card_filter]
        rw [hfilt]
        have hsub : C₀.filter (fun c ↦ c ∈ s(a, b)) ⊆ {a, b} := by
          intro c hc
          have hmem := (Finset.mem_filter.mp hc).2
          simp only [Sym2.mem_iff] at hmem
          simp [hmem]
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      rw [hsum, Multiset.card_cons]; omega
  exact h1.trans (h2 S)

/-- **Theorem 4.3 (`thm:nearConvexRI`)**: Given a matching `S` of `n` segments on `P = C ∪ T`
where `C` is in convex position and every point of `T` lies outside `convexHull ℝ C`, there exists
a removal-and-insertion-choice untangle sequence of length at most
`S.card + 35 * T.card ^ 3 * S.card`. -/
theorem thm_nearConvexRI {C T P : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C)
    (hP : P = C ∪ T)
    (hTout : ∀ q ∈ T, q ∉ convexHull ℝ (C : Set Point))
    {S : Multiset (Sym2 Point)} (hv : IsValidMultigraph P S) (hM : IsMatching S) :
    UntangleRI S (S.card + 35 * T.card ^ 3 * S.card) := by
  classical
  -- Base case `S.card = 0`: already crossing-free!
  by_cases hS0 : S.card = 0
  · have hnil : S = 0 := Multiset.card_eq_zero.mp hS0
    subst hnil
    exact (ReachableRI.done (by rw [crossingFree_iff]; simp)).mono_budget (Nat.zero_le _)
  -- Base case `T.card = 0`: pure convex set `C`, use `untangleRI_convex_linear`!
  by_cases hT0 : T.card = 0
  · have hTnil : T = ∅ := Finset.card_eq_zero.mp hT0
    have hPC : P = C := by rw [hP, hTnil, Finset.union_empty]
    exact (untangleRI_convex_linear hconv (hPC ▸ hv)).mono_budget (by omega)
  -- Restrict `C` to active vertices `C₀` so `C₀.card ≤ 2 * S.card`!
  let C₀ : Finset Point := C.filter (fun c ↦ ∃ s ∈ S, c ∈ s)
  have hC₀_sub : C₀ ⊆ C := Finset.filter_subset _ _
  have hconv₀ : EuclideanGeometry.IsInConvexPosition C₀ := hconv.subset hC₀_sub
  have hTout₀ : ∀ q ∈ T, q ∉ convexHull ℝ (C₀ : Set Point) := fun q hq hqin ↦
    hTout q hq (convexHull_mono (Finset.coe_subset.mpr hC₀_sub) hqin)
  have hdisj_TC : ∀ q ∈ T, q ∉ C₀ := fun q hq hqC ↦
    hTout₀ q hq (subset_convexHull ℝ _ (Finset.mem_coe.mpr hqC))
  have hC₀_card_le : C₀.card ≤ 2 * S.card := card_active_le_two_mul
  let P₀ : Finset Point := C₀ ∪ T
  have hP₀_sub : P₀ ⊆ P := by
    rw [hP]; exact Finset.union_subset_union_left hC₀_sub
  have hv₀ : IsValidMultigraph P₀ S := by
    rw [isValidMultigraph_iff]
    refine ⟨hv.generalPosition.subset (Finset.coe_subset.mpr hP₀_sub), fun s hs ↦
      ⟨hv.not_isDiag hs, fun z hz ↦ ?_⟩⟩
    rcases Finset.mem_union.mp (hP ▸ hv.mem_endpoints hs hz) with hzC | hzT
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzC, s, hs, hz⟩)
    · exact Finset.mem_union_right _ hzT
  -- Small-convex case `C₀.card ≤ 2`: vertical-order RI untangling takes `≤ S.card * P₀.card`!
  by_cases hCsmall : C₀.card ≤ 2
  · have hP₀_le : P₀.card ≤ 3 * T.card := by
      dsimp only [P₀]; have := Finset.card_union_le C₀ T; omega
    have hmul_le : S.card * P₀.card ≤ S.card + 35 * T.card ^ 3 * S.card := by
      have ht1 : 1 ≤ T.card := by omega
      have hpow : T.card ≤ T.card ^ 3 := by
        calc T.card = T.card * 1 := by ring
          _ ≤ T.card * (T.card * T.card) := Nat.mul_le_mul_left _ (Nat.mul_pos ht1 ht1)
          _ = T.card ^ 3 := by ring
      have h3_35 : 3 * T.card ^ 3 * S.card ≤ 35 * T.card ^ 3 * S.card :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      calc S.card * P₀.card ≤ S.card * (3 * T.card) := Nat.mul_le_mul_left _ hP₀_le
        _ = 3 * T.card * S.card := by ring
        _ ≤ 3 * T.card ^ 3 * S.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hpow)
        _ ≤ S.card + 35 * T.card ^ 3 * S.card := by omega
    exact (untangleRI_vert_order hv₀).mono_budget hmul_le
  -- Main case: `3 ≤ C₀.card`, `1 ≤ T.card`, `1 ≤ S.card`!
  have hC3 : 3 ≤ C₀.card := by omega
  have ht1 : 1 ≤ T.card := by omega
  have hn1 : 1 ≤ S.card := by omega
  set n := S.card
  set t := T.card
  have hgen₀ : EuclideanSpace.InAffineGeneralPosition (P₀ : Set Point) := hv₀.generalPosition
  have hgenC₀ : EuclideanSpace.InAffineGeneralPosition (C₀ : Set Point) :=
    hgen₀.subset (Finset.coe_subset.mpr Finset.subset_union_left)
  have hintC₀ : (interior (convexHull ℝ (C₀ : Set Point))).Nonempty :=
    nonempty_interior_convexHull_of_card_ge_three hgenC₀ hC3
  -- 1. For each `q ∈ T`, pick a separating direction `sepV q` and two supporting tangents
  --    `ℓ₁ q`, `ℓ₂ q` through `q`.
  have hsep_ex : ∀ q : Point, q ∈ T →
      ∃ v : Point, ∀ c ∈ C₀, inner ℝ v q < inner ℝ v c := fun q hq ↦ by
    have hcomp₀ : IsCompact (convexHull ℝ (C₀ : Set Point)) :=
      Set.Finite.isCompact_convexHull (𝕜 := ℝ) C₀.finite_toSet
    obtain ⟨f, α, β, hfq, hαβ, hβ⟩ := geometric_hahn_banach_compact_closed
      (convex_singleton q) isCompact_singleton
      (convex_convexHull ℝ (C₀ : Set Point)) hcomp₀.isClosed
      (Set.disjoint_singleton_left.mpr (hTout₀ q hq))
    set u : Point := (InnerProductSpace.toDual ℝ Point).symm f
    refine ⟨u, fun c hc ↦ ?_⟩
    have hu_eq : ∀ x : Point, inner ℝ u x = f x := fun _ ↦
      InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Point)
    rw [hu_eq q, hu_eq c]
    linarith [hfq q rfl, hβ c (subset_convexHull ℝ _ (Finset.mem_coe.mpr hc))]
  let sepV : Point → Point := fun q ↦ if h : q ∈ T then (hsep_ex q h).choose else 0
  have hsepV_lt : ∀ q ∈ T, ∀ c ∈ C₀, inner ℝ (sepV q) q < inner ℝ (sepV q) c := by
    intro q hq c hc; simp only [sepV, hq, ↓reduceDIte]; exact (hsep_ex q hq).choose_spec c hc
  have htan_ex : ∀ q : Point, q ∈ T →
      ∃ b₁ ∈ C₀, ∃ b₂ ∈ C₀,
        IsSupportingLine (convexHull ℝ (C₀ : Set Point)) (lineThrough q b₁) ∧
        IsSupportingLine (convexHull ℝ (C₀ : Set Point)) (lineThrough q b₂) ∧
        lineThrough q b₁ ≠ lineThrough q b₂ :=
    fun q hq ↦ exists_two_tangents_convexHull hgenC₀ hC3 (hTout₀ q hq)
  let b₁Of : Point → Point := fun q ↦ if h : q ∈ T then (htan_ex q h).choose else 0
  let b₂Of : Point → Point := fun q ↦
    if h : q ∈ T then (htan_ex q h).choose_spec.2.choose else 0
  let ℓ₁ : Point → AffineSubspace ℝ Point := fun q ↦ lineThrough q (b₁Of q)
  let ℓ₂ : Point → AffineSubspace ℝ Point := fun q ↦ lineThrough q (b₂Of q)
  have htan_spec : ∀ q ∈ T,
      b₁Of q ∈ C₀ ∧ b₂Of q ∈ C₀ ∧
      IsSupportingLine (convexHull ℝ (C₀ : Set Point)) (ℓ₁ q) ∧
      IsSupportingLine (convexHull ℝ (C₀ : Set Point)) (ℓ₂ q) ∧
      ℓ₁ q ≠ ℓ₂ q ∧ q ∈ ℓ₁ q ∧ q ∈ ℓ₂ q ∧
      (∀ q' ∈ T, q' ≠ q → q' ∉ ℓ₁ q ∧ q' ∉ ℓ₂ q) := by
    intro q hq
    simp only [b₁Of, b₂Of, ℓ₁, ℓ₂, hq, ↓reduceDIte]
    have hs := (htan_ex q hq).choose_spec
    have hs2 := hs.2.choose_spec
    set b₁ := (htan_ex q hq).choose
    set b₂ := hs.2.choose
    have hqb₁ : q ≠ b₁ := fun h ↦ hdisj_TC q hq (h ▸ hs.1)
    have hqb₂ : q ≠ b₂ := fun h ↦ hdisj_TC q hq (h ▸ hs2.1)
    refine ⟨hs.1, hs2.1, hs2.2.1, hs2.2.2.1, hs2.2.2.2,
      (mem_lineThrough_iff_orient_eq_zero hqb₁).mpr (orient_self_left _ _),
      (mem_lineThrough_iff_orient_eq_zero hqb₂).mpr (orient_self_left _ _), fun q' hq' hq'q ↦ ?_⟩
    constructor <;> intro hmem
    · have hor0 := (mem_lineThrough_iff_orient_eq_zero hqb₁).mp hmem
      exact orient_ne_zero_of_inAffineGeneralPosition hgen₀
        (Finset.mem_coe.mpr (Finset.mem_union_right _ hq))
        (Finset.mem_coe.mpr (Finset.mem_union_left _ hs.1))
        (Finset.mem_coe.mpr (Finset.mem_union_right _ hq'))
        hqb₁ hq'q.symm (fun h ↦ hdisj_TC q' hq' (h ▸ hs.1)) hor0
    · have hor0 := (mem_lineThrough_iff_orient_eq_zero hqb₂).mp hmem
      exact orient_ne_zero_of_inAffineGeneralPosition hgen₀
        (Finset.mem_coe.mpr (Finset.mem_union_right _ hq))
        (Finset.mem_coe.mpr (Finset.mem_union_left _ hs2.1))
        (Finset.mem_coe.mpr (Finset.mem_union_right _ hq'))
        hqb₂ hq'q.symm (fun h ↦ hdisj_TC q' hq' (h ▸ hs2.1)) hor0
  -- 2. Define the finite set of `TTI` unordered pairs and the 5-component potential `Ψ`!
  let ttiPairs : Finset (Sym2 Point) :=
    (T.offDiag.image (fun p ↦ s(p.1, p.2))).filter (fun s ↦
      ∃ q₁ ∈ T, ∃ q₂ ∈ T, q₁ ≠ q₂ ∧ s = s(q₁, q₂) ∧
        (openSegment ℝ q₁ q₂ ∩ convexHull ℝ (C₀ : Set Point)).Nonempty)
  have htti_card : ttiPairs.card ≤ t * t := by
    have hoff_sub : T.offDiag ⊆ T ×ˢ T := fun x hx ↦
      Finset.mem_product.mpr ⟨(Finset.mem_offDiag.mp hx).1, (Finset.mem_offDiag.mp hx).2.1⟩
    calc ttiPairs.card ≤ (T.offDiag.image (fun p ↦ s(p.1, p.2))).card :=
          Finset.card_filter_le _ _
      _ ≤ T.offDiag.card := Finset.card_image_le
      _ ≤ (T ×ˢ T).card := Finset.card_le_card hoff_sub
      _ = t * t := Finset.card_product T T
  let lineOf : Sym2 Point → AffineSubspace ℝ Point := fun s ↦ lineThrough s.out.1 s.out.2
  have hlineOf_eq : ∀ {q₁ q₂ : Point}, q₁ ≠ q₂ → lineOf s(q₁, q₂) = lineThrough q₁ q₂ := by
    intro q₁ q₂ hne
    dsimp only [lineOf]
    rcases Sym2.eq_iff.mp (Quot.out_eq s(q₁, q₂)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [show (Quot.out s(q₁, q₂)).1 = q₁ from h1, show (Quot.out s(q₁, q₂)).2 = q₂ from h2]
    · rw [show (Quot.out s(q₁, q₂)).1 = q₂ from h1, show (Quot.out s(q₁, q₂)).2 = q₁ from h2]
      exact SetLike.ext fun x ↦ by
        rw [mem_lineThrough_iff_orient_eq_zero hne.symm, mem_lineThrough_iff_orient_eq_zero hne,
          orient_swap_left, neg_eq_zero]
  have hlineOf_isLine : ∀ s ∈ ttiPairs, IsLine (lineOf s) := by
    intro s hs
    obtain ⟨q₁, _, q₂, _, hne, rfl, _⟩ := (Finset.mem_filter.mp hs).2
    rw [hlineOf_eq hne]; exact isLine_lineThrough hne
  let Φ_lib : Multiset (Sym2 Point) → ℕ :=
    fun W ↦ (ttiPairs.filter (fun s ↦ t ≤ linePotential (lineOf s) W)).card
  let Φ_TTI : Multiset (Sym2 Point) → ℕ :=
    fun W ↦ ∑ s ∈ ttiPairs, min (linePotential (lineOf s) W) t
  let Φ_TTO : Multiset (Sym2 Point) → ℕ :=
    fun W ↦ ∑ q ∈ T, (linePotential (ℓ₁ q) W + linePotential (ℓ₂ q) W)
  let isCT : Sym2 Point → Prop := fun s ↦ (∃ q ∈ T, q ∈ s) ∧ (∃ c ∈ C₀, c ∈ s)
  let Φ_CT : Multiset (Sym2 Point) → ℕ := fun W ↦ (W.filter isCT).card
  let rankCT : Sym2 Point → ℕ := fun s ↦
    if h : ∃ q ∈ T, ∃ c ∈ C₀, s = s(q, c) then
      (C₀.filter (fun x ↦ inner ℝ (sepV h.choose) x <
        inner ℝ (sepV h.choose) h.choose_spec.2.choose)).card
    else 0
  let η : Multiset (Sym2 Point) → ℕ := fun W ↦ (W.map rankCT).sum
  let Ψ : Multiset (Sym2 Point) → ℕ := fun W ↦
    (5 * n + 3) * Φ_lib W + (4 * n + 3) * (Φ_TTI W + Φ_TTO W) + Φ_CT W + η W
  -- Helper lemmas for `rankCT`, `η`, and line-potential monotonicity!
  have hrankCT_eq : ∀ {q c : Point}, q ∈ T → c ∈ C₀ →
      rankCT s(q, c) = (C₀.filter (fun x ↦ inner ℝ (sepV q) x < inner ℝ (sepV q) c)).card := by
    intro q c hq hc
    have hex : ∃ q' ∈ T, ∃ c' ∈ C₀, s(q, c) = s(q', c') := ⟨q, hq, c, hc, rfl⟩
    simp only [rankCT, hex, ↓reduceDIte]
    have hspec := hex.choose_spec
    have hspec2 := hspec.2.choose_spec
    have hq_eq : hex.choose = q ∧ hspec.2.choose = c := by
      rcases Sym2.eq_iff.mp hspec2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1.symm, h2.symm⟩
      · exact absurd (h1 ▸ hspec2.1) (hdisj_TC q hq)
    have hq1 : hex.choose = q := hq_eq.1
    have hc1 : hspec.2.choose = c := hq_eq.2
    generalize hspec.2.choose = c' at hc1 ⊢
    generalize hex.choose = q' at hq1 ⊢
    subst q'; subst c'; rfl
  have hrankCT_zero_of_not_CT : ∀ s : Sym2 Point, ¬ isCT s → rankCT s = 0 := by
    intro s hnot
    dsimp only [rankCT]
    split_ifs with h
    · exfalso; obtain ⟨q, hq, c, hc, rfl⟩ := h
      exact hnot ⟨⟨q, hq, by simp⟩, ⟨c, hc, by simp⟩⟩
    · rfl
  have hrankCT_lt : ∀ s : Sym2 Point, rankCT s ≤ 2 * n := fun s ↦ by
    dsimp only [rankCT]; split_ifs with h
    · exact (Finset.card_filter_le _ _).trans hC₀_card_le
    · exact Nat.zero_le _
  have hη_le_CT : ∀ W : Multiset (Sym2 Point), η W ≤ Φ_CT W * (2 * n) := by
    intro W
    induction W using Multiset.induction_on with
    | empty => simp [η, Φ_CT]
    | cons s R ih =>
      dsimp only [η, Φ_CT] at ih ⊢
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.filter_cons]
      split_ifs with h
      · rw [Multiset.card_add, Multiset.card_singleton]; have := hrankCT_lt s; nlinarith
      · rw [hrankCT_zero_of_not_CT s h, zero_add, zero_add]; exact ih
  have hΦ_CT_le : ∀ W : Multiset (Sym2 Point), IsMatching W → Φ_CT W ≤ t := by
    intro W hMW
    have hsub : W.filter isCT ≤ W.filter (fun s ↦ ∃ q ∈ T, q ∈ s) := by
      rw [Multiset.le_iff_count]; intro s
      rw [Multiset.count_filter, Multiset.count_filter]
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd h1.1 h2
      · exact Nat.zero_le _
      · exact le_rfl
    exact (Multiset.card_le_card hsub).trans (card_filter_exists_mem_le_of_matching hMW)
  -- On ANY single flip, `Φ_lib`, `Φ_TTI`, and `Φ_TTO` NEVER increase (by Lemma 1.1)!
  have hmono_flip : ∀ {W W' : Multiset (Sym2 Point)}, FlipStep W W' →
      Φ_lib W' ≤ Φ_lib W ∧ Φ_TTI W' ≤ Φ_TTI W ∧ Φ_TTO W' ≤ Φ_TTO W := by
    intro W W' hfs
    obtain ⟨R, s₁, s₂, t₁, t₂, rfl, rfl, hf⟩ := flipStep_iff.mp hfs
    have hlp_le : ∀ ℓ : AffineSubspace ℝ Point, IsLine ℓ →
        linePotential ℓ (t₁ ::ₘ t₂ ::ₘ R) ≤ linePotential ℓ (s₁ ::ₘ s₂ ::ₘ R) :=
      fun ℓ hℓ ↦ hf.linePotential_le hℓ R
    refine ⟨?_, ?_, ?_⟩
    · apply Finset.card_le_card
      intro s hs; rw [Finset.mem_filter] at hs ⊢
      exact ⟨hs.1, hs.2.trans (hlp_le (lineOf s) (hlineOf_isLine s hs.1))⟩
    · exact Finset.sum_le_sum (fun s hs ↦
        min_le_min_right t (hlp_le (lineOf s) (hlineOf_isLine s hs)))
    · exact Finset.sum_le_sum (fun q hq ↦ Nat.add_le_add
        (hlp_le (ℓ₁ q) (htan_spec q hq).2.2.1.isLine)
        (hlp_le (ℓ₂ q) (htan_spec q hq).2.2.2.1.isLine))
  -- Initial bound on `Ψ S`!
  have hΨ_init : Ψ S ≤ 35 * t ^ 3 * n := by
    have h1 : Φ_lib S ≤ t * t := (Finset.card_filter_le _ _).trans htti_card
    have h2 : Φ_TTI S ≤ t * t * t := by
      calc Φ_TTI S ≤ ∑ _s ∈ ttiPairs, t := Finset.sum_le_sum (fun _ _ ↦ min_le_right _ _)
        _ = ttiPairs.card * t := by simp
        _ ≤ (t * t) * t := Nat.mul_le_mul_right t htti_card
    have h3 : Φ_TTO S ≤ 2 * (t * t) := by
      have hsupp_le : ∀ ℓ : AffineSubspace ℝ Point,
          IsSupportingLine (convexHull ℝ (C₀ : Set Point)) ℓ →
          linePotential ℓ S ≤ t := by
        intro ℓ hsupp
        rw [linePotential_eq_card_filter]
        have hsub : S.filter (LineCrossSeg ℓ) ≤ S.filter (fun s ↦ ∃ q ∈ T, q ∈ s) := by
          rw [Multiset.le_iff_count]; intro s
          rw [Multiset.count_filter, Multiset.count_filter]
          split_ifs with h1 h2
          · exact le_rfl
          · by_cases hsS : s ∈ S
            · exfalso
              induction s using Sym2.ind with | _ a b =>
              have haC : a ∈ C₀ :=
                (Finset.mem_union.mp (hv₀.mem_endpoints hsS (by simp))).resolve_right
                  (fun h ↦ h2 ⟨a, h, by simp⟩)
              have hbC : b ∈ C₀ :=
                (Finset.mem_union.mp (hv₀.mem_endpoints hsS (by simp))).resolve_right
                  (fun h ↦ h2 ⟨b, h, by simp⟩)
              exact hsupp.not_lineCrossSeg
                (subset_convexHull ℝ _ (Finset.mem_coe.mpr haC))
                (subset_convexHull ℝ _ (Finset.mem_coe.mpr hbC)) h1
            · rw [Multiset.count_eq_zero.mpr hsS]
          · exact Nat.zero_le _
          · exact le_rfl
        exact (Multiset.card_le_card hsub).trans (card_filter_exists_mem_le_of_matching hM)
      calc Φ_TTO S ≤ ∑ _q ∈ T, (t + t) := Finset.sum_le_sum (fun q hq ↦
            Nat.add_le_add (hsupp_le _ (htan_spec q hq).2.2.1)
              (hsupp_le _ (htan_spec q hq).2.2.2.1))
        _ = t * (t + t) := by simp [t]
        _ = 2 * (t * t) := by ring
    have h4 : Φ_CT S ≤ t := hΦ_CT_le S hM
    have h5 : η S ≤ 2 * t * n := by
      calc η S ≤ Φ_CT S * (2 * n) := hη_le_CT S
        _ ≤ t * (2 * n) := Nat.mul_le_mul_right _ h4
        _ = 2 * t * n := by ring
    have ht2_le : t * t ≤ t ^ 3 := by
      calc t * t = t * t * 1 := by ring
        _ ≤ t * t * t := Nat.mul_le_mul_left _ ht1
        _ = t ^ 3 := by ring
    have ht1_le : t ≤ t ^ 3 := by
      calc t = t * 1 := by ring
        _ ≤ t * (t * t) := Nat.mul_le_mul_left _ (Nat.mul_pos ht1 ht1)
        _ = t ^ 3 := by ring
    have hnt3 : t ^ 3 ≤ t ^ 3 * n := by
      calc t ^ 3 = t ^ 3 * 1 := by ring
        _ ≤ t ^ 3 * n := Nat.mul_le_mul_left _ hn1
    dsimp only [Ψ]
    have hA : (5 * n + 3) * Φ_lib S ≤ 8 * t ^ 3 * n := by nlinarith
    have hB : (4 * n + 3) * (Φ_TTI S + Φ_TTO S) ≤ 21 * t ^ 3 * n := by
      have hsum3 : Φ_TTI S + Φ_TTO S ≤ 3 * t ^ 3 := by
        have : t * t * t = t ^ 3 := by ring
        omega
      have h4n : 4 * n + 3 ≤ 7 * n := by omega
      calc (4 * n + 3) * (Φ_TTI S + Φ_TTO S) ≤ (7 * n) * (3 * t ^ 3) :=
            Nat.mul_le_mul h4n hsum3
        _ = 21 * t ^ 3 * n := by ring
    nlinarith
  -- 3. Phase 1: strong induction on `k` bounding `Ψ W`, eliminating all crossings involving `T`!
  have hPh1 : ∀ (k : ℕ) (W : Multiset (Sym2 Point)),
      Ψ W ≤ k → IsValidMultigraph P₀ W → IsMatching W → W.card = n →
      ReachableRI
        (fun W₁ ↦ IsValidMultigraph P₀ W₁ ∧ W₁.card = n ∧
          ∀ s₁ ∈ W₁, ∀ s₂ ∈ W₁, ((∃ q ∈ T, q ∈ s₁) ∨ (∃ q ∈ T, q ∈ s₂)) → ¬ SegCross s₁ s₂)
        W k := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ihk =>
      intro W hWk hvW hMW hWcard
      -- Step 1a: If any `TTI`-segment `s ∈ W` has `linePotential (lineOf s) W ≥ t`,
      -- run `lem_libLine`!
      by_cases hlib : ∃ s ∈ W, s ∈ ttiPairs ∧ t ≤ linePotential (lineOf s) W
      · obtain ⟨s, hsW, hs_tti, hlp_ge⟩ := hlib
        obtain ⟨q₁, hq₁T, q₂, hq₂T, hq₁₂, rfl, hTTI_12⟩ := (Finset.mem_filter.mp hs_tti).2
        set W_er := W.erase s(q₁, q₂)
        have hW_eq : W = s(q₁, q₂) ::ₘ W_er := (Multiset.cons_erase hsW).symm
        let W_CC := W_er.filter (fun r ↦ ¬ ∃ q ∈ T, q ∈ r)
        let W_rest := W_er.filter (fun r ↦ ∃ q ∈ T, q ∈ r)
        have hWer_sp : W_er = W_CC + W_rest := by
          rw [add_comm]; exact (Multiset.filter_add_not _ W_er).symm
        have hvWCC : IsValidMultigraph C₀ W_CC := by
          rw [isValidMultigraph_iff]
          refine ⟨hgenC₀, fun r hr ↦ ?_⟩
          have hr1 := Multiset.mem_of_mem_erase (Multiset.mem_filter.mp hr).1
          have hnoT := (Multiset.mem_filter.mp hr).2
          refine ⟨hvW.not_isDiag hr1, fun z hz ↦ ?_⟩
          exact (Finset.mem_union.mp (hvW.mem_endpoints hr1 hz)).resolve_right
            (fun hzT ↦ hnoT ⟨z, hzT, hz⟩)
        have hMWCC : IsMatching W_CC := by
          rw [isMatching_iff_vertexDegree_le_one] at hMW ⊢
          intro x
          have hle : W_CC ≤ W := (Multiset.filter_le _ W_er).trans (Multiset.erase_le _ W)
          have h1 := Multiset.card_le_card (Multiset.filter_le_filter (fun r ↦ x ∈ r) hle)
          rw [← vertexDegree_eq_card_filter, ← vertexDegree_eq_card_filter] at h1
          exact h1.trans (hMW x)
        have hgen_q12 : EuclideanSpace.InAffineGeneralPosition
            ((insert q₁ (insert q₂ C₀) : Finset Point) : Set Point) :=
          hgen₀.subset (Finset.coe_subset.mpr (by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact Finset.mem_union_right _ hq₁T
            · rcases Finset.mem_insert.mp hx' with rfl | hxC
              · exact Finset.mem_union_right _ hq₂T
              · exact Finset.mem_union_left _ hxC))
        have hlib_raw := lem_libLine hconv₀ (hTout₀ q₁ hq₁T) (hTout₀ q₂ hq₂T) hq₁₂ hTTI_12
          hvWCC hgen_q12 hMWCC
        -- Wrap `hlib_raw` with `W_rest` while preserving validity, matching, card,
        -- and `linePotential ≤`!
        have hv_lib0 : IsValidMultigraph (insert q₁ (insert q₂ C₀)) (s(q₁, q₂) ::ₘ W_CC) := by
          rw [isValidMultigraph_iff]
          refine ⟨hgen_q12, fun r hr ↦ ?_⟩
          rcases Multiset.mem_cons.mp hr with rfl | hr'
          · refine ⟨Sym2.mk_isDiag_iff.not.mpr hq₁₂, fun z hz ↦ ?_⟩
            simp only [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> simp
          · exact ⟨hvWCC.not_isDiag hr', fun z hz ↦
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hvWCC.mem_endpoints hr' hz))⟩
        have hM_lib0 : IsMatching (s(q₁, q₂) ::ₘ W_CC) := by
          rw [isMatching_iff_vertexDegree_le_one] at hMW ⊢
          intro x
          have hle : s(q₁, q₂) ::ₘ W_CC ≤ W := by
            rw [hW_eq, hWer_sp, ← Multiset.cons_add]; exact Multiset.le_add_right _ _
          have h1 := Multiset.card_le_card (Multiset.filter_le_filter (fun r ↦ x ∈ r) hle)
          rw [← vertexDegree_eq_card_filter, ← vertexDegree_eq_card_filter] at h1
          exact h1.trans (hMW x)
        have hpres_lib : ∀ {Pred : Multiset (Sym2 Point) → Prop} {M : Multiset (Sym2 Point)}
            {m : ℕ}, IsValidMultigraph (insert q₁ (insert q₂ C₀)) M → IsMatching M →
            ReachableRI Pred M m →
            ReachableRI (fun W' ↦ Pred W' ∧ IsValidMultigraph (insert q₁ (insert q₂ C₀)) W' ∧
              IsMatching W' ∧ W'.card = M.card ∧
              (∀ z : Point, vertexDegree W' z = vertexDegree M z) ∧
              (∀ ℓ : AffineSubspace ℝ Point, IsLine ℓ →
                linePotential ℓ W' ≤ linePotential ℓ M)) M m := by
          intro Pred M m hvM hMM hrun
          induction hrun with
          | done hP => exact ReachableRI.done ⟨hP, hvM, hMM, rfl, fun _ ↦ rfl, fun _ _ ↦ le_rfl⟩
          | @step S_a S_b m_a hfs _ ih =>
            refine ReachableRI.step hfs
              ((ih (hfs.validMultigraph hvM) (hfs.isMatching hMM)).mono_pred
                (fun W' ⟨h1, h2, h3, h4, hdeg, h5⟩ ↦
                  ⟨h1, h2, h3, h4.trans hfs.card_eq,
                    fun z ↦ (hdeg z).trans (hfs.vertexDegree_eq z), fun ℓ hℓ ↦ ?_⟩))
            obtain ⟨R_a, a₁, a₂, b₁, b₂, rfl, rfl, hf_a⟩ := flipStep_iff.mp hfs
            exact (h5 ℓ hℓ).trans (hf_a.linePotential_le hℓ R_a)
        have hlib_full := ((hpres_lib hv_lib0 hM_lib0 hlib_raw).add_right (U := W_rest))
        have hrew : (s(q₁, q₂) ::ₘ W_CC) + W_rest = W := by
          rw [Multiset.cons_add, ← hWer_sp, ← hW_eq]
        rw [hrew] at hlib_full
        have hWCC_le_n : W_CC.card ≤ n := by
          have h1 : W_CC.card ≤ W_er.card := Multiset.card_le_card (Multiset.filter_le _ W_er)
          have h2 := congrArg Multiset.card hW_eq; rw [Multiset.card_cons] at h2; omega
        have hΦ_lib_pos : 1 ≤ Φ_lib W := Finset.card_pos.mpr
          ⟨s(q₁, q₂), Finset.mem_filter.mpr ⟨hs_tti, hlp_ge⟩⟩
        have hkn : n ≤ k := by
          have h1 : 5 * n + 3 ≤ (5 * n + 3) * Φ_lib W := Nat.le_mul_of_pos_right _ hΦ_lib_pos
          dsimp only [Ψ] at hWk; omega
        have hk_split : k = W_CC.card + (k - W_CC.card) := by omega
        rw [hk_split]
        refine hlib_full.trans (fun W' hW' ↦ ?_)
        rcases hW' with ⟨W_lib, rfl, hlp_lib0, hvWlib, hMWlib, hcardLib, hdegLib, hlp_mono⟩
        have hvW' : IsValidMultigraph P₀ (W_lib + W_rest) := by
          rw [isValidMultigraph_iff]
          refine ⟨hgen₀, fun r hr ↦ ?_⟩
          rcases Multiset.mem_add.mp hr with hrL | hrR
          · refine ⟨hvWlib.not_isDiag hrL, fun z hz ↦ ?_⟩
            rcases Finset.mem_insert.mp (hvWlib.mem_endpoints hrL hz) with rfl | hz'
            · exact Finset.mem_union_right _ hq₁T
            · rcases Finset.mem_insert.mp hz' with rfl | hzC
              · exact Finset.mem_union_right _ hq₂T
              · exact Finset.mem_union_left _ hzC
          · have hrW := Multiset.mem_of_mem_erase (Multiset.mem_filter.mp hrR).1
            exact ⟨hvW.not_isDiag hrW, fun z hz ↦ hvW.mem_endpoints hrW hz⟩
        have hMW' : IsMatching (W_lib + W_rest) := by
          rw [isMatching_iff_vertexDegree_le_one]
          intro x
          rw [vertexDegree_add, hdegLib x, ← vertexDegree_add, hrew]
          exact isMatching_iff_vertexDegree_le_one.mp hMW x
        have hcardW' : (W_lib + W_rest).card = n := by
          rw [Multiset.card_add, hcardLib, ← Multiset.card_add, hrew, hWcard]
        -- Check `linePotential (lineOf s(q₁, q₂)) (W_lib + W_rest) < t`!
        have hrest_lt : W_rest.card < t := by
          have hno12 : ∀ r ∈ W_rest, q₁ ∉ r ∧ q₂ ∉ r := by
            intro r hr
            have hrEr := (Multiset.mem_filter.mp hr).1
            have hdeg1 := isMatching_iff_vertexDegree_le_one.mp hMW q₁
            have hdeg2 := isMatching_iff_vertexDegree_le_one.mp hMW q₂
            rw [hW_eq, vertexDegree_cons] at hdeg1 hdeg2
            simp only [Sym2.mem_iff, true_or, or_true, ↓reduceIte] at hdeg1 hdeg2
            constructor <;> intro hmem
            · have hpos : 0 < vertexDegree W_er q₁ := by
                rw [vertexDegree_eq_card_filter]
                exact Multiset.card_pos_iff_exists_mem.mpr ⟨r, Multiset.mem_filter.mpr ⟨hrEr, hmem⟩⟩
              omega
            · have hpos : 0 < vertexDegree W_er q₂ := by
                rw [vertexDegree_eq_card_filter]
                exact Multiset.card_pos_iff_exists_mem.mpr ⟨r, Multiset.mem_filter.mpr ⟨hrEr, hmem⟩⟩
              omega
          have hsub : W_rest ≤ W_rest.filter (fun r ↦ ∃ q ∈ T.erase q₁, q ∈ r) := by
            rw [Multiset.le_iff_count]; intro r
            rw [Multiset.count_filter (p := fun r ↦ ∃ q ∈ T.erase q₁, q ∈ r)]
            split_ifs with h
            · exact le_rfl
            · by_cases hr : r ∈ W_rest
              · exfalso
                obtain ⟨q, hqT, hqr⟩ := (Multiset.mem_filter.mp hr).2
                exact h ⟨q, Finset.mem_erase.mpr ⟨fun heq ↦
                  (hno12 r hr).1 (by rw [← heq]; exact hqr), hqT⟩, hqr⟩
              · rw [Multiset.count_eq_zero.mpr hr]
          have hMWrest : IsMatching W_rest := by
            rw [isMatching_iff_vertexDegree_le_one] at hMW ⊢
            intro x
            have hle : W_rest ≤ W := (Multiset.filter_le _ W_er).trans (Multiset.erase_le _ W)
            have h1 := Multiset.card_le_card (Multiset.filter_le_filter (fun r ↦ x ∈ r) hle)
            rw [← vertexDegree_eq_card_filter, ← vertexDegree_eq_card_filter] at h1
            exact h1.trans (hMW x)
          have hcard1 := (Multiset.card_le_card hsub).trans
            (card_filter_exists_mem_le_of_matching hMWrest)
          rw [Finset.card_erase_of_mem hq₁T] at hcard1; omega
        have hlp_drop : linePotential (lineOf s(q₁, q₂)) (W_lib + W_rest) < t := by
          rw [linePotential_add, hlineOf_eq hq₁₂, hlp_lib0, zero_add, linePotential_eq_card_filter]
          exact (Multiset.card_le_card (Multiset.filter_le _ W_rest)).trans_lt hrest_lt
        have hlp_all : ∀ ℓ : AffineSubspace ℝ Point, IsLine ℓ →
            linePotential ℓ (W_lib + W_rest) ≤ linePotential ℓ W := fun ℓ hℓ ↦ by
          rw [← hrew, linePotential_add, linePotential_add]
          exact Nat.add_le_add_right (hlp_mono ℓ hℓ) _
        have hΦlib_lt : Φ_lib (W_lib + W_rest) + 1 ≤ Φ_lib W := by
          have hss : ttiPairs.filter (fun r ↦ t ≤ linePotential (lineOf r) (W_lib + W_rest)) ⊂
              ttiPairs.filter (fun r ↦ t ≤ linePotential (lineOf r) W) := by
            rw [Finset.ssubset_iff_of_subset]
            · exact ⟨s(q₁, q₂), Finset.mem_filter.mpr ⟨hs_tti, hlp_ge⟩,
                fun h ↦ by have := (Finset.mem_filter.mp h).2; omega⟩
            · intro r hr; rw [Finset.mem_filter] at hr ⊢
              exact ⟨hr.1, hr.2.trans (hlp_all (lineOf r) (hlineOf_isLine r hr.1))⟩
          dsimp only [Φ_lib]; have := Finset.card_lt_card hss; omega
        have hΦTTI_le : Φ_TTI (W_lib + W_rest) ≤ Φ_TTI W :=
          Finset.sum_le_sum (fun r hr ↦
            min_le_min_right t (hlp_all (lineOf r) (hlineOf_isLine r hr)))
        have hΦTTO_le : Φ_TTO (W_lib + W_rest) ≤ Φ_TTO W :=
          Finset.sum_le_sum (fun q hq ↦ Nat.add_le_add
            (hlp_all (ℓ₁ q) (htan_spec q hq).2.2.1.isLine)
            (hlp_all (ℓ₂ q) (htan_spec q hq).2.2.2.1.isLine))
        have hCT_lib : Φ_CT W_lib ≤ 2 := by
          have hsub : W_lib.filter isCT ≤
              W_lib.filter (fun r ↦ ∃ q ∈ ({q₁, q₂} : Finset Point), q ∈ r) := by
            rw [Multiset.le_iff_count]; intro r
            rw [Multiset.count_filter, Multiset.count_filter]
            split_ifs with h1 h2
            · exact le_rfl
            · by_cases hr : r ∈ W_lib
              · exfalso
                obtain ⟨q, hqT, hqr⟩ := h1.1
                rcases Finset.mem_insert.mp (hvWlib.mem_endpoints hr hqr) with rfl | hq'
                · exact h2 ⟨q, by simp, hqr⟩
                · rcases Finset.mem_insert.mp hq' with rfl | hqC
                  · exact h2 ⟨q, by simp, hqr⟩
                  · exact hdisj_TC q hqT hqC
              · rw [Multiset.count_eq_zero.mpr hr]
            · exact Nat.zero_le _
            · exact le_rfl
          exact (Multiset.card_le_card hsub).trans
            ((card_filter_exists_mem_le_of_matching hMWlib).trans Finset.card_le_two)
        have hCT_W' : Φ_CT (W_lib + W_rest) ≤ Φ_CT W + 2 := by
          have h1 : Φ_CT (W_lib + W_rest) = Φ_CT W_lib + Φ_CT W_rest := by
            dsimp only [Φ_CT]; rw [Multiset.filter_add, Multiset.card_add]
          have h2 : Φ_CT W_rest ≤ Φ_CT W := Multiset.card_le_card
            (Multiset.filter_le_filter isCT ((Multiset.filter_le _ W_er).trans
              (Multiset.erase_le _ W)))
          omega
        have hη_W' : η (W_lib + W_rest) ≤ η W + 4 * n := by
          have h1 : η (W_lib + W_rest) = η W_lib + η W_rest := by
            dsimp only [η]; rw [Multiset.map_add, Multiset.sum_add]
          have h2 : η W_lib ≤ 4 * n := by
            calc η W_lib ≤ Φ_CT W_lib * (2 * n) := hη_le_CT W_lib
              _ ≤ 2 * (2 * n) := Nat.mul_le_mul_right _ hCT_lib
              _ = 4 * n := by ring
          have h3 : η W_rest ≤ η W := by
            have hle : W_rest ≤ W := (Multiset.filter_le _ W_er).trans (Multiset.erase_le _ W)
            obtain ⟨U, hU⟩ := Multiset.le_iff_exists_add.mp hle
            dsimp only [η]; rw [hU, Multiset.map_add, Multiset.sum_add]; omega
          omega
        have hΨ_drop : Ψ (W_lib + W_rest) + n ≤ Ψ W := by
          have h1 : (5 * n + 3) * (Φ_lib (W_lib + W_rest) + 1) ≤ (5 * n + 3) * Φ_lib W :=
            Nat.mul_le_mul_left _ hΦlib_lt
          have h2 : (4 * n + 3) * (Φ_TTI (W_lib + W_rest) + Φ_TTO (W_lib + W_rest)) ≤
              (4 * n + 3) * (Φ_TTI W + Φ_TTO W) :=
            Nat.mul_le_mul_left _ (Nat.add_le_add hΦTTI_le hΦTTO_le)
          rw [mul_add, mul_one] at h1
          dsimp only [Ψ]; omega
        have hlt_k : k - W_CC.card < k := by
          by_cases h0 : W_CC.card = 0
          · -- `W_CC.card = 0` would mean `W_er` has 0 `CC` segments, contradicting `hlp_ge`.
            exfalso
            have hWCC0 : W_CC = 0 := Multiset.card_eq_zero.mp h0
            have hlpW : linePotential (lineOf s(q₁, q₂)) W < t := by
              rw [hW_eq, hWer_sp, hWCC0, zero_add, linePotential_cons, hlineOf_eq hq₁₂]
              have hno_self : ¬ LineCrossSeg (lineThrough q₁ q₂) s(q₁, q₂) := by
                rw [lineCrossSeg_lineThrough_iff hq₁₂, orient_self_left, zero_mul]
                exact lt_irrefl 0
              simp only [hno_self, ↓reduceIte, zero_add, linePotential_eq_card_filter]
              exact (Multiset.card_le_card (Multiset.filter_le _ W_rest)).trans_lt hrest_lt
            omega
          · omega
        exact ihk (k - W_CC.card) hlt_k (W_lib + W_rest) (by omega) hvW' hMW' hcardW'
      push Not at hlib
      -- Step 1b: Check if ANY crossing involves a `T`-segment!
      by_cases hdone : ∀ s₁ ∈ W, ∀ s₂ ∈ W,
          ((∃ q ∈ T, q ∈ s₁) ∨ (∃ q ∈ T, q ∈ s₂)) → ¬ SegCross s₁ s₂
      · exact (ReachableRI.done ⟨hvW, hWcard, hdone⟩).mono_budget (Nat.zero_le _)
      · push Not at hdone
        obtain ⟨s₁, hs₁W, s₂, hs₂W, hTtouch, hcr12⟩ := hdone
        -- WLOG `s₁` has an endpoint in `T` (swap if needed)!
        obtain ⟨u₁, hu₁W, u₂, hu₂W, hu₁T, hcr_u⟩ :
            ∃ u₁ ∈ W, ∃ u₂ ∈ W, (∃ q ∈ T, q ∈ u₁) ∧ SegCross u₁ u₂ := by
          rcases hTtouch with h1 | h2
          · exact ⟨s₁, hs₁W, s₂, hs₂W, h1, hcr12⟩
          · exact ⟨s₂, hs₂W, s₁, hs₁W, h2, hcr12.symm⟩
        -- Even better: if `u₂` is `TT` and `u₁` is `CT`, swap so `TT` is first!
        obtain ⟨a₁, ha₁W, a₂, ha₂W, ha₁T, hcr_a, hprio⟩ :
            ∃ a₁ ∈ W, ∃ a₂ ∈ W, (∃ q ∈ T, q ∈ a₁) ∧ SegCross a₁ a₂ ∧
              ((∀ x ∈ a₂, x ∈ T) → ∀ x ∈ a₁, x ∈ T) := by
          by_cases h2TT : ∀ x ∈ u₂, x ∈ T
          · exact ⟨u₂, hu₂W, u₁, hu₁W, by
              induction u₂ using Sym2.ind with | _ x y => exact ⟨x, h2TT x (by simp), by simp⟩,
              hcr_u.symm, fun _ ↦ h2TT⟩
          · exact ⟨u₁, hu₁W, u₂, hu₂W, hu₁T, hcr_u, fun h ↦ absurd h h2TT⟩
        -- Even better: if `a₂` is `TTI` and `a₁` is `TTO`, swap so `TTI` is first!
        obtain ⟨e₁, he₁W, e₂, he₂W, he₁T, hcr_e, hprio1, hprio2⟩ :
            ∃ e₁ ∈ W, ∃ e₂ ∈ W, (∃ q ∈ T, q ∈ e₁) ∧ SegCross e₁ e₂ ∧
              ((∀ x ∈ e₂, x ∈ T) → ∀ x ∈ e₁, x ∈ T) ∧
              (e₂ ∈ ttiPairs → e₁ ∈ ttiPairs) := by
          by_cases h2t : a₂ ∈ ttiPairs
          · have ha₂TT : ∀ x ∈ a₂, x ∈ T := by
              obtain ⟨q₁, hq₁, q₂, hq₂, _, rfl, _⟩ := (Finset.mem_filter.mp h2t).2
              intro x hx; simp only [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> assumption
            exact ⟨a₂, ha₂W, a₁, ha₁W, by
              induction a₂ using Sym2.ind with | _ x y => exact ⟨x, ha₂TT x (by simp), by simp⟩,
              hcr_a.symm, fun _ ↦ ha₂TT, fun _ ↦ h2t⟩
          · exact ⟨a₁, ha₁W, a₂, ha₂W, ha₁T, hcr_a, hprio, fun h ↦ absurd h h2t⟩
        have hne12 : e₁ ≠ e₂ := fun h ↦ not_segCross_self _ (h ▸ hcr_e)
        set R := (W.erase e₁).erase e₂
        have hW_eq : W = e₁ ::ₘ e₂ ::ₘ R := by
          rw [Multiset.cons_erase ((Multiset.mem_erase_of_ne hne12.symm).mpr he₂W),
            Multiset.cons_erase he₁W]
        -- Helper: from a single flip dropping `Ψ` by `≥ 1`, finish via `ihk (k - 1)`!
        have hfinish : ∀ {t₁ t₂ : Sym2 Point}, IsFlipOutcome e₁ e₂ t₁ t₂ →
            Ψ (t₁ ::ₘ t₂ ::ₘ R) + 1 ≤ Ψ W →
            ReachableRI
              (fun W₁ ↦ IsValidMultigraph P₀ W₁ ∧ W₁.card = n ∧
                ∀ r₁ ∈ W₁, ∀ r₂ ∈ W₁, ((∃ q ∈ T, q ∈ r₁) ∨ (∃ q ∈ T, q ∈ r₂)) → ¬ SegCross r₁ r₂)
              W k := by
          intro t₁ t₂ hf hdrop
          have hk1 : 1 ≤ k := by omega
          have hfs : FlipStep W (t₁ ::ₘ t₂ ::ₘ R) :=
            flipStep_iff.mpr ⟨R, e₁, e₂, t₁, t₂, hW_eq, rfl, hf⟩
          have hk_eq : k = (k - 1) + 1 := by omega
          rw [hk_eq]
          refine ReachableRI.step hfs (ihk (k - 1) (by omega) (t₁ ::ₘ t₂ ::ₘ R) (by omega)
            (hfs.validMultigraph hvW) (hfs.isMatching hMW) (by rw [hfs.card_eq, hWcard]))
        -- Helper: `Φ_CT` increases by at most 2 and `η` increases by at most `4 * n` on any 1 flip!
        have hCT_η_step : ∀ {t₁ t₂ : Sym2 Point},
            Φ_CT (t₁ ::ₘ t₂ ::ₘ R) ≤ Φ_CT W + 2 ∧ η (t₁ ::ₘ t₂ ::ₘ R) ≤ η W + 4 * n := by
          intro t₁ t₂
          have h1 : Φ_CT (t₁ ::ₘ t₂ ::ₘ R) ≤ Φ_CT R + 2 := by
            dsimp only [Φ_CT]; rw [Multiset.filter_cons, Multiset.filter_cons]
            split_ifs <;> simp
          have h2 : Φ_CT R ≤ Φ_CT W := by
            dsimp only [Φ_CT]; rw [hW_eq, Multiset.filter_cons, Multiset.filter_cons]
            split_ifs <;> simp; omega
          have h3 : η (t₁ ::ₘ t₂ ::ₘ R) ≤ η R + 4 * n := by
            dsimp only [η]
            rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons]
            have := hrankCT_lt t₁; have := hrankCT_lt t₂; omega
          have h4 : η R ≤ η W := by
            dsimp only [η]
            rw [hW_eq, Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons]
            omega
          exact ⟨by omega, by omega⟩
        -- Branch on the 4 cases of `(e₁, e₂)`!
        by_cases he₁_tti : e₁ ∈ ttiPairs
        · -- Case 1: `e₁` is `TTI` (with `linePotential (lineOf e₁) W < t`)!
          have hlp_lt : linePotential (lineOf e₁) W < t := hlib e₁ he₁W he₁_tti
          obtain ⟨q₁, hq₁T, q₂, hq₂T, hq₁₂, rfl, _⟩ := (Finset.mem_filter.mp he₁_tti).2
          induction e₂ using Sym2.ind with | _ x y =>
          have hpc : ProperCross q₁ q₂ x y := (segCross_mk ..).mp hcr_e
          have hlc_xy : LineCrossSeg (lineThrough q₁ q₂) s(x, y) :=
            (lineCrossSeg_lineThrough_iff hq₁₂ x y).mpr hpc.left_lt
          have hq₁_on : q₁ ∈ lineThrough q₁ q₂ :=
            (mem_lineThrough_iff_orient_eq_zero hq₁₂).mpr (orient_self_left _ _)
          obtain ⟨t₁, t₂, hf, hdrop_lp⟩ := exists_flip_linePotential_lt hcr_e
            (isLine_lineThrough hq₁₂) hq₁_on hlc_xy R
          rw [← hW_eq, ← hlineOf_eq hq₁₂] at hdrop_lp
          have hfs : FlipStep W (t₁ ::ₘ t₂ ::ₘ R) :=
            flipStep_iff.mpr ⟨R, s(q₁, q₂), s(x, y), t₁, t₂, hW_eq, rfl, hf⟩
          have ⟨hlib_m, _, hTTO_m⟩ := hmono_flip hfs
          have hTTI_lt : Φ_TTI (t₁ ::ₘ t₂ ::ₘ R) + 1 ≤ Φ_TTI W := by
            have hle_all : ∀ r ∈ ttiPairs,
                min (linePotential (lineOf r) (t₁ ::ₘ t₂ ::ₘ R)) t ≤
                  min (linePotential (lineOf r) W) t := fun r hr ↦
              min_le_min_right t (by
                rw [hW_eq]; exact hf.linePotential_le (hlineOf_isLine r hr) R)
            have hlt_one : min (linePotential (lineOf s(q₁, q₂)) (t₁ ::ₘ t₂ ::ₘ R)) t <
                min (linePotential (lineOf s(q₁, q₂)) W) t := by omega
            have hsum_lt := Finset.sum_lt_sum hle_all ⟨s(q₁, q₂), he₁_tti, hlt_one⟩
            dsimp only [Φ_TTI]; omega
          have ⟨hCT_m, hη_m⟩ := hCT_η_step (t₁ := t₁) (t₂ := t₂)
          have hmul_lib : (5 * n + 3) * Φ_lib (t₁ ::ₘ t₂ ::ₘ R) ≤ (5 * n + 3) * Φ_lib W :=
            Nat.mul_le_mul_left _ hlib_m
          have hmul_tti : (4 * n + 3) * (Φ_TTI (t₁ ::ₘ t₂ ::ₘ R) + Φ_TTO (t₁ ::ₘ t₂ ::ₘ R) + 1) ≤
              (4 * n + 3) * (Φ_TTI W + Φ_TTO W) :=
            Nat.mul_le_mul_left _ (by omega)
          rw [mul_add, mul_one] at hmul_tti
          exact hfinish hf (by dsimp only [Ψ]; omega)
        · by_cases he₁_TT : ∀ x ∈ e₁, x ∈ T
          · -- Case 2: `e₁` is `TTO` (`∀ x ∈ e₁, x ∈ T` and `e₁ ∉ ttiPairs`)!
            induction e₁ using Sym2.ind with | _ q₁ q₃ =>
            have hq₁T : q₁ ∈ T := he₁_TT q₁ (by simp)
            have hq₃T : q₃ ∈ T := he₁_TT q₃ (by simp)
            have hq₁₃ : q₁ ≠ q₃ := Sym2.mk_isDiag_iff.not.mp (hvW.not_isDiag he₁W)
            have hdisj_open : Disjoint (openSegment ℝ q₁ q₃) (convexHull ℝ (C₀ : Set Point)) := by
              rw [Set.disjoint_iff_inter_eq_empty]
              by_contra hne
              apply he₁_tti
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_image.mpr ⟨(q₁, q₃), Finset.mem_offDiag.mpr ⟨hq₁T, hq₃T, hq₁₃⟩, rfl⟩,
                  q₁, hq₁T, q₃, hq₃T, hq₁₃, rfl, Set.nonempty_iff_ne_empty.mpr hne⟩
            have hdisj_seg : Disjoint (segment ℝ q₁ q₃)
                (interior (convexHull ℝ (C₀ : Set Point))) := by
              rw [Set.disjoint_left]
              intro z hz_seg hz_int
              rcases eq_or_ne z q₁ with rfl | hz1
              · exact hTout₀ z hq₁T (interior_subset hz_int)
              · rcases eq_or_ne z q₃ with rfl | hz3
                · exact hTout₀ z hq₃T (interior_subset hz_int)
                · have hz_open : z ∈ openSegment ℝ q₁ q₃ := by
                    obtain ⟨α, β, hα0, hβ0, hsum, hzeq⟩ := hz_seg
                    refine ⟨α, β, lt_of_le_of_ne hα0 (fun h ↦ hz3 (by
                      rw [← hzeq, ← h, zero_smul, zero_add, (show β = 1 by linarith), one_smul])),
                      lt_of_le_of_ne hβ0 (fun h ↦ hz1 (by
                      rw [← hzeq, ← h, zero_smul, add_zero, (show α = 1 by linarith), one_smul])),
                      hsum, hzeq⟩
                  exact Set.disjoint_left.mp hdisj_open hz_open (interior_subset hz_int)
            -- `e₂` MUST have an endpoint `q₂ ∈ T` (a `TTO`-segment cannot cross a `CC`-segment).
            obtain ⟨q₂, q₄, hq₂T, rfl⟩ : ∃ q₂ q₄ : Point, q₂ ∈ T ∧ e₂ = s(q₂, q₄) := by
              induction e₂ using Sym2.ind with | _ x y =>
              by_cases hxT : x ∈ T
              · exact ⟨x, y, hxT, rfl⟩
              · by_cases hyT : y ∈ T
                · exact ⟨y, x, hyT, Sym2.eq_swap⟩
                · exfalso
                  have hxC : x ∈ C₀ :=
                    (Finset.mem_union.mp (hvW.mem_endpoints he₂W (by simp))).resolve_right hxT
                  have hyC : y ∈ C₀ :=
                    (Finset.mem_union.mp (hvW.mem_endpoints he₂W (by simp))).resolve_right hyT
                  obtain ⟨t', u', ht'0, ht'1, hu'0, hu'1, hm⟩ :=
                    ((segCross_mk ..).mp hcr_e).exists_inter_params
                  exact Set.disjoint_left.mp hdisj_open
                    ⟨1 - t', t', by linarith, ht'0, by ring, rfl⟩
                    (hm ▸ convex_convexHull ℝ _
                      (subset_convexHull ℝ _ (Finset.mem_coe.mpr hxC))
                      (subset_convexHull ℝ _ (Finset.mem_coe.mpr hyC))
                      (by linarith) hu'0.le (by ring))
            have hpc : ProperCross q₁ q₃ q₂ q₄ := (segCross_mk ..).mp hcr_e
            obtain ⟨_, _, h1_1, h1_2, hne1, hq1_1, hq1_2, hgp1⟩ := htan_spec q₁ hq₁T
            obtain ⟨_, _, h2_1, h2_2, hne2, hq2_1, hq2_2, hgp2⟩ := htan_spec q₂ hq₂T
            obtain ⟨_, _, h3_1, h3_2, hne3, hq3_1, hq3_2, hgp3⟩ := htan_spec q₃ hq₃T
            obtain ⟨ℓ, hℓ_in, hℓ_cr⟩ := lem_criticalTangent (convex_convexHull ℝ _) hintC₀ hpc
              (hTout₀ q₁ hq₁T) (hTout₀ q₂ hq₂T) (hTout₀ q₃ hq₃T) hdisj_seg
              h1_1 hq1_1 h1_2 hq1_2 hne1 h2_1 hq2_1 h2_2 hq2_2 hne2 h3_1 hq3_1 h3_2 hq3_2 hne3
              ⟨(hgp1 q₂ hq₂T hpc.ne_13.symm).1, (hgp1 q₃ hq₃T hpc.ne_12.symm).1,
                (hgp1 q₂ hq₂T hpc.ne_13.symm).2, (hgp1 q₃ hq₃T hpc.ne_12.symm).2⟩
              ⟨(hgp2 q₁ hq₁T hpc.ne_13).1, (hgp2 q₃ hq₃T hpc.ne_23).1,
                (hgp2 q₁ hq₁T hpc.ne_13).2, (hgp2 q₃ hq₃T hpc.ne_23).2⟩
              ⟨(hgp3 q₁ hq₁T hpc.ne_12).1, (hgp3 q₂ hq₂T hpc.ne_23.symm).1,
                (hgp3 q₁ hq₁T hpc.ne_12).2, (hgp3 q₂ hq₂T hpc.ne_23.symm).2⟩
            have hnot_cross_of_mem : ∀ {L : AffineSubspace ℝ Point} {a b : Point}, IsLine L →
                a ∈ L → ¬ LineCrossSeg L s(a, b) := by
              intro L a b hL ha hlc
              obtain ⟨v, _, c, hnorm⟩ := hL.exists_normal
              rw [lineCrossSeg_iff_of_normal hnorm, (hnorm a).mp ha, sub_self, zero_mul] at hlc
              exact lt_irrefl 0 hlc
            have hdrop_of_tan : ∀ (q_hit : Point) (ℓ_hit : AffineSubspace ℝ Point),
                q_hit ∈ T → (ℓ_hit = ℓ₁ q_hit ∨ ℓ_hit = ℓ₂ q_hit) →
                IsLine ℓ_hit → q_hit ∈ ℓ_hit →
                (LineCrossSeg ℓ_hit s(q₁, q₃) ∨ LineCrossSeg ℓ_hit s(q₂, q₄)) →
                (q_hit = q₁ ∨ q_hit = q₃ ∨ q_hit = q₂) →
                ReachableRI
                  (fun W₁ ↦ IsValidMultigraph P₀ W₁ ∧ W₁.card = n ∧
                    ∀ r₁ ∈ W₁, ∀ r₂ ∈ W₁, ((∃ q ∈ T, q ∈ r₁) ∨ (∃ q ∈ T, q ∈ r₂)) →
                      ¬ SegCross r₁ r₂) W k := by
              intro q_hit ℓ_hit hqT hℓ_or hℓ_line hq_on hcr_or hq_case
              obtain ⟨t₁, t₂, hf, hdrop_lp⟩ : ∃ t₁ t₂ : Sym2 Point,
                  IsFlipOutcome s(q₁, q₃) s(q₂, q₄) t₁ t₂ ∧
                  linePotential ℓ_hit (t₁ ::ₘ t₂ ::ₘ R) < linePotential ℓ_hit W := by
                rcases hq_case with hq_eq | hq_eq | hq_eq <;> rw [hq_eq] at hq_on
                · have hlc24 : LineCrossSeg ℓ_hit s(q₂, q₄) :=
                    hcr_or.resolve_left (hnot_cross_of_mem hℓ_line hq_on)
                  obtain ⟨t₁, t₂, hf, hlt⟩ :=
                    exists_flip_linePotential_lt hcr_e hℓ_line hq_on hlc24 R
                  exact ⟨t₁, t₂, hf, hW_eq.symm ▸ hlt⟩
                · have hlc24 : LineCrossSeg ℓ_hit s(q₂, q₄) :=
                    hcr_or.resolve_left (fun h ↦ hnot_cross_of_mem hℓ_line hq_on
                      (by rwa [Sym2.eq_swap]))
                  have hcr' : SegCross s(q₃, q₁) s(q₂, q₄) := by rwa [Sym2.eq_swap]
                  obtain ⟨t₁, t₂, hf, hlt⟩ :=
                    exists_flip_linePotential_lt hcr' hℓ_line hq_on hlc24 R
                  rw [Sym2.eq_swap (a := q₃) (b := q₁)] at hf hlt
                  exact ⟨t₁, t₂, hf, hW_eq.symm ▸ hlt⟩
                · have hlc13 : LineCrossSeg ℓ_hit s(q₁, q₃) :=
                    hcr_or.resolve_right (hnot_cross_of_mem hℓ_line hq_on)
                  obtain ⟨t₁, t₂, hf, hlt⟩ :=
                    exists_flip_linePotential_lt hcr_e.symm hℓ_line hq_on hlc13 R
                  rw [Multiset.cons_swap s(q₂, q₄) s(q₁, q₃)] at hlt
                  have hf' : IsFlipOutcome s(q₁, q₃) s(q₂, q₄) t₁ t₂ := by
                    obtain ⟨hcr', a, b, c, d, h1, h2, hpair⟩ := (isFlipOutcome_iff ..).mp hf
                    refine (isFlipOutcome_iff ..).mpr ⟨hcr'.symm, c, d, a, b, h2, h1, ?_⟩
                    rcases hpair with h | h
                    · left; rw [Sym2.eq_swap (a := c), Sym2.eq_swap (a := d)]; exact h
                    · right; rw [Sym2.eq_swap (a := c), Sym2.eq_swap (a := d)]
                      exact h.trans (Multiset.pair_comm _ _)
                  exact ⟨t₁, t₂, hf', hW_eq.symm ▸ hlt⟩
              have hfs : FlipStep W (t₁ ::ₘ t₂ ::ₘ R) :=
                flipStep_iff.mpr ⟨R, s(q₁, q₃), s(q₂, q₄), t₁, t₂, hW_eq, rfl, hf⟩
              have ⟨hlib_m, hTTI_m, _⟩ := hmono_flip hfs
              have hTTO_lt : Φ_TTO (t₁ ::ₘ t₂ ::ₘ R) + 1 ≤ Φ_TTO W := by
                have hle_all : ∀ q ∈ T,
                    linePotential (ℓ₁ q) (t₁ ::ₘ t₂ ::ₘ R) +
                      linePotential (ℓ₂ q) (t₁ ::ₘ t₂ ::ₘ R) ≤
                    linePotential (ℓ₁ q) W + linePotential (ℓ₂ q) W := fun q hq ↦
                  Nat.add_le_add
                    (by rw [hW_eq]; exact hf.linePotential_le (htan_spec q hq).2.2.1.isLine R)
                    (by rw [hW_eq]; exact hf.linePotential_le (htan_spec q hq).2.2.2.1.isLine R)
                have hlt_one : linePotential (ℓ₁ q_hit) (t₁ ::ₘ t₂ ::ₘ R) +
                    linePotential (ℓ₂ q_hit) (t₁ ::ₘ t₂ ::ₘ R) <
                    linePotential (ℓ₁ q_hit) W + linePotential (ℓ₂ q_hit) W := by
                  have h1le : linePotential (ℓ₁ q_hit) (t₁ ::ₘ t₂ ::ₘ R) ≤
                      linePotential (ℓ₁ q_hit) W := by
                    rw [hW_eq]; exact hf.linePotential_le (htan_spec q_hit hqT).2.2.1.isLine R
                  have h2le : linePotential (ℓ₂ q_hit) (t₁ ::ₘ t₂ ::ₘ R) ≤
                      linePotential (ℓ₂ q_hit) W := by
                    rw [hW_eq]; exact hf.linePotential_le (htan_spec q_hit hqT).2.2.2.1.isLine R
                  rcases hℓ_or with rfl | rfl <;> omega
                have := Finset.sum_lt_sum hle_all ⟨q_hit, hqT, hlt_one⟩
                dsimp only [Φ_TTO]; omega
              have ⟨hCT_m, hη_m⟩ := hCT_η_step (t₁ := t₁) (t₂ := t₂)
              have hmul_lib : (5 * n + 3) * Φ_lib (t₁ ::ₘ t₂ ::ₘ R) ≤ (5 * n + 3) * Φ_lib W :=
                Nat.mul_le_mul_left _ hlib_m
              have hmul_tto :
                  (4 * n + 3) * (Φ_TTI (t₁ ::ₘ t₂ ::ₘ R) + Φ_TTO (t₁ ::ₘ t₂ ::ₘ R) + 1) ≤
                  (4 * n + 3) * (Φ_TTI W + Φ_TTO W) :=
                Nat.mul_le_mul_left _ (by omega)
              rw [mul_add, mul_one] at hmul_tto
              exact hfinish hf (by dsimp only [Ψ]; omega)
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hℓ_in
            rcases hℓ_in with rfl | rfl | rfl | rfl | rfl | rfl
            · exact hdrop_of_tan q₁ (ℓ₁ q₁) hq₁T (Or.inl rfl) h1_1.isLine hq1_1 hℓ_cr (Or.inl rfl)
            · exact hdrop_of_tan q₁ (ℓ₂ q₁) hq₁T (Or.inr rfl) h1_2.isLine hq1_2 hℓ_cr (Or.inl rfl)
            · exact hdrop_of_tan q₂ (ℓ₁ q₂) hq₂T (Or.inl rfl) h2_1.isLine hq2_1 hℓ_cr
                (Or.inr (Or.inr rfl))
            · exact hdrop_of_tan q₂ (ℓ₂ q₂) hq₂T (Or.inr rfl) h2_2.isLine hq2_2 hℓ_cr
                (Or.inr (Or.inr rfl))
            · exact hdrop_of_tan q₃ (ℓ₁ q₃) hq₃T (Or.inl rfl) h3_1.isLine hq3_1 hℓ_cr
                (Or.inr (Or.inl rfl))
            · exact hdrop_of_tan q₃ (ℓ₂ q₃) hq₃T (Or.inr rfl) h3_2.isLine hq3_2 hℓ_cr
                (Or.inr (Or.inl rfl))
          · -- Case 3 & Case 4: `e₁` is `CT` (`q₁ ∈ T, c₁ ∈ C₀`), and `e₂` is either `CT` or `CC`!
            obtain ⟨q₁, c₁, hq₁T, hc₁C, rfl⟩ :
                ∃ q₁ c₁ : Point, q₁ ∈ T ∧ c₁ ∈ C₀ ∧ e₁ = s(q₁, c₁) := by
              obtain ⟨q₁, hq₁T, hq₁_e₁⟩ := he₁T
              induction e₁ using Sym2.ind with | _ x y =>
              simp only [Sym2.mem_iff] at hq₁_e₁
              rcases hq₁_e₁ with rfl | rfl
              · have hy_notT : y ∉ T := fun hyT ↦ he₁_TT (fun z hz ↦ by
                  simp only [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> assumption)
                exact ⟨q₁, y, hq₁T,
                  (Finset.mem_union.mp (hvW.mem_endpoints he₁W (by simp))).resolve_right hy_notT,
                  rfl⟩
              · have hx_notT : x ∉ T := fun hxT ↦ he₁_TT (fun z hz ↦ by
                  simp only [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> assumption)
                exact ⟨q₁, x, hq₁T,
                  (Finset.mem_union.mp (hvW.mem_endpoints he₁W (by simp))).resolve_right hx_notT,
                  Sym2.eq_swap⟩
            by_cases he₂_hasT : ∃ q ∈ T, q ∈ e₂
            · -- Case 3: `CT × CT → TT + CC` (`Φ_CT` drops by 2, `η` doesn't increase)!
              obtain ⟨q₂, c₂, hq₂T, hc₂C, rfl⟩ :
                  ∃ q₂ c₂ : Point, q₂ ∈ T ∧ c₂ ∈ C₀ ∧ e₂ = s(q₂, c₂) := by
                obtain ⟨q₂, hq₂T, hq₂_e₂⟩ := he₂_hasT
                have he₂_notTT : ¬ ∀ x ∈ e₂, x ∈ T := fun h ↦ he₁_TT (hprio1 h)
                induction e₂ using Sym2.ind with | _ x y =>
                simp only [Sym2.mem_iff] at hq₂_e₂
                rcases hq₂_e₂ with rfl | rfl
                · have hy_notT : y ∉ T := fun hyT ↦ he₂_notTT (fun z hz ↦ by
                    simp only [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> assumption)
                  exact ⟨q₂, y, hq₂T,
                    (Finset.mem_union.mp (hvW.mem_endpoints he₂W (by simp))).resolve_right hy_notT,
                    rfl⟩
                · have hx_notT : x ∉ T := fun hxT ↦ he₂_notTT (fun z hz ↦ by
                    simp only [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> assumption)
                  exact ⟨q₂, x, hq₂T,
                    (Finset.mem_union.mp (hvW.mem_endpoints he₂W (by simp))).resolve_right hx_notT,
                    Sym2.eq_swap⟩
              have hf : IsFlipOutcome s(q₁, c₁) s(q₂, c₂) s(q₁, q₂) s(c₁, c₂) :=
                (isFlipOutcome_iff ..).mpr ⟨hcr_e, q₁, c₁, q₂, c₂, rfl, rfl, Or.inl rfl⟩
              have hfs : FlipStep W (s(q₁, q₂) ::ₘ s(c₁, c₂) ::ₘ R) :=
                flipStep_iff.mpr ⟨R, s(q₁, c₁), s(q₂, c₂), s(q₁, q₂), s(c₁, c₂), hW_eq, rfl, hf⟩
              have ⟨hlib_m, hTTI_m, hTTO_m⟩ := hmono_flip hfs
              have hnot_TT : ¬ isCT s(q₁, q₂) := fun ⟨_, c, hcC, hcm⟩ ↦ by
                simp only [Sym2.mem_iff] at hcm; rcases hcm with rfl | rfl <;>
                  exact hdisj_TC _ ‹_› hcC
              have hnot_CC : ¬ isCT s(c₁, c₂) := fun ⟨⟨q, hqT, hqm⟩, _⟩ ↦ by
                simp only [Sym2.mem_iff] at hqm; rcases hqm with rfl | rfl <;>
                  exact hdisj_TC q hqT ‹_›
              have his1 : isCT s(q₁, c₁) := ⟨⟨q₁, hq₁T, by simp⟩, ⟨c₁, hc₁C, by simp⟩⟩
              have his2 : isCT s(q₂, c₂) := ⟨⟨q₂, hq₂T, by simp⟩, ⟨c₂, hc₂C, by simp⟩⟩
              have hCT_drop : Φ_CT (s(q₁, q₂) ::ₘ s(c₁, c₂) ::ₘ R) + 2 = Φ_CT W := by
                dsimp only [Φ_CT]
                rw [hW_eq, Multiset.filter_cons, Multiset.filter_cons,
                  Multiset.filter_cons, Multiset.filter_cons]
                simp only [hnot_TT, hnot_CC, his1, his2, ↓reduceIte, zero_add,
                  Multiset.card_add, Multiset.card_singleton]; omega
              have hη_le : η (s(q₁, q₂) ::ₘ s(c₁, c₂) ::ₘ R) ≤ η W := by
                dsimp only [η]
                rw [hW_eq, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons,
                  Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_cons,
                  Multiset.sum_cons, hrankCT_zero_of_not_CT _ hnot_TT,
                  hrankCT_zero_of_not_CT _ hnot_CC]; omega
              have hmul_lib :
                  (5 * n + 3) * Φ_lib (s(q₁, q₂) ::ₘ s(c₁, c₂) ::ₘ R) ≤ (5 * n + 3) * Φ_lib W :=
                Nat.mul_le_mul_left _ hlib_m
              have hmul_tt :
                  (4 * n + 3) *
                    (Φ_TTI (s(q₁, q₂) ::ₘ s(c₁, c₂) ::ₘ R) +
                      Φ_TTO (s(q₁, q₂) ::ₘ s(c₁, c₂) ::ₘ R)) ≤
                  (4 * n + 3) * (Φ_TTI W + Φ_TTO W) :=
                Nat.mul_le_mul_left _ (Nat.add_le_add hTTI_m hTTO_m)
              exact hfinish hf (by dsimp only [Ψ]; omega)
            · -- Case 4: `CT × CC → CT + CC` (`η` strictly drops by `≥ 1`, `Φ_CT` unchanged)!
              induction e₂ using Sym2.ind with | _ c₃ c₄ =>
              have hc₃C : c₃ ∈ C₀ :=
                (Finset.mem_union.mp (hvW.mem_endpoints he₂W (by simp))).resolve_right
                  (fun h ↦ he₂_hasT ⟨c₃, h, by simp⟩)
              have hc₄C : c₄ ∈ C₀ :=
                (Finset.mem_union.mp (hvW.mem_endpoints he₂W (by simp))).resolve_right
                  (fun h ↦ he₂_hasT ⟨c₄, h, by simp⟩)
              obtain ⟨t', u', ht'0, ht'1, hu'0, hu'1, hm⟩ :=
                ((segCross_mk ..).mp hcr_e).exists_inter_params
              have hm_lt : inner ℝ (sepV q₁) ((1 - u') • c₃ + u' • c₄) <
                  inner ℝ (sepV q₁) c₁ := by
                rw [← hm, inner_add_right, real_inner_smul_right, real_inner_smul_right]
                have := hsepV_lt q₁ hq₁T c₁ hc₁C; nlinarith
              rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at hm_lt
              have hlt_or : inner ℝ (sepV q₁) c₃ < inner ℝ (sepV q₁) c₁ ∨
                  inner ℝ (sepV q₁) c₄ < inner ℝ (sepV q₁) c₁ := by
                by_contra hboth; push Not at hboth; nlinarith
              have hstep_cc : ∀ (c_in c_out : Point), c_in ∈ C₀ → c_out ∈ C₀ →
                  inner ℝ (sepV q₁) c_in < inner ℝ (sepV q₁) c₁ →
                  IsFlipOutcome s(q₁, c₁) s(c₃, c₄) s(q₁, c_in) s(c₁, c_out) →
                  ReachableRI
                    (fun W₁ ↦ IsValidMultigraph P₀ W₁ ∧ W₁.card = n ∧
                      ∀ r₁ ∈ W₁, ∀ r₂ ∈ W₁, ((∃ q ∈ T, q ∈ r₁) ∨ (∃ q ∈ T, q ∈ r₂)) →
                        ¬ SegCross r₁ r₂) W k := by
                intro c_in c_out hcin hcout hlt_in hf
                have hfs : FlipStep W (s(q₁, c_in) ::ₘ s(c₁, c_out) ::ₘ R) :=
                  flipStep_iff.mpr ⟨R, s(q₁, c₁), s(c₃, c₄), s(q₁, c_in), s(c₁, c_out),
                    hW_eq, rfl, hf⟩
                have ⟨hlib_m, hTTI_m, hTTO_m⟩ := hmono_flip hfs
                have hCT_in : isCT s(q₁, c_in) := ⟨⟨q₁, hq₁T, by simp⟩, ⟨c_in, hcin, by simp⟩⟩
                have hCT_1 : isCT s(q₁, c₁) := ⟨⟨q₁, hq₁T, by simp⟩, ⟨c₁, hc₁C, by simp⟩⟩
                have hno_out : ¬ isCT s(c₁, c_out) := fun ⟨⟨q, hqT, hqm⟩, _⟩ ↦ by
                  simp only [Sym2.mem_iff] at hqm; rcases hqm with rfl | rfl <;>
                    exact hdisj_TC q hqT ‹_›
                have hno_34 : ¬ isCT s(c₃, c₄) := fun ⟨⟨q, hqT, hqm⟩, _⟩ ↦ by
                  simp only [Sym2.mem_iff] at hqm; rcases hqm with rfl | rfl <;>
                    exact hdisj_TC q hqT ‹_›
                have hCT_eq : Φ_CT (s(q₁, c_in) ::ₘ s(c₁, c_out) ::ₘ R) = Φ_CT W := by
                  dsimp only [Φ_CT]
                  rw [hW_eq, Multiset.filter_cons, Multiset.filter_cons,
                    Multiset.filter_cons, Multiset.filter_cons]
                  simp only [hCT_in, hCT_1, hno_out, hno_34, ↓reduceIte, zero_add,
                    Multiset.card_add, Multiset.card_singleton]
                have hrank_lt : rankCT s(q₁, c_in) < rankCT s(q₁, c₁) := by
                  rw [hrankCT_eq hq₁T hcin, hrankCT_eq hq₁T hc₁C]
                  apply Finset.card_lt_card
                  rw [Finset.ssubset_iff_of_subset]
                  · exact ⟨c_in, Finset.mem_filter.mpr ⟨hcin, hlt_in⟩,
                      fun h ↦ lt_irrefl _ (Finset.mem_filter.mp h).2⟩
                  · intro x hx; rw [Finset.mem_filter] at hx ⊢
                    exact ⟨hx.1, hx.2.trans hlt_in⟩
                have hη_lt : η (s(q₁, c_in) ::ₘ s(c₁, c_out) ::ₘ R) + 1 ≤ η W := by
                  dsimp only [η]
                  rw [hW_eq, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons,
                    Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_cons,
                    Multiset.sum_cons, hrankCT_zero_of_not_CT _ hno_out,
                    hrankCT_zero_of_not_CT _ hno_34]; omega
                have hmul_lib :
                    (5 * n + 3) * Φ_lib (s(q₁, c_in) ::ₘ s(c₁, c_out) ::ₘ R) ≤
                      (5 * n + 3) * Φ_lib W :=
                  Nat.mul_le_mul_left _ hlib_m
                have hmul_tt :
                    (4 * n + 3) *
                      (Φ_TTI (s(q₁, c_in) ::ₘ s(c₁, c_out) ::ₘ R) +
                        Φ_TTO (s(q₁, c_in) ::ₘ s(c₁, c_out) ::ₘ R)) ≤
                    (4 * n + 3) * (Φ_TTI W + Φ_TTO W) :=
                  Nat.mul_le_mul_left _ (Nat.add_le_add hTTI_m hTTO_m)
                exact hfinish hf (by dsimp only [Ψ]; omega)
              rcases hlt_or with h3 | h4
              · exact hstep_cc c₃ c₄ hc₃C hc₄C h3
                  ((isFlipOutcome_iff ..).mpr ⟨hcr_e, q₁, c₁, c₃, c₄, rfl, rfl, Or.inl rfl⟩)
              · exact hstep_cc c₄ c₃ hc₄C hc₃C h4
                  ((isFlipOutcome_iff ..).mpr ⟨hcr_e, q₁, c₁, c₃, c₄, rfl, rfl, Or.inr rfl⟩)
  -- 4. Combine Phase 1 (`≤ 35 * t^3 * n`) + Phase 2 (`untangleRI_convex_linear`, `≤ n`)!
  rw [add_comm]
  refine ((hPh1 (Ψ S) S le_rfl hv₀ hM rfl).mono_budget hΨ_init).trans (fun W₁ hW₁ ↦ ?_)
  rcases hW₁ with ⟨hvW₁, hcardW₁, hnoT⟩
  let W_CC := W₁.filter (fun s ↦ ¬ ∃ q ∈ T, q ∈ s)
  let W_T := W₁.filter (fun s ↦ ∃ q ∈ T, q ∈ s)
  have hW₁_sp : W₁ = W_CC + W_T := by rw [add_comm]; exact (Multiset.filter_add_not _ W₁).symm
  have hvCC : IsValidMultigraph C₀ W_CC := by
    rw [isValidMultigraph_iff]
    refine ⟨hgenC₀, fun s hs ↦ ?_⟩
    have hsW := (Multiset.mem_filter.mp hs).1
    have hno := (Multiset.mem_filter.mp hs).2
    exact ⟨hvW₁.not_isDiag hsW, fun z hz ↦
      (Finset.mem_union.mp (hvW₁.mem_endpoints hsW hz)).resolve_right (fun hzT ↦ hno ⟨z, hzT, hz⟩)⟩
  have hPh2_raw := untangleRI_convex_linear hconv₀ hvCC
  have hPh2_pres : ∀ {Q_pred : Multiset (Sym2 Point) → Prop} {M : Multiset (Sym2 Point)} {k : ℕ},
      IsValidMultigraph C₀ M → (∀ s ∈ W_T, ∀ r ∈ M, ¬ SegCross s r) →
      ReachableRI Q_pred M k →
      ReachableRI (fun W ↦ Q_pred W ∧ ∀ s ∈ W_T, ∀ r ∈ W, ¬ SegCross s r) M k := by
    intro Q_pred M k hvM hnoM hrun
    induction hrun with
    | done hQ => exact ReachableRI.done ⟨hQ, hnoM⟩
    | @step S_a S_b k_a hfs _ ih =>
      obtain ⟨R_a, s₁, s₂, t₁, t₂, hS, rfl, hf⟩ := flipStep_iff.mp hfs
      refine ReachableRI.step hfs (ih (hf.validMultigraph (hS ▸ hvM)) ?_)
      intro s hs r hr
      have hno₁ : ¬ SegCross s s₁ := hnoM s hs s₁ (by rw [hS]; simp)
      have hno₂ : ¬ SegCross s s₂ := hnoM s hs s₂ (by rw [hS]; simp)
      have hnot_int : ∀ a b c d : Point, s₁ = s(a, b) → s₂ = s(c, d) →
          ∀ x ∈ s, x ∉ interior (convexHull ℝ ({a, b, c, d} : Set Point)) := by
        intro a b c d h1 h2 x hx hint
        have hsub : ({a, b, c, d} : Set Point) ⊆ (C₀ : Set Point) := by
          intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact Finset.mem_coe.mpr
              (hvM.mem_endpoints (s := s₁) (by rw [hS]; simp) (by rw [h1]; simp))
          · exact Finset.mem_coe.mpr
              (hvM.mem_endpoints (s := s₁) (by rw [hS]; simp) (by rw [h1]; simp))
          · exact Finset.mem_coe.mpr
              (hvM.mem_endpoints (s := s₂) (by rw [hS]; simp) (by rw [h2]; simp))
          · exact Finset.mem_coe.mpr
              (hvM.mem_endpoints (s := s₂) (by rw [hS]; simp) (by rw [h2]; simp))
        have hintC : x ∈ interior (convexHull ℝ (C₀ : Set Point)) :=
          interior_mono (convexHull_mono hsub) hint
        have hxP := hvW₁.mem_endpoints (Multiset.mem_filter.mp hs).1 hx
        rcases Finset.mem_union.mp hxP with hxC | hxT
        · exact notMem_interior_convexHull_of_isInConvexPosition hconv₀ Set.Subset.rfl hxC hintC
        · exact hTout₀ x hxT (interior_subset hintC)
      have ⟨ht₁, ht₂⟩ := hf.not_segCross_of_not_mem_interior hno₁ hno₂ hnot_int
      rcases Multiset.mem_cons.mp hr with rfl | hr'
      · exact ht₁
      · rcases Multiset.mem_cons.mp hr' with rfl | hrR
        · exact ht₂
        · exact hnoM s hs r (by
            rw [hS]
            exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hrR))
  have hno_init : ∀ s ∈ W_T, ∀ r ∈ W_CC, ¬ SegCross s r := fun s hs r hr ↦
    hnoT s (Multiset.mem_filter.mp hs).1 r (Multiset.mem_filter.mp hr).1
      (Or.inl (Multiset.mem_filter.mp hs).2)
  have hPh2 := (hPh2_pres hvCC hno_init hPh2_raw).add_right (U := W_T)
  rw [← hW₁_sp] at hPh2
  have hWCC_le : W_CC.card ≤ n :=
    (Multiset.card_le_card (Multiset.filter_le (fun s ↦ ¬ ∃ q ∈ T, q ∈ s) W₁)).trans_eq hcardW₁
  refine (hPh2.mono_pred (fun W hW ↦ ?_)).mono_budget hWCC_le
  rcases hW with ⟨W_CC', rfl, hcf', hno'⟩
  rw [crossingFree_iff]; intro a ha b hb
  rcases Multiset.mem_add.mp ha with haC | haT <;> rcases Multiset.mem_add.mp hb with hbC | hbT
  · exact crossingFree_iff.mp hcf' a haC b hbC
  · exact fun hc ↦ hno' b hbT a haC hc.symm
  · exact hno' a haT b hbC
  · exact hnoT a (Multiset.mem_filter.mp haT).1 b (Multiset.mem_filter.mp hbT).1
      (Or.inl (Multiset.mem_filter.mp haT).2)

end Papers.arxiv_2307_00853
