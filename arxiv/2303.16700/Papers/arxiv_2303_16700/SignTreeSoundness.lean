module
/- Source paper attribution (adapted work):
   Adapted from: J. Leaños, Christophe Ndjatchi, and L. M. Ríos-Castro,
   "Disjointness graphs of segments in R^2 are almost all hamiltonian",
   arXiv:2303.16700 (v1), https://arxiv.org/abs/2303.16700v1.
   Copyright (c) 2023 J. Leaños, Christophe Ndjatchi, and L. M. Ríos-Castro,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization
   adapted from the preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2303_16700.SignTreeEval

/-!
# Universal Soundness of `PlanarSignTree` Evaluation

This module defines the orientation-sign context invariant `SignCtxHolds` and proves the universal
soundness theorem `hasSpanningCycle_of_evalPlanarSignTree` certifying spanning cycles in
`segmentDisjointnessGraph P` directly over arbitrary general-position planar point sets, along with
its positive, negative, radial, and radially reflected specializations.

## Main declarations

- `SignCtxHolds`, `signCtxHolds_def`, `signCtxHolds_nil`, `signCtxHolds_cons`,
  `hasSpanningCycle_of_evalPlanarSignTree`, `hasSpanningCycle_of_evalPlanarSignTree_pos`,
  `hasSpanningCycle_of_evalPlanarSignTree_neg`, `hasSpanningCycle_of_evalPlanarSignTree_radial`,
  `hasSpanningCycle_of_evalPlanarSignTree_radialReflect`.

## Source correspondence

- Section 2.3 (`Hamiltonicity.tex`, lines 434–450): soundness of orientation-sign
  decision-tree verification (`hasSpanningCycle_of_evalPlanarSignTree`) certifying spanning cycles
  of $D(P)$ directly over arbitrary general-position point sets in $\mathbb{R}^2$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_16700

/-! ### 1. Universal Soundness of `PlanarSignTree` Evaluation -/

section SignTreeSoundness

/-- Semantic invariant asserting that every recorded sign `(a, b, c, val)` (`a < b < c < n`) in
`ctx` matches the strict sign of `sgn * orientDet (p a) (p b) (p c)`. -/
@[expose]
def SignCtxHolds {n : ℕ} (sgn : ℝ) (p : Fin n → EuclideanSpace ℝ (Fin 2))
    (ctx : List (ℕ × ℕ × ℕ × Bool)) : Prop :=
  ∀ ⦃a b c : ℕ⦄ ⦃val : Bool⦄, (a, b, c, val) ∈ ctx →
    ∀ (ha : a < b) (hb : b < c) (hc : c < n),
      if val then
        0 < sgn * orientDet (p ⟨a, Nat.lt_trans ha (Nat.lt_trans hb hc)⟩)
          (p ⟨b, Nat.lt_trans hb hc⟩) (p ⟨c, hc⟩)
      else
        sgn * orientDet (p ⟨a, Nat.lt_trans ha (Nat.lt_trans hb hc)⟩)
          (p ⟨b, Nat.lt_trans hb hc⟩) (p ⟨c, hc⟩) < 0

/-- Definitional unfolding of `SignCtxHolds`. -/
theorem signCtxHolds_def {n : ℕ} (sgn : ℝ) (p : Fin n → EuclideanSpace ℝ (Fin 2))
    (ctx : List (ℕ × ℕ × ℕ × Bool)) :
    SignCtxHolds sgn p ctx =
      ∀ ⦃a b c : ℕ⦄ ⦃val : Bool⦄, (a, b, c, val) ∈ ctx →
        ∀ (ha : a < b) (hb : b < c) (hc : c < n),
          if val then
            0 < sgn * orientDet (p ⟨a, Nat.lt_trans ha (Nat.lt_trans hb hc)⟩)
              (p ⟨b, Nat.lt_trans hb hc⟩) (p ⟨c, hc⟩)
          else
            sgn * orientDet (p ⟨a, Nat.lt_trans ha (Nat.lt_trans hb hc)⟩)
              (p ⟨b, Nat.lt_trans hb hc⟩) (p ⟨c, hc⟩) < 0 := rfl

@[simp]
theorem signCtxHolds_nil {n : ℕ} (sgn : ℝ) (p : Fin n → EuclideanSpace ℝ (Fin 2)) :
    SignCtxHolds sgn p [] := by
  intro _ _ _ _ hmem
  cases hmem

@[simp, grind =]
theorem signCtxHolds_cons {n : ℕ} (sgn : ℝ) (p : Fin n → EuclideanSpace ℝ (Fin 2))
    (a b c : ℕ) (val : Bool) (ctx : List (ℕ × ℕ × ℕ × Bool)) :
    SignCtxHolds sgn p ((a, b, c, val) :: ctx) ↔
      (∀ (ha : a < b) (hb : b < c) (hc : c < n),
        if val then
          0 < sgn * orientDet (p ⟨a, Nat.lt_trans ha (Nat.lt_trans hb hc)⟩)
            (p ⟨b, Nat.lt_trans hb hc⟩) (p ⟨c, hc⟩)
        else
          sgn * orientDet (p ⟨a, Nat.lt_trans ha (Nat.lt_trans hb hc)⟩)
            (p ⟨b, Nat.lt_trans hb hc⟩) (p ⟨c, hc⟩) < 0) ∧
      SignCtxHolds sgn p ctx := by
  refine ⟨fun h ↦ ⟨h List.mem_cons_self, fun _ _ _ _ hm ↦ h (List.mem_cons_of_mem _ hm)⟩, ?_⟩
  rintro ⟨hhead, htail⟩ a' b' c' val' hm ha hb hc
  rcases List.mem_cons.mp hm with heq | hmem
  · cases heq; exact hhead ha hb hc
  · exact htail hmem ha hb hc

private def signRealMatch (val : Bool) (x : ℝ) : Prop :=
  if val then 0 < x else x < 0

private lemma signRealMatch_neg (val : Bool) (x : ℝ) :
    signRealMatch (!val) (-x) ↔ signRealMatch val x := by
  cases val <;> simp [signRealMatch]

private lemma lookupCtxSign_mem {ctx : List (ℕ × ℕ × ℕ × Bool)} {a b c : ℕ} {s : Bool}
    (h : lookupCtxSign ctx a b c = some s) :
    (a, b, c, s) ∈ ctx := by
  induction ctx with
  | nil => simp only [lookupCtxSign_nil, reduceCtorEq] at h
  | cons entry rest ih =>
    rcases entry with ⟨x, y, z, s'⟩
    simp only [lookupCtxSign_cons] at h
    split_ifs at h with heq
    · simp only [Bool.and_eq_true, beq_iff_eq] at heq
      simp only [Option.some.injEq] at h
      rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩
      subst h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

private lemma lookupSortedSign_sound {n : ℕ} [NeZero n] {sgn : ℝ}
    {p : Fin n → EuclideanSpace ℝ (Fin 2)}
    (h0 : ∀ ⦃i j : Fin n⦄, 0 < i → i < j → 0 < sgn * orientDet (p 0) (p i) (p j))
    {ctx : List (ℕ × ℕ × ℕ × Bool)} (hctx : SignCtxHolds sgn p ctx)
    {x y z : ℕ} (hxy : x < y) (hyz : y < z) (hzn : z < n)
    {s : Bool} (hlook : lookupSortedSign ctx x y z = some s) :
    signRealMatch s
      (sgn * orientDet (p ⟨x, Nat.lt_trans hxy (Nat.lt_trans hyz hzn)⟩)
        (p ⟨y, Nat.lt_trans hyz hzn⟩) (p ⟨z, hzn⟩)) := by
  rw [lookupSortedSign_def] at hlook
  split_ifs at hlook with hx0
  · rw [beq_iff_eq] at hx0
    simp only [Option.some.injEq] at hlook
    subst hx0 hlook
    have hz_eq : (⟨0, Nat.lt_trans hxy (Nat.lt_trans hyz hzn)⟩ : Fin n) = 0 :=
      Fin.ext (Fin.val_zero n).symm
    change 0 < sgn * orientDet (p ⟨0, _⟩) (p ⟨y, _⟩) (p ⟨z, hzn⟩)
    rw [hz_eq]
    exact h0 (by rw [Fin.lt_def, Fin.val_zero]; exact hxy) (by rw [Fin.lt_def]; exact hyz)
  · exact hctx (lookupCtxSign_mem hlook) hxy hyz hzn

private lemma lookupTripleSign_sound {n : ℕ} [NeZero n] {sgn : ℝ}
    (p : Fin n → EuclideanSpace ℝ (Fin 2))
    (h0 : ∀ ⦃i j : Fin n⦄, 0 < i → i < j → 0 < sgn * orientDet (p 0) (p i) (p j))
    {ctx : List (ℕ × ℕ × ℕ × Bool)} (hctx : SignCtxHolds sgn p ctx)
    {a b c : ℕ} (ha : a < n) (hb : b < n) (hc : c < n)
    {val : Bool} (hlook : lookupTripleSign ctx a b c = some val) :
    signRealMatch val (sgn * orientDet (p ⟨a, ha⟩) (p ⟨b, hb⟩) (p ⟨c, hc⟩)) := by
  rw [lookupTripleSign_def] at hlook
  have hneg_case : ∀ {x y z : ℕ} (hx : x < n) (hy : y < n) (hz : z < n)
      (hxy : x < y) (hyz : y < z) (s : Bool),
      lookupSortedSign ctx x y z = some s → (!s) = val →
      sgn * orientDet (p ⟨x, hx⟩) (p ⟨y, hy⟩) (p ⟨z, hz⟩) =
        -(sgn * orientDet (p ⟨a, ha⟩) (p ⟨b, hb⟩) (p ⟨c, hc⟩)) →
      signRealMatch val (sgn * orientDet (p ⟨a, ha⟩) (p ⟨b, hb⟩) (p ⟨c, hc⟩)) := by
    intro x y z hx hy hz hxy hyz s hls hflip hsw
    have hb0 := lookupSortedSign_sound h0 hctx hxy hyz hz hls
    rw [hsw] at hb0
    exact hflip ▸ (signRealMatch_neg (!s) (sgn * orientDet (p ⟨a, ha⟩) (p ⟨b, hb⟩) (p ⟨c, hc⟩))
      |> fun h ↦ by rw [Bool.not_not] at h; exact h.mp hb0)
  have hpos_case : ∀ {x y z : ℕ} (hx : x < n) (hy : y < n) (hz : z < n)
      (hxy : x < y) (hyz : y < z) (s : Bool),
      lookupSortedSign ctx x y z = some s → s = val →
      orientDet (p ⟨x, hx⟩) (p ⟨y, hy⟩) (p ⟨z, hz⟩) =
        orientDet (p ⟨a, ha⟩) (p ⟨b, hb⟩) (p ⟨c, hc⟩) →
      signRealMatch val (sgn * orientDet (p ⟨a, ha⟩) (p ⟨b, hb⟩) (p ⟨c, hc⟩)) := by
    intro x y z hx hy hz hxy hyz s hls heq hcyc
    have hb0 := lookupSortedSign_sound h0 hctx hxy hyz hz hls
    rwa [hcyc, heq] at hb0
  by_cases hba : b < a
  · rw [ite_eq_left hba] at hlook; dsimp only at hlook
    by_cases hca : c < a
    · rw [ite_eq_left hca] at hlook; dsimp only at hlook
      by_cases hcb : c < b
      · rw [ite_eq_left hcb] at hlook; dsimp only at hlook
        split_ifs at hlook with heq hfl
        · cases hls : lookupSortedSign ctx c b a <;> rw [hls] at hlook
          · cases hlook
          · simp only [Option.some.injEq] at hlook
            simp only [Bool.or_eq_true, beq_iff_eq, not_or] at heq
            exact hneg_case hc hb ha (lt_of_le_of_ne hcb.le heq.1) (lt_of_le_of_ne hba.le heq.2)
              _ hls hlook (by rw [orientDet_swap_left, orientDet_cycle]; ring)
        · cases hfl (by decide)
      · rw [ite_eq_right hcb] at hlook; dsimp only at hlook
        split_ifs at hlook with heq hfl
        · cases hfl
        · cases hls : lookupSortedSign ctx b c a <;> rw [hls] at hlook
          · cases hlook
          · simp only [Option.some.injEq] at hlook
            simp only [Bool.or_eq_true, beq_iff_eq, not_or] at heq
            exact hpos_case hb hc ha (lt_of_le_of_ne (not_lt.mp hcb) heq.1)
              (lt_of_le_of_ne hca.le heq.2) _ hls hlook (by simp only [orientDet_eq]; ring)
    · rw [ite_eq_right hca, ite_eq_right (by omega : ¬ a < b)] at hlook; dsimp only at hlook
      split_ifs at hlook with heq hfl
      · cases hls : lookupSortedSign ctx b a c <;> rw [hls] at hlook
        · cases hlook
        · simp only [Option.some.injEq] at hlook
          simp only [Bool.or_eq_true, beq_iff_eq, not_or] at heq
          exact hneg_case hb ha hc (lt_of_le_of_ne hba.le heq.1)
            (lt_of_le_of_ne (not_lt.mp hca) heq.2) _ hls hlook (by rw [orientDet_swap_left]; ring)
      · cases hfl rfl
  · rw [ite_eq_right hba] at hlook; dsimp only at hlook
    by_cases hcb : c < b
    · rw [ite_eq_left hcb] at hlook; dsimp only at hlook
      by_cases hca : c < a
      · rw [ite_eq_left hca] at hlook; dsimp only at hlook
        split_ifs at hlook with heq hfl
        · cases hfl
        · cases hls : lookupSortedSign ctx c a b <;> rw [hls] at hlook
          · cases hlook
          · simp only [Option.some.injEq] at hlook
            simp only [Bool.or_eq_true, beq_iff_eq, not_or] at heq
            exact hpos_case hc ha hb (lt_of_le_of_ne hca.le heq.1)
              (lt_of_le_of_ne (not_lt.mp hba) heq.2) _ hls hlook (by simp only [orientDet_eq]; ring)
      · rw [ite_eq_right hca] at hlook; dsimp only at hlook
        split_ifs at hlook with heq hfl
        · cases hls : lookupSortedSign ctx a c b <;> rw [hls] at hlook
          · cases hlook
          · simp only [Option.some.injEq] at hlook
            simp only [Bool.or_eq_true, beq_iff_eq, not_or] at heq
            exact hneg_case ha hc hb (lt_of_le_of_ne (not_lt.mp hca) heq.1)
              (lt_of_le_of_ne hcb.le heq.2) _ hls hlook (by rw [orientDet_swap_right]; ring)
        · cases hfl (by decide)
    · rw [ite_eq_right hcb, ite_eq_right hba] at hlook; dsimp only at hlook
      split_ifs at hlook with heq hfl
      · cases hfl
      · cases hls : lookupSortedSign ctx a b c <;> rw [hls] at hlook
        · cases hlook
        · simp only [Option.some.injEq] at hlook
          simp only [Bool.or_eq_true, beq_iff_eq, not_or] at heq
          exact hpos_case ha hb hc (lt_of_le_of_ne (not_lt.mp hba) heq.1)
            (lt_of_le_of_ne (not_lt.mp hcb) heq.2) _ hls hlook rfl

private lemma signRealMatch_mul {s1 s2 : Bool} {x y : ℝ}
    (hx : signRealMatch s1 x) (hy : signRealMatch s2 y) :
    if s1 == s2 then 0 < x * y else x * y < 0 := by
  cases s1 <;> cases s2 <;> simp [signRealMatch] at hx hy ⊢ <;> nlinarith

private lemma sameSomeBool_eq_true_iff {o1 o2 : Option Bool} :
    sameSomeBool o1 o2 = true ↔ ∃ s : Bool, o1 = some s ∧ o2 = some s := by
  cases o1 with
  | none => simp only [sameSomeBool_none_left, Bool.false_eq_true, reduceCtorEq, false_and,
      exists_false]
  | some s1 =>
    cases o2 with
    | none => simp only [sameSomeBool_none_right, Bool.false_eq_true, reduceCtorEq, and_false,
        exists_false]
    | some s2 =>
      simp only [sameSomeBool_some_some, beq_iff_eq, Option.some.injEq]
      exact ⟨fun h ↦ ⟨s1, rfl, h.symm⟩, fun ⟨s, h1, h2⟩ ↦ h1.trans h2.symm⟩

private lemma pairDisjointCert_sound {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {n : ℕ} [NeZero n] (hP : IsInGeneralPosition P) (p : Fin n ≃ ↥P)
    {sgn : ℝ} (hsgn : sgn ≠ 0)
    (h0 : ∀ ⦃i j : Fin n⦄, 0 < i → i < j → 0 < sgn * orientDet (p 0) (p i) (p j))
    {ctx : List (ℕ × ℕ × ℕ × Bool)}
    (hctx : SignCtxHolds sgn (fun i ↦ (p i : EuclideanSpace ℝ (Fin 2))) ctx)
    {a b c d : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n)
    (hcert : pairDisjointCert ctx (a, b) (c, d) = true) :
    Disjoint (segment ℝ (p ⟨a, ha⟩).1 (p ⟨b, hb⟩).1)
      (segment ℝ (p ⟨c, hc⟩).1 (p ⟨d, hd⟩).1) := by
  rw [pairDisjointCert_def] at hcert; dsimp only at hcert
  simp only [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, sameSomeBool_eq_true_iff,
    and_assoc] at hcert
  rcases hcert with ⟨hab, hcd, hac, had, hbc, hbd, hsep⟩
  have hpt_ne : ∀ {u v : ℕ} (hu : u < n) (hv : v < n), u ≠ v →
      (p ⟨u, hu⟩).1 ≠ (p ⟨v, hv⟩).1 := fun hu hv huv h ↦
    huv (congrArg Fin.val (p.injective (Subtype.ext h)))
  by_contra hnd
  have hcross := (not_disjoint_segment_iff_cross hP
    (p ⟨a, ha⟩).2 (p ⟨b, hb⟩).2 (p ⟨c, hc⟩).2 (p ⟨d, hd⟩).2
    (hpt_ne ha hb hab) (hpt_ne hc hd hcd) (hpt_ne ha hc hac)
    (hpt_ne ha hd had) (hpt_ne hb hc hbc) (hpt_ne hb hd hbd)).mp hnd
  obtain ⟨hcross1, hcross2⟩ := (segmentsCrossProperly_iff_orientDet hP
    (p ⟨a, ha⟩).2 (p ⟨b, hb⟩).2 (p ⟨c, hc⟩).2 (p ⟨d, hd⟩).2).mp hcross
  have hsgn_sq : 0 < sgn ^ 2 := sq_pos_of_ne_zero hsgn
  let pVal : Fin n → EuclideanSpace ℝ (Fin 2) := fun i ↦ (p i).1
  rcases hsep with ⟨s, hs1, hs2⟩ | ⟨s, hs1, hs2⟩
  · have hprod := signRealMatch_mul (lookupTripleSign_sound pVal h0 hctx ha hb hc hs1)
      (lookupTripleSign_sound pVal h0 hctx ha hb hd hs2)
    simp only [beq_self_eq_true, ↓reduceIte, pVal] at hprod; nlinarith
  · have hprod := signRealMatch_mul (lookupTripleSign_sound pVal h0 hctx hc hd ha hs1)
      (lookupTripleSign_sound pVal h0 hctx hc hd hb hs2)
    simp only [beq_self_eq_true, ↓reduceIte, pVal] at hprod; nlinarith

private noncomputable def segFunAllIndexPairs {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {n : ℕ} (p : Fin n ≃ ↥P) (k : Fin (allIndexPairs n).length) : SegmentOf P :=
  have hlt := mem_allIndexPairs_iff.mp (List.getElem_mem k.isLt)
  have ha : ((allIndexPairs n)[k.val]).1 < n := Nat.lt_trans hlt.1 hlt.2
  have hb : ((allIndexPairs n)[k.val]).2 < n := hlt.2
  have hne : (p ⟨((allIndexPairs n)[k.val]).1, ha⟩).1 ≠
      (p ⟨((allIndexPairs n)[k.val]).2, hb⟩).1 := fun h ↦
    hlt.1.ne (congrArg Fin.val (p.injective (Subtype.ext h)))
  mkSegmentOf (p ⟨((allIndexPairs n)[k.val]).1, ha⟩).2
    (p ⟨((allIndexPairs n)[k.val]).2, hb⟩).2 hne

private lemma segFunAllIndexPairs_mem_image {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {n : ℕ} (p : Fin n ≃ ↥P) {a b : Fin n} (hab : a < b) :
    ∃ k : Fin (allIndexPairs n).length,
      segFunAllIndexPairs p k = mkSegmentOf (p a).2 (p b).2
        (fun h ↦ (Fin.lt_def.mp hab).ne (congrArg Fin.val (p.injective (Subtype.ext h)))) := by
  have hmem : (a.val, b.val) ∈ allIndexPairs n :=
    mem_allIndexPairs_iff.mpr ⟨Fin.lt_def.mp hab, b.isLt⟩
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
  have hmk := mem_allIndexPairs_iff.mp (List.getElem_mem hk)
  refine ⟨⟨k, hk⟩, SegmentOf.ext ?_⟩
  dsimp only [segFunAllIndexPairs]
  have h1 : (⟨((allIndexPairs n)[k]).1, Nat.lt_trans hmk.1 hmk.2⟩ : Fin n) = a :=
    Fin.ext (congrArg Prod.fst hget)
  have h2 : (⟨((allIndexPairs n)[k]).2, hmk.2⟩ : Fin n) = b :=
    Fin.ext (congrArg Prod.snd hget)
  rw [mkSegmentOf_val, mkSegmentOf_val, h1, h2]

private lemma segFunAllIndexPairs_bijective {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {n : ℕ} (p : Fin n ≃ ↥P) : Function.Bijective (segFunAllIndexPairs p) := by
  refine ⟨fun k₁ k₂ heq ↦ ?_, fun s ↦ ?_⟩
  · have hm₁ := mem_allIndexPairs_iff.mp (List.getElem_mem k₁.isLt)
    have hm₂ := mem_allIndexPairs_iff.mp (List.getElem_mem k₂.isLt)
    dsimp only [segFunAllIndexPairs] at heq; rw [mkSegmentOf_eq_iff] at heq
    let ia₁ : Fin n := ⟨((allIndexPairs n)[k₁.val]).1, Nat.lt_trans hm₁.1 hm₁.2⟩
    let ib₁ : Fin n := ⟨((allIndexPairs n)[k₁.val]).2, hm₁.2⟩
    let ia₂ : Fin n := ⟨((allIndexPairs n)[k₂.val]).1, Nat.lt_trans hm₂.1 hm₂.2⟩
    let ib₂ : Fin n := ⟨((allIndexPairs n)[k₂.val]).2, hm₂.2⟩
    have ha : (p ia₁).1 ∈ ({(p ia₂).1, (p ib₂).1} : Set (EuclideanSpace ℝ (Fin 2))) :=
      heq ▸ Set.mem_insert (p ia₁).1 {(p ib₁).1}
    have hb : (p ib₁).1 ∈ ({(p ia₂).1, (p ib₂).1} : Set (EuclideanSpace ℝ (Fin 2))) :=
      heq ▸ Set.mem_insert_of_mem (p ia₁).1 (Set.mem_singleton (p ib₁).1)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    have hpair : (allIndexPairs n)[k₁.val] = (allIndexPairs n)[k₂.val] := by
      rcases ha with haa | hab <;> rcases hb with hba | hbb
      · have := congrArg Fin.val (p.injective (Subtype.ext (haa.trans hba.symm)))
        dsimp only [ia₁, ib₁] at this; omega
      · exact Prod.ext (congrArg Fin.val (p.injective (Subtype.ext haa)))
          (congrArg Fin.val (p.injective (Subtype.ext hbb)))
      · have h1 := congrArg Fin.val (p.injective (Subtype.ext hab))
        have h2 := congrArg Fin.val (p.injective (Subtype.ext hba))
        dsimp only [ia₁, ib₁, ia₂, ib₂] at h1 h2; omega
      · have := congrArg Fin.val (p.injective (Subtype.ext (hab.trans hbb.symm)))
        dsimp only [ia₁, ib₁] at this; omega
    exact Fin.ext (((nodup_allIndexPairs n).getElem_inj_iff).mp hpair)
  · rcases s with ⟨_, x, hx, y, hy, hxy, rfl⟩
    let i := p.symm ⟨x, hx⟩; let j := p.symm ⟨y, hy⟩
    have hij : i ≠ j := fun h ↦ hxy (by simpa [i, j] using congrArg (fun u ↦ (p u).1) h)
    rcases lt_or_gt_of_ne hij with hij_lt | hji_lt
    · obtain ⟨k, hk⟩ := segFunAllIndexPairs_mem_image p hij_lt
      exact ⟨k, hk.trans (SegmentOf.ext (by simp [i, j]))⟩
    · obtain ⟨k, hk⟩ := segFunAllIndexPairs_mem_image p hji_lt
      exact ⟨k, hk.trans (SegmentOf.ext (by simp [i, j, segment_symm]))⟩

private noncomputable def segEquivAllIndexPairs {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {n : ℕ} (p : Fin n ≃ ↥P) : Fin (allIndexPairs n).length ≃ SegmentOf P :=
  Equiv.ofBijective (segFunAllIndexPairs p) (segFunAllIndexPairs_bijective p)

private lemma segEquivAllIndexPairs_val {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {n : ℕ} (p : Fin n ≃ ↥P) (k : Fin (allIndexPairs n).length) :
    (segEquivAllIndexPairs p k).1 =
      segment ℝ
        (p ⟨((allIndexPairs n)[k.val]).1, Nat.lt_trans
          (mem_allIndexPairs_iff.mp (List.getElem_mem k.isLt)).1
          (mem_allIndexPairs_iff.mp (List.getElem_mem k.isLt)).2⟩).1
        (p ⟨((allIndexPairs n)[k.val]).2,
          (mem_allIndexPairs_iff.mp (List.getElem_mem k.isLt)).2⟩).1 :=
  congrArg Subtype.val (Equiv.ofBijective_apply (segFunAllIndexPairs p)
    (segFunAllIndexPairs_bijective p) k)

private lemma getElem_lt_of_checkCycleCert {ctx : List (ℕ × ℕ × ℕ × Bool)}
    {es : List (ℕ × ℕ)} {first prev : ℕ} {rest : List ℕ}
    (hprev : prev < es.length) (hc : checkCycleCert ctx es first prev rest = true) :
    ∀ (r : ℕ) (hr : r < (prev :: rest).length), (prev :: rest)[r] < es.length := by
  induction rest generalizing prev with
  | nil =>
    intro r hr
    have hr0 : r = 0 := by simp only [List.length_singleton] at hr; omega
    subst hr0; exact hprev
  | cons cur rest' ih =>
    rw [checkCycleCert_cons] at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    intro r hr
    cases r with
    | zero => exact hprev
    | succ r' => exact ih hc.1.1 hc.2 r' (by simp only [List.length_cons] at hr ⊢; omega)

private lemma adj_succ_of_checkCycleCert {ctx : List (ℕ × ℕ × ℕ × Bool)}
    {es : List (ℕ × ℕ)} {first prev : ℕ} {rest : List ℕ}
    (hc : checkCycleCert ctx es first prev rest = true) :
    ∀ (r : ℕ) (hr : r + 1 < (prev :: rest).length),
      pairDisjointCert ctx
        (es.getD (prev :: rest)[r] (0, 0))
        (es.getD (prev :: rest)[r + 1] (0, 0)) = true := by
  induction rest generalizing prev with
  | nil => intro r hr; simp only [List.length_singleton] at hr; omega
  | cons cur rest' ih =>
    rw [checkCycleCert_cons] at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    intro r hr
    cases r with
    | zero => exact hc.1.2
    | succ r' => exact ih hc.2 r' (by simp only [List.length_cons] at hr ⊢; omega)

private lemma adj_last_of_checkCycleCert {ctx : List (ℕ × ℕ × ℕ × Bool)}
    {es : List (ℕ × ℕ)} {first prev : ℕ} {rest : List ℕ}
    (hc : checkCycleCert ctx es first prev rest = true) :
    pairDisjointCert ctx
      (es.getD ((prev :: rest)[(prev :: rest).length - 1]) (0, 0))
      (es.getD first (0, 0)) = true := by
  induction rest generalizing prev with
  | nil => simpa [checkCycleCert_nil] using hc
  | cons cur rest' ih =>
    rw [checkCycleCert_cons] at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hget : (prev :: cur :: rest')[(prev :: cur :: rest').length - 1] =
        (cur :: rest')[(cur :: rest').length - 1] := by
      simp only [List.length_cons, Nat.add_sub_cancel]; rfl
    rw [hget]; exact ih hc.2

private lemma getD_eq_getElem {α : Type*} (l : List α) (d : α) (i : ℕ) (hi : i < l.length) :
    l.getD i d = l[i] := by simp [List.getD, hi]

private lemma fin_sub_val_eq_one_cases {M : ℕ} (hM : 3 ≤ M) {a b : Fin M}
    (hsub : (a - b).val = 1) :
    b.val + 1 = a.val ∨ (b.val = M - 1 ∧ a.val = 0) := by
  rw [Fin.sub_def] at hsub; dsimp only at hsub
  have ha := a.isLt; have hb := b.isLt
  by_cases hlt : M - b.val + a.val < M
  · rw [Nat.mod_eq_of_lt hlt] at hsub; omega
  · have hge : M ≤ M - b.val + a.val := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at hsub; omega

private lemma plucker_leaf_absurd {n : ℕ} [NeZero n] {sgn : ℝ}
    {p : Fin n → EuclideanSpace ℝ (Fin 2)}
    (h0 : ∀ ⦃i j : Fin n⦄, 0 < i → i < j → 0 < sgn * orientDet (p 0) (p i) (p j))
    {ctx : List (ℕ × ℕ × ℕ × Bool)} (hctx : SignCtxHolds sgn p ctx) {q a b c d : ℕ}
    (heval : evalPlanarSignTree n (allIndexPairs n) ctx (.plucker q a b c d) = true) : False := by
  rw [evalPlanarSignTree_plucker] at heval
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, and_assoc] at heval
  rcases heval with ⟨hqn, hab, hbc, hcd, hdn, _, _, _, _, hmatch⟩
  have han : a < n := by omega
  have hbn : b < n := by omega
  have hcn : c < n := by omega
  cases hs1 : lookupTripleSign ctx q a b <;> rw [hs1] at hmatch; · simp at hmatch
  cases hs2 : lookupTripleSign ctx q c d <;> rw [hs2] at hmatch; · simp at hmatch
  cases hs3 : lookupTripleSign ctx q a c <;> rw [hs3] at hmatch; · simp at hmatch
  cases hs4 : lookupTripleSign ctx q b d <;> rw [hs4] at hmatch; · simp at hmatch
  cases hs5 : lookupTripleSign ctx q a d <;> rw [hs5] at hmatch; · simp at hmatch
  cases hs6 : lookupTripleSign ctx q b c <;> rw [hs6] at hmatch; · simp at hmatch
  rename_i s1 s2 s3 s4 s5 s6; dsimp only at hmatch
  have hp12 := signRealMatch_mul (lookupTripleSign_sound p h0 hctx hqn han hbn hs1)
    (lookupTripleSign_sound p h0 hctx hqn hcn hdn hs2)
  have hp34 := signRealMatch_mul (lookupTripleSign_sound p h0 hctx hqn han hcn hs3)
    (lookupTripleSign_sound p h0 hctx hqn hbn hdn hs4)
  have hp56 := signRealMatch_mul (lookupTripleSign_sound p h0 hctx hqn han hdn hs5)
    (lookupTripleSign_sound p h0 hctx hqn hbn hcn hs6)
  have hpl :
      (sgn * orientDet (p ⟨q, hqn⟩) (p ⟨a, han⟩) (p ⟨b, hbn⟩)) *
          (sgn * orientDet (p ⟨q, hqn⟩) (p ⟨c, hcn⟩) (p ⟨d, hdn⟩)) -
        (sgn * orientDet (p ⟨q, hqn⟩) (p ⟨a, han⟩) (p ⟨c, hcn⟩)) *
          (sgn * orientDet (p ⟨q, hqn⟩) (p ⟨b, hbn⟩) (p ⟨d, hdn⟩)) +
        (sgn * orientDet (p ⟨q, hqn⟩) (p ⟨a, han⟩) (p ⟨d, hdn⟩)) *
          (sgn * orientDet (p ⟨q, hqn⟩) (p ⟨b, hbn⟩) (p ⟨c, hcn⟩)) = 0 := by
    linear_combination (sgn ^ 2) * orientDet_plucker (p ⟨q, hqn⟩) (p ⟨a, han⟩)
      (p ⟨b, hbn⟩) (p ⟨c, hcn⟩) (p ⟨d, hdn⟩)
  cases s1 <;> cases s2 <;> cases s3 <;> cases s4 <;> cases s5 <;> cases s6 <;>
    simp at hmatch hp12 hp34 hp56 <;> linarith

private lemma cycle_leaf_sound {P : Finset (EuclideanSpace ℝ (Fin 2))} {n : ℕ} [NeZero n]
    (hP : IsInGeneralPosition P) (p : Fin n ≃ ↥P) {sgn : ℝ} (hsgn : sgn ≠ 0)
    (h0 : ∀ ⦃i j : Fin n⦄, 0 < i → i < j → 0 < sgn * orientDet (p 0) (p i) (p j))
    {ctx : List (ℕ × ℕ × ℕ × Bool)}
    (hctx : SignCtxHolds sgn (fun i ↦ (p i : EuclideanSpace ℝ (Fin 2))) ctx) {verts : List ℕ}
    (heval : evalPlanarSignTree n (allIndexPairs n) ctx (.cycle verts) = true) :
    HasSpanningCycle (segmentDisjointnessGraph P) := by
  classical
  rw [evalPlanarSignTree_cycle] at heval
  cases verts with
  | nil => simp at heval
  | cons fst rest =>
    dsimp only at heval
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, nodupNat_eq_true_iff,
      and_assoc] at heval
    rcases heval with ⟨hlen, hM3, hnodup, hfst_lt, hcheck⟩
    let M := (allIndexPairs n).length
    let segEquiv : Fin M ≃ SegmentOf P := segEquivAllIndexPairs p
    have hcard_seg : Fintype.card (SegmentOf P) = M := by
      rw [Fintype.card_congr segEquiv.symm, Fintype.card_fin]
    have hidx_lt : ∀ r : Fin M, (fst :: rest)[r.val]'(by omega) < M := fun r ↦
      getElem_lt_of_checkCycleCert hfst_lt hcheck r.val (by omega)
    let idxFin : Fin M → Fin M := fun r ↦ ⟨(fst :: rest)[r.val]'(by omega), hidx_lt r⟩
    have hidx_inj : Function.Injective idxFin := fun r₁ r₂ heq ↦
      Fin.ext ((hnodup.getElem_inj_iff).mp (congrArg Fin.val heq))
    have hadj_step : ∀ a b : Fin M, (a - b).val = 1 →
        (segmentDisjointnessGraph P).Adj (segEquiv (idxFin b)) (segEquiv (idxFin a)) := by
      intro a b hsub
      have hcert_ba : pairDisjointCert ctx ((allIndexPairs n).getD (idxFin b).val (0, 0))
          ((allIndexPairs n).getD (idxFin a).val (0, 0)) = true := by
        rcases fin_sub_val_eq_one_cases hM3 hsub with hsucc | ⟨_, ha0⟩
        · have h := adj_succ_of_checkCycleCert hcheck b.val (by omega)
          have ha_eq : (idxFin a).val = (fst :: rest)[b.val + 1]'(by omega) := by
            dsimp only [idxFin]; congr 1; exact hsucc.symm
          rwa [ha_eq]
        · have h := adj_last_of_checkCycleCert hcheck
          have hb_eq : (idxFin b).val = (fst :: rest)[(fst :: rest).length - 1] := by
            dsimp only [idxFin]; congr 1; omega
          have ha_eq : (idxFin a).val = fst := by dsimp only [idxFin]; simp [ha0]
          rwa [hb_eq, ha_eq]
      rw [getD_eq_getElem (allIndexPairs n) (0, 0) (idxFin b).val (idxFin b).isLt,
        getD_eq_getElem (allIndexPairs n) (0, 0) (idxFin a).val (idxFin a).isLt] at hcert_ba
      have hmb := mem_allIndexPairs_iff.mp (List.getElem_mem (idxFin b).isLt)
      have hma := mem_allIndexPairs_iff.mp (List.getElem_mem (idxFin a).isLt)
      rw [segmentDisjointnessGraph_adj, segEquivAllIndexPairs_val p (idxFin b),
        segEquivAllIndexPairs_val p (idxFin a)]
      exact pairDisjointCert_sound hP p hsgn h0 hctx
        (Nat.lt_trans hmb.1 hmb.2) hmb.2 (Nat.lt_trans hma.1 hma.2) hma.2 hcert_ba
    let hom : SimpleGraph.cycleGraph M →g segmentDisjointnessGraph P :=
      { toFun := fun r ↦ segEquiv (idxFin r)
        map_rel' := fun {r₁ r₂} hadj ↦ by
          rcases SimpleGraph.cycleGraph_adj'.mp hadj with h1 | h2
          · exact (hadj_step r₁ r₂ h1).symm
          · exact hadj_step r₂ r₁ h2 }
    have hcopy : SimpleGraph.IsContained
        (SimpleGraph.cycleGraph (Fintype.card (SegmentOf P))) (segmentDisjointnessGraph P) := by
      rw [hcard_seg]; exact ⟨⟨hom, segEquiv.injective.comp hidx_inj⟩⟩
    exact (hasSpanningCycle_iff_isHamiltonian_of_two_le_card (by omega)).mpr
      ((SimpleGraph.isHamiltonian_iff_cycleGraph_isContained (by omega)).mpr hcopy)

private lemma branch_sign_ctx {P : Finset (EuclideanSpace ℝ (Fin 2))} {n : ℕ}
    (hP : IsInGeneralPosition P) (p : Fin n ≃ ↥P) {sgn : ℝ} (hsgn : sgn ≠ 0)
    {a b c : ℕ} (hab : a < b) (hbc : b < c) (hcn : c < n) :
    sgn * orientDet (p ⟨a, Nat.lt_trans hab (Nat.lt_trans hbc hcn)⟩).1
      (p ⟨b, Nat.lt_trans hbc hcn⟩).1 (p ⟨c, hcn⟩).1 < 0 ∨
    0 < sgn * orientDet (p ⟨a, Nat.lt_trans hab (Nat.lt_trans hbc hcn)⟩).1
      (p ⟨b, Nat.lt_trans hbc hcn⟩).1 (p ⟨c, hcn⟩).1 := by
  have ha : a < n := Nat.lt_trans hab (Nat.lt_trans hbc hcn)
  have hb : b < n := Nat.lt_trans hbc hcn
  have hne : ∀ {u v : ℕ} (hu : u < n) (hv : v < n), u < v → (p ⟨u, hu⟩).1 ≠ (p ⟨v, hv⟩).1 :=
    fun hu hv huv h ↦ huv.ne (congrArg Fin.val (p.injective (Subtype.ext h)))
  exact lt_or_gt_of_ne (mul_ne_zero hsgn (isInGeneralPosition_iff_orientDet_ne_zero.mp hP
    (p ⟨a, ha⟩).2 (p ⟨b, hb⟩).2 (p ⟨c, hcn⟩).2
    (hne ha hb hab) (hne hb hcn hbc) (hne ha hcn (Nat.lt_trans hab hbc))))

private lemma signCtxHolds_cons_of {n : ℕ} {sgn : ℝ}
    {p : Fin n → EuclideanSpace ℝ (Fin 2)} {a b c : ℕ} {val : Bool}
    {ctx : List (ℕ × ℕ × ℕ × Bool)}
    (hhead : ∀ (ha : a < b) (hb : b < c) (hc : c < n),
      if val then 0 < sgn * orientDet (p ⟨a, Nat.lt_trans ha (Nat.lt_trans hb hc)⟩)
        (p ⟨b, Nat.lt_trans hb hc⟩) (p ⟨c, hc⟩)
      else sgn * orientDet (p ⟨a, Nat.lt_trans ha (Nat.lt_trans hb hc)⟩)
        (p ⟨b, Nat.lt_trans hb hc⟩) (p ⟨c, hc⟩) < 0)
    (htail : SignCtxHolds sgn p ctx) : SignCtxHolds sgn p ((a, b, c, val) :: ctx) := by
  intro a' b' c' val' hm ha hb hc
  rcases List.mem_cons.mp hm with heq | hmem
  · cases heq; exact hhead ha hb hc
  · exact htail hmem ha hb hc

private lemma evalPlanarSignTree_sound_aux
    {P : Finset (EuclideanSpace ℝ (Fin 2))} {n : ℕ} [NeZero n]
    (hP : IsInGeneralPosition P) (p : Fin n ≃ ↥P) {sgn : ℝ} (hsgn : sgn ≠ 0)
    (h0 : ∀ ⦃i j : Fin n⦄, 0 < i → i < j → 0 < sgn * orientDet (p 0) (p i) (p j))
    {ctx : List (ℕ × ℕ × ℕ × Bool)} {t : PlanarSignTree}
    (hctx : SignCtxHolds sgn (fun i ↦ (p i : EuclideanSpace ℝ (Fin 2))) ctx)
    (heval : evalPlanarSignTree n (allIndexPairs n) ctx t = true) :
    HasSpanningCycle (segmentDisjointnessGraph P) := by
  induction t generalizing ctx with
  | branch a b c pos neg ih_pos ih_neg =>
    rw [evalPlanarSignTree_branch] at heval
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at heval
    rcases heval with ⟨hab, hbc, hcn, hpos_eval, hneg_eval⟩
    rcases branch_sign_ctx hP p hsgn hab hbc hcn with hneg_det | hpos_det
    · exact ih_neg (signCtxHolds_cons_of (val := false) (fun _ _ _ ↦ hneg_det) hctx) hneg_eval
    · exact ih_pos (signCtxHolds_cons_of (val := true) (fun _ _ _ ↦ hpos_det) hctx) hpos_eval
  | plucker q a b c d =>
    exact False.elim
      (plucker_leaf_absurd (p := fun i ↦ (p i : EuclideanSpace ℝ (Fin 2))) h0 hctx heval)
  | cycle verts => exact cycle_leaf_sound hP p hsgn h0 hctx heval

/-- Universal soundness of `PlanarSignTree` evaluation: for any general-position planar point set
`P` and radial enumeration `p : Fin n ≃ ↥P` in either positive (`sgn = 1`) or reflected negative
(`sgn = -1`) radial orientation around `p 0`, if `SignCtxHolds` holds on `ctx` and
`evalPlanarSignTree n (allIndexPairs n) ctx t = true`, then `segmentDisjointnessGraph P` admits a
spanning cycle. -/
theorem hasSpanningCycle_of_evalPlanarSignTree
    {P : Finset (EuclideanSpace ℝ (Fin 2))} {n : ℕ} [NeZero n]
    (hP : IsInGeneralPosition P) (p : Fin n ≃ ↥P) {sgn : ℝ}
    (hsgn :
      (sgn = 1 ∧ ∀ ⦃i j : Fin n⦄, 0 < i → i < j → 0 < orientDet (p 0) (p i) (p j)) ∨
      (sgn = -1 ∧ ∀ ⦃i j : Fin n⦄, 0 < i → i < j → orientDet (p 0) (p i) (p j) < 0))
    {ctx : List (ℕ × ℕ × ℕ × Bool)} {t : PlanarSignTree}
    (hctx : SignCtxHolds sgn (fun i ↦ (p i : EuclideanSpace ℝ (Fin 2))) ctx)
    (heval : evalPlanarSignTree n (allIndexPairs n) ctx t = true) :
    HasSpanningCycle (segmentDisjointnessGraph P) := by
  rcases hsgn with ⟨rfl, hpos⟩ | ⟨rfl, hneg⟩
  · exact evalPlanarSignTree_sound_aux hP p one_ne_zero
      (fun i j hi hij ↦ by rw [one_mul]; exact hpos hi hij) hctx heval
  · exact evalPlanarSignTree_sound_aux hP p (by norm_num)
      (fun i j hi hij ↦ by have := hneg hi hij; linarith) hctx heval

/-- Positive-orientation specialization of `hasSpanningCycle_of_evalPlanarSignTree` (`sgn = 1`). -/
theorem hasSpanningCycle_of_evalPlanarSignTree_pos
    {P : Finset (EuclideanSpace ℝ (Fin 2))} {n : ℕ} [NeZero n]
    (hP : IsInGeneralPosition P) (p : Fin n ≃ ↥P)
    (h0 : ∀ ⦃i j : Fin n⦄, 0 < i → i < j → 0 < orientDet (p 0) (p i) (p j))
    {ctx : List (ℕ × ℕ × ℕ × Bool)} {t : PlanarSignTree}
    (hctx : SignCtxHolds 1 (fun i ↦ (p i : EuclideanSpace ℝ (Fin 2))) ctx)
    (heval : evalPlanarSignTree n (allIndexPairs n) ctx t = true) :
    HasSpanningCycle (segmentDisjointnessGraph P) :=
  hasSpanningCycle_of_evalPlanarSignTree hP p (Or.inl ⟨rfl, h0⟩) hctx heval

/-- Reflected negative-orientation specialization of `hasSpanningCycle_of_evalPlanarSignTree`
(`sgn = -1`). -/
theorem hasSpanningCycle_of_evalPlanarSignTree_neg
    {P : Finset (EuclideanSpace ℝ (Fin 2))} {n : ℕ} [NeZero n]
    (hP : IsInGeneralPosition P) (p : Fin n ≃ ↥P)
    (h0 : ∀ ⦃i j : Fin n⦄, 0 < i → i < j → orientDet (p 0) (p i) (p j) < 0)
    {ctx : List (ℕ × ℕ × ℕ × Bool)} {t : PlanarSignTree}
    (hctx : SignCtxHolds (-1) (fun i ↦ (p i : EuclideanSpace ℝ (Fin 2))) ctx)
    (heval : evalPlanarSignTree n (allIndexPairs n) ctx t = true) :
    HasSpanningCycle (segmentDisjointnessGraph P) :=
  hasSpanningCycle_of_evalPlanarSignTree hP p (Or.inr ⟨rfl, h0⟩) hctx heval

/-- Direct soundness of `evalPlanarSignTree` on `radialOrderEquiv hP hn hn3` (`sgn = 1`). -/
theorem hasSpanningCycle_of_evalPlanarSignTree_radial
    {P : Finset (EuclideanSpace ℝ (Fin 2))} {n : ℕ}
    (hP : IsInGeneralPosition P) (hn : P.card = n) (hn3 : 3 ≤ n)
    {ctx : List (ℕ × ℕ × ℕ × Bool)} {t : PlanarSignTree}
    (hctx : SignCtxHolds 1 (fun i ↦ (radialOrderEquiv hP hn hn3 i : EuclideanSpace ℝ (Fin 2))) ctx)
    (heval : evalPlanarSignTree n (allIndexPairs n) ctx t = true) :
    HasSpanningCycle (segmentDisjointnessGraph P) := by
  have : NeZero n := ⟨by omega⟩
  exact hasSpanningCycle_of_evalPlanarSignTree_pos hP (radialOrderEquiv hP hn hn3)
    (orientDet_radialOrderEquiv_zero_pos hP hn hn3) hctx heval

/-- Direct soundness of `evalPlanarSignTree` on the radially reflected enumeration
`radialReflect (radialOrderEquiv hP hn hn3)` (`sgn = -1`). -/
theorem hasSpanningCycle_of_evalPlanarSignTree_radialReflect
    {P : Finset (EuclideanSpace ℝ (Fin 2))} {n : ℕ}
    (hP : IsInGeneralPosition P) (hn : P.card = n) (hn3 : 3 ≤ n)
    {ctx : List (ℕ × ℕ × ℕ × Bool)} {t : PlanarSignTree}
    (hctx : SignCtxHolds (-1)
      (fun i ↦ (radialReflect (radialOrderEquiv hP hn hn3) i : EuclideanSpace ℝ (Fin 2))) ctx)
    (heval : evalPlanarSignTree n (allIndexPairs n) ctx t = true) :
    HasSpanningCycle (segmentDisjointnessGraph P) := by
  have : NeZero n := ⟨by omega⟩
  exact hasSpanningCycle_of_evalPlanarSignTree_neg hP
    (radialReflect (radialOrderEquiv hP hn hn3))
    (orientDet_radialReflect_zero_neg (orientDet_radialOrderEquiv_zero_pos hP hn hn3))
    hctx heval

end SignTreeSoundness

end Papers.arxiv_2303_16700
