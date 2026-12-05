module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Haak, "The free Eggert-operad and an
   operadic description of groups", arXiv:2305.01854 (v1), https://arxiv.org/abs/2305.01854v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_01854/README.md.
-/

public import Papers.arxiv_2305_01854.GroupOperadProps

/-!
# Three-Axiom Left Presentation of `\mathrm{GROUP}_0^{\mathrm{fp}}`

This module defines the three-element left-axiom subset `Z_{\mathrm{G}} \subseteq Y_{\mathrm{G}}`
(associativity, left unit, and left inverse), proves that the generated multiplicative congruences
agree (`(\equiv_{Z_{\mathrm{G}}}) = (\equiv_{Y_{\mathrm{G}}})`), and deduces the presentation
equality `\mathrm{GROUP}_0^{\mathrm{fp}} = \mathrm{op}\langle X_{\mathrm{G}} \mid Z_{\mathrm{G}}
\rangle` under standard Lean axioms, following Subsection 4.2 (Definition 4.11, Lemma 4.12, and
Proposition 4.13) of Roman Haak, *"The free Eggert-operad and an operadic description of groups"*
(`arXiv:2305.01854v1`).

## Main declarations

- `Papers.arxiv_2305_01854.groupLeftRelSet`: the three-element relation subset `Z_{\mathrm{G}}`.
- `Papers.arxiv_2305_01854.groupLeftRelSet_subset_groupRelSet`,
  `Papers.arxiv_2305_01854.finite_groupLeftRelSet`: inclusion `Z_{\mathrm{G}} \subseteq
  Y_{\mathrm{G}}` and finiteness of `Z_{\mathrm{G}}`.
- `Papers.arxiv_2305_01854.equivGenSet_groupLeftRelSet_eq_groupRelSet`: equality of generated
  multiplicative congruences `(\equiv_{Z_{\mathrm{G}}}) = (\equiv_{Y_{\mathrm{G}}})`.
- `Papers.arxiv_2305_01854.presentedOperad_groupRelSet_eq_groupLeftRelSet`,
  `Papers.arxiv_2305_01854.groupFpOperad_eq_presentedOperad_groupLeftRelSet`: literal equality
  `\mathrm{GROUP}_0^{\mathrm{fp}} = \mathrm{op}\langle X_{\mathrm{G}} \mid Z_{\mathrm{G}}
  \rangle`.

## Source correspondence

- Subsection 4.2, Definition 4.11 (`main.tex` lines 2393–2401): `groupLeftRelSet`,
  `groupLeftRelSet_subset_groupRelSet`, `finite_groupLeftRelSet`.
- Subsection 4.2, Lemma 4.12:
  `equivGenSet_groupLeftRelSet_eq_groupRelSet`.
- Subsection 4.2, Proposition 4.13:
  `presentedOperad_groupRelSet_eq_groupLeftRelSet`,
  `groupFpOperad_eq_presentedOperad_groupLeftRelSet`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_01854

/-! ### Three-axiom left presentation `Z_{\mathrm{G}}` of `\mathrm{GROUP}_0^{\mathrm{fp}}` -/

/-- Three-element left-axiom subset
`Z_{\mathrm{G}} := \{y_{\mathrm{G}}^1, y_{\mathrm{G}}^2, y_{\mathrm{G}}^4\} \subseteq
Y_{\mathrm{G}}` consisting solely of associativity, left-unit, and left-inverse relations. -/
def groupLeftRelSet : Set (freeOperad groupGenSet).preoperad.toBiindexedSet.btimesSq.Carrier :=
  {groupRelPair1, groupRelPair2, groupRelPair4}
theorem groupLeftRelSet_def :
    groupLeftRelSet = {groupRelPair1, groupRelPair2, groupRelPair4} := rfl

/-- Inclusion `Z_{\mathrm{G}} \subseteq Y_{\mathrm{G}}`. -/
theorem groupLeftRelSet_subset_groupRelSet : groupLeftRelSet ⊆ groupRelSet := by
  intro p hp; rcases hp with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))

/-- Finiteness of `Z_{\mathrm{G}}`. -/
theorem finite_groupLeftRelSet : Set.Finite groupLeftRelSet :=
  ((Set.finite_singleton _).insert _).insert _

private lemma groupLeftQuot_rel1 :
    let P := (presentedOperad groupGenSet groupLeftRelSet).preoperad
    let q := presentedOperadQuotHom groupGenSet groupLeftRelSet
    P.comp (P.boxtimes (q.map freeGroupMul) (P.id 1)) (q.map freeGroupMul) =
      P.comp (P.boxtimes (P.id 1) (q.map freeGroupMul)) (q.map freeGroupMul) := by
  have h : (presentedOperadQuotHom groupGenSet groupLeftRelSet).map groupRel1Lhs =
      (presentedOperadQuotHom groupGenSet groupLeftRelSet).map groupRel1Rhs :=
    factorOperadByHom_sound_of_mem (Or.inl rfl)
  simpa only [groupRel1Lhs_def, groupRel1Rhs_def, EggertOperadHom.map_comp,
    EggertOperadHom.map_boxtimes, EggertOperadHom.map_id] using h

private lemma groupLeftQuot_rel2 :
    let P := (presentedOperad groupGenSet groupLeftRelSet).preoperad
    let q := presentedOperadQuotHom groupGenSet groupLeftRelSet
    P.comp (P.boxtimes (q.map freeGroupUnit) (P.id 1)) (q.map freeGroupMul) = P.id 1 := by
  have h : (presentedOperadQuotHom groupGenSet groupLeftRelSet).map groupRel2Lhs =
      (presentedOperadQuotHom groupGenSet groupLeftRelSet).map groupRel2Rhs :=
    factorOperadByHom_sound_of_mem (Or.inr (Or.inl rfl))
  simpa only [groupRel2Lhs_def, groupRel2Rhs_def, EggertOperadHom.map_comp,
    EggertOperadHom.map_boxtimes, EggertOperadHom.map_id] using h

private lemma groupLeftQuot_rel4 :
    let P := (presentedOperad groupGenSet groupLeftRelSet).preoperad
    let q := presentedOperadQuotHom groupGenSet groupLeftRelSet
    P.comp (P.comp (q.map freeFTwoOp) (P.boxtimes (q.map freeGroupInv) (P.id 1)))
      (q.map freeGroupMul) =
      P.comp (q.map freeFZeroOp) (q.map freeGroupUnit) := by
  have h : (presentedOperadQuotHom groupGenSet groupLeftRelSet).map groupRel4Lhs =
      (presentedOperadQuotHom groupGenSet groupLeftRelSet).map groupRel4Rhs :=
    factorOperadByHom_sound_of_mem (Or.inr (Or.inr rfl))
  simpa only [groupRel4Lhs_def, groupRel4Rhs_def, EggertOperadHom.map_comp,
    EggertOperadHom.map_boxtimes, EggertOperadHom.map_id] using h

private lemma groupRelPair5_mem_equivGenSet_groupLeftRelSet :
    groupRelPair5 ∈ equivGenSet (freeOperad groupGenSet).preoperad groupLeftRelSet := by
  let Q := presentedOperad groupGenSet groupLeftRelSet
  let q := presentedOperadQuotHom groupGenSet groupLeftRelSet
  rw [groupRelPair5_def, ← factorOperadByHom_map_eq_iff (freeOperad groupGenSet) groupLeftRelSet]
  let P := Q.preoperad
  let id1 := P.id 1
  let μ := q.map freeGroupMul
  let η := q.map freeGroupUnit
  let ω := q.map freeGroupInv
  let f2 := q.map freeFTwoOp
  let f0 := q.map freeFZeroOp
  let mulL : P.Hom 3 2 := P.boxtimes μ id1
  let mulR : P.Hom 3 2 := P.boxtimes id1 μ
  let assocL : P.Hom 3 1 := P.comp mulL μ
  let assocR : P.Hom 3 1 := P.comp mulR μ
  have rel1_raw : P.comp (P.boxtimes μ id1) μ = P.comp (P.boxtimes id1 μ) μ := groupLeftQuot_rel1
  have rel1 : assocL = assocR := rel1_raw
  have rel2 : P.comp (P.boxtimes η id1) μ = id1 := groupLeftQuot_rel2
  have rel4 : P.comp (P.comp f2 (P.boxtimes ω id1)) μ = P.comp f0 η := groupLeftQuot_rel4
  have hf2_four : P.comp f2 (P.boxtimes f2 f2) =
      P.comp (P.comp f2 (P.boxtimes f2 id1)) (P.boxtimes (P.boxtimes id1 f2) id1) := by
    simpa only [EggertOperadHom.map_comp, EggertOperadHom.map_boxtimes, EggertOperadHom.map_id]
      using congrArg q.map freeGroup_fTwo_four
  have hf2_f0_l : P.comp f2 (P.boxtimes f0 id1) = id1 := by
    simpa only [EggertOperadHom.map_comp, EggertOperadHom.map_boxtimes, EggertOperadHom.map_id]
      using congrArg q.map freeGroup_fTwo_fZero_left
  have hf2_f0_r : P.comp f2 (P.boxtimes id1 f0) = id1 := by
    simpa only [EggertOperadHom.map_comp, EggertOperadHom.map_boxtimes, EggertOperadHom.map_id]
      using congrArg q.map freeGroup_fTwo_fZero_right
  have hf2_inv : P.comp f2 (P.boxtimes ω ω) = P.comp ω f2 := by
    simpa only [EggertOperadHom.map_comp, EggertOperadHom.map_boxtimes] using
      congrArg q.map freeGroup_fTwo_inv_boxtimes_inv
  have hinv_f0 : P.comp ω f0 = f0 := by
    simpa only [EggertOperadHom.map_comp] using congrArg q.map freeGroup_inv_comp_fZero
  let v := P.comp ω ω
  let r := P.comp f2 (P.boxtimes id1 ω)
  let mid : P.Hom 4 4 := P.boxtimes (P.boxtimes v ω) (P.boxtimes id1 ω)
  simp only [groupRel5Lhs_def, groupRel5Rhs_def, EggertOperadHom.map_comp,
    EggertOperadHom.map_boxtimes, EggertOperadHom.map_id]
  change P.comp r μ = P.comp f0 η
  have hvω : P.comp (P.comp f2 (P.boxtimes v ω)) μ = P.comp f0 η :=
    preoperad_fTwo_inv_sq_boxtimes_inv rel4 hf2_inv hinv_f0
  have hstep1 : P.comp r μ = P.comp (P.comp f2 (P.boxtimes (P.comp f0 η) r)) assocL := by
    have h1 : P.boxtimes id1 ω = P.comp (P.boxtimes η (P.boxtimes id1 ω)) mulL := by
      have ha : P.boxtimes (P.boxtimes η id1) ω = P.boxtimes η (P.boxtimes id1 ω) :=
        P.boxtimes_assoc_eq η id1 ω
      calc P.boxtimes id1 ω
        _ = P.boxtimes (P.comp (P.boxtimes η id1) μ) (P.comp ω id1) := by rw [rel2, P.comp_id]
        _ = P.comp (P.boxtimes (P.boxtimes η id1) ω) mulL :=
              (P.boxtimes_comp (P.boxtimes η id1) μ ω id1).symm
        _ = P.comp (P.boxtimes η (P.boxtimes id1 ω)) mulL := by rw [ha]
    have h2 : P.comp (P.boxtimes f0 f2) (P.boxtimes η (P.boxtimes id1 ω)) =
        P.boxtimes (P.comp f0 η) r := P.boxtimes_comp f0 η f2 (P.boxtimes id1 ω)
    have hf0f2 : P.comp (P.boxtimes f0 id1) f2 = P.boxtimes f0 f2 :=
      preoperad_comp_fZero_boxtimes f0 f2
    have hpull : P.comp (P.boxtimes f0 id1) (P.comp r μ) =
        P.comp (P.boxtimes f0 f2 : P.Hom 2 2) (P.comp (P.boxtimes id1 ω : P.Hom 2 2) μ) := by
      dsimp [r]
      rw [← P.comp_assoc (P.boxtimes f0 id1) (P.comp f2 (P.boxtimes id1 ω)) μ,
        ← P.comp_assoc (P.boxtimes f0 id1) f2 (P.boxtimes id1 ω), hf0f2,
        P.comp_assoc (P.boxtimes f0 f2 : P.Hom 2 2)]
    calc
      P.comp r μ = P.comp (P.comp f2 (P.boxtimes f0 id1)) (P.comp r μ) := by
            rw [hf2_f0_l, P.id_comp]
      _ = P.comp f2
            (P.comp (P.boxtimes f0 f2 : P.Hom 2 2) (P.comp (P.boxtimes id1 ω : P.Hom 2 2) μ)) := by
            rw [P.comp_assoc f2, hpull]
      _ = P.comp (P.comp f2 (P.boxtimes (P.comp f0 η) r)) assocL := by
            dsimp [assocL]
            rw [h1, P.comp_assoc (P.boxtimes η (P.boxtimes id1 ω)),
              ← P.comp_assoc (P.boxtimes f0 f2), h2]; simp only [P.comp_assoc]
  have hstep2 : P.boxtimes (P.comp (P.comp f2 (P.boxtimes v ω)) μ) r =
      P.comp (P.comp (P.boxtimes f2 f2) mid) (P.boxtimes μ (P.id 2)) := by
    dsimp [r, mid]
    calc P.boxtimes (P.comp (P.comp f2 (P.boxtimes v ω)) μ) (P.comp f2 (P.boxtimes id1 ω))
      _ = P.boxtimes (P.comp (P.comp f2 (P.boxtimes v ω)) μ)
            (P.comp (P.comp f2 (P.boxtimes id1 ω)) (P.id 2)) := by rw [P.comp_id]
      _ = P.comp (P.comp (P.boxtimes f2 f2) (P.boxtimes (P.boxtimes v ω) (P.boxtimes id1 ω)))
            (P.boxtimes μ (P.id 2)) := by rw [← P.boxtimes_comp, ← P.boxtimes_comp]
  have hstep3 : P.comp (P.boxtimes μ (P.id 2)) assocL =
      P.comp (P.boxtimes (P.boxtimes id1 μ) id1) assocL := by
    have hid2 : P.boxtimes μ (P.id 2) = P.boxtimes (P.boxtimes μ id1) id1 := by
      rw [← P.id_boxtimes_id 1 1, P.boxtimes_assoc_eq μ id1 id1]
    have hsplit : P.boxtimes (P.comp (P.boxtimes id1 μ) μ) id1 =
        P.comp (P.boxtimes (P.boxtimes id1 μ) id1) mulL := by
      calc P.boxtimes (P.comp (P.boxtimes id1 μ) μ) id1
        _ = P.boxtimes (P.comp (P.boxtimes id1 μ) μ) (P.comp id1 id1) := by rw [P.id_comp]
        _ = P.comp (P.boxtimes (P.boxtimes id1 μ) id1) mulL :=
              (P.boxtimes_comp (P.boxtimes id1 μ) μ id1 id1).symm
    calc P.comp (P.boxtimes μ (P.id 2)) assocL
      _ = P.comp (P.comp (P.boxtimes (P.boxtimes μ id1) id1) (P.boxtimes μ id1)) μ := by
            dsimp [assocL, mulL]; rw [hid2, ← P.comp_assoc]
      _ = P.comp (P.boxtimes (P.comp (P.boxtimes μ id1) μ) id1) μ := by
            rw [P.boxtimes_comp, P.id_comp]
      _ = P.comp (P.boxtimes (P.comp (P.boxtimes id1 μ) μ) id1) μ := by rw [rel1_raw]
      _ = P.comp (P.boxtimes (P.boxtimes id1 μ) id1) assocL := by
            rw [hsplit, P.comp_assoc]
  have hstep4 : P.comp (P.boxtimes (P.boxtimes id1 f2) id1)
      (P.comp mid (P.boxtimes (P.boxtimes id1 μ) id1)) =
      P.boxtimes (P.boxtimes v (P.comp (P.comp f2 (P.boxtimes ω id1)) μ)) ω := by
    have hassoc : mid = P.boxtimes (P.boxtimes v (P.boxtimes ω id1)) ω := by
      dsimp [mid]
      calc P.boxtimes (P.boxtimes v ω) (P.boxtimes id1 ω)
        _ = P.boxtimes v (P.boxtimes ω (P.boxtimes id1 ω)) :=
              P.boxtimes_assoc_eq v ω (P.boxtimes id1 ω)
        _ = P.boxtimes v (P.boxtimes (P.boxtimes ω id1) ω) :=
              congrArg (P.boxtimes v) (P.boxtimes_assoc_eq ω id1 ω).symm
        _ = P.boxtimes (P.boxtimes v (P.boxtimes ω id1)) ω :=
              (P.boxtimes_assoc_eq v (P.boxtimes ω id1) ω).symm
    rw [hassoc, ← P.comp_assoc, P.boxtimes_comp, P.id_comp, P.boxtimes_comp, P.comp_id,
      P.boxtimes_comp, P.id_comp, P.boxtimes_comp, P.comp_id]
  have hstep5 : P.comp (P.boxtimes f2 id1)
      (P.comp (P.boxtimes (P.boxtimes v (P.comp f0 η)) ω) mulR) = P.boxtimes v ω := by
    have hsplit : P.boxtimes (P.boxtimes v (P.comp f0 η)) ω =
        P.comp (P.boxtimes (P.boxtimes v f0) ω) (P.boxtimes id1 (P.boxtimes η id1)) := by
      rw [P.boxtimes_assoc_eq v (P.comp f0 η) ω]
      have hw1 : P.boxtimes (P.comp f0 η) ω = P.comp (P.boxtimes f0 ω) (P.boxtimes η id1) := by
        calc P.boxtimes (P.comp f0 η) ω
          _ = P.boxtimes (P.comp f0 η) (P.comp ω id1) := by rw [P.comp_id]
          _ = P.comp (P.boxtimes f0 ω) (P.boxtimes η id1) := (P.boxtimes_comp f0 η ω id1).symm
      have hw2 : P.boxtimes v (P.comp (P.boxtimes f0 ω) (P.boxtimes η id1)) =
          P.comp (P.boxtimes v (P.boxtimes f0 ω)) (P.boxtimes id1 (P.boxtimes η id1)) := by
        calc P.boxtimes v (P.comp (P.boxtimes f0 ω) (P.boxtimes η id1))
          _ = P.boxtimes (P.comp v id1) (P.comp (P.boxtimes f0 ω) (P.boxtimes η id1)) := by
                rw [P.comp_id]
          _ = P.comp (P.boxtimes v (P.boxtimes f0 ω)) (P.boxtimes id1 (P.boxtimes η id1)) :=
                (P.boxtimes_comp v id1 _ _).symm
      rw [hw1, hw2]
      exact congrArg (fun t ↦ P.comp t (P.boxtimes id1 (P.boxtimes η id1)))
        (P.boxtimes_assoc_eq v f0 ω).symm
    have hmu : P.comp (P.boxtimes id1 (P.boxtimes η id1)) mulR = P.id 2 := by
      dsimp [mulR]; rw [P.boxtimes_comp, P.id_comp, rel2, P.id_boxtimes_id]
    have hvf0 : P.comp f2 (P.boxtimes v f0) = v := by
      rw [← preoperad_id_boxtimes_comp_eq v f0, ← P.comp_assoc, hf2_f0_r, P.id_comp]
    rw [hsplit, P.comp_assoc (P.boxtimes (P.boxtimes v f0) ω), hmu, P.comp_id,
      P.boxtimes_comp, P.id_comp, hvf0]
  calc
    P.comp r μ = P.comp (P.comp f2 (P.boxtimes (P.comp f0 η) r)) assocL := hstep1
    _ = P.comp (P.comp f2 (P.boxtimes (P.comp (P.comp f2 (P.boxtimes v ω)) μ) r)) assocL := by
          rw [hvω]
    _ = P.comp f2 (P.comp (P.boxtimes f2 f2)
          (P.comp mid (P.comp (P.boxtimes μ (P.id 2)) assocL))) := by
          rw [hstep2]; simp only [P.comp_assoc]
    _ = P.comp f2 (P.comp (P.boxtimes f2 id1)
          (P.comp (P.comp (P.boxtimes (P.boxtimes id1 f2) id1)
            (P.comp mid (P.boxtimes (P.boxtimes id1 μ) id1))) assocL)) := by
          have hf4 : P.comp f2 (P.comp (P.boxtimes f2 f2)
              (P.comp mid (P.comp (P.boxtimes μ (P.id 2)) assocL))) =
              P.comp (P.comp f2 (P.boxtimes f2 f2))
                (P.comp mid (P.comp (P.boxtimes μ (P.id 2)) assocL)) :=
            (P.comp_assoc f2 _ _).symm
          rw [hf4, hf2_four, hstep3]; simp only [P.comp_assoc]
    _ = P.comp f2 (P.comp (P.boxtimes f2 id1)
          (P.comp (P.boxtimes (P.boxtimes v (P.comp f0 η)) ω) assocR)) := by
          rw [hstep4, rel4, rel1]
    _ = P.comp (P.comp f2 (P.boxtimes v ω)) μ := by
          dsimp [assocR]
          rw [← P.comp_assoc (P.boxtimes (P.boxtimes v (P.comp f0 η)) ω),
            ← P.comp_assoc (P.boxtimes f2 id1), hstep5, ← P.comp_assoc]
    _ = P.comp f0 η := hvω

private lemma groupRelPair3_mem_equivGenSet_groupLeftRelSet :
    groupRelPair3 ∈ equivGenSet (freeOperad groupGenSet).preoperad groupLeftRelSet := by
  let Q := presentedOperad groupGenSet groupLeftRelSet
  let q := presentedOperadQuotHom groupGenSet groupLeftRelSet
  rw [groupRelPair3_def, ← factorOperadByHom_map_eq_iff (freeOperad groupGenSet) groupLeftRelSet]
  let P := Q.preoperad
  let id1 := P.id 1
  let μ := q.map freeGroupMul
  let η := q.map freeGroupUnit
  let ω := q.map freeGroupInv
  let f2 := q.map freeFTwoOp
  let f0 := q.map freeFZeroOp
  have rel1 : P.comp (P.boxtimes μ id1) μ = P.comp (P.boxtimes id1 μ) μ := groupLeftQuot_rel1
  have rel2 : P.comp (P.boxtimes η id1) μ = id1 := groupLeftQuot_rel2
  have rel4 : P.comp (P.comp f2 (P.boxtimes ω id1)) μ = P.comp f0 η := groupLeftQuot_rel4
  have rel5 : P.comp (P.comp f2 (P.boxtimes id1 ω)) μ = P.comp f0 η := by
    have h : q.map groupRel5Lhs = q.map groupRel5Rhs :=
      factorOperadByHom_sound groupRelPair5_mem_equivGenSet_groupLeftRelSet
    simpa only [groupRel5Lhs_def, groupRel5Rhs_def, EggertOperadHom.map_comp,
      EggertOperadHom.map_boxtimes, EggertOperadHom.map_id] using h
  have hf2_coassoc : P.comp f2 (P.boxtimes f2 id1) = P.comp f2 (P.boxtimes id1 f2) := by
    simpa only [EggertOperadHom.map_comp, EggertOperadHom.map_boxtimes, EggertOperadHom.map_id]
      using congrArg q.map freeGroup_fTwo_coassoc
  have hf2_f0_l : P.comp f2 (P.boxtimes f0 id1) = id1 := by
    simpa only [EggertOperadHom.map_comp, EggertOperadHom.map_boxtimes, EggertOperadHom.map_id]
      using congrArg q.map freeGroup_fTwo_fZero_left
  have hf2_f0_r : P.comp f2 (P.boxtimes id1 f0) = id1 := by
    simpa only [EggertOperadHom.map_comp, EggertOperadHom.map_boxtimes, EggertOperadHom.map_id]
      using congrArg q.map freeGroup_fTwo_fZero_right
  simp only [groupRel3Lhs_def, groupRel3Rhs_def, EggertOperadHom.map_comp,
    EggertOperadHom.map_boxtimes, EggertOperadHom.map_id]
  change P.comp (P.boxtimes id1 η) μ = id1
  calc
    P.comp (P.boxtimes id1 η) μ
      = P.comp (P.comp f2 (P.boxtimes id1 f0)) (P.comp (P.boxtimes id1 η) μ) := by
          rw [hf2_f0_r, P.id_comp]
    _ = P.comp (P.comp f2 (P.boxtimes id1 (P.comp f0 η))) μ := by
          have hf : P.comp (P.boxtimes id1 f0) (P.boxtimes id1 η) =
              P.boxtimes id1 (P.comp f0 η) := by rw [P.boxtimes_comp, P.id_comp]
          rw [← P.comp_assoc, P.comp_assoc f2, hf]
    _ = P.comp (P.comp f2 (P.boxtimes id1 (P.comp (P.comp f2 (P.boxtimes ω id1)) μ))) μ := by
          rw [← rel4]
    _ = P.comp (P.comp f2 (P.boxtimes (P.comp (P.comp f2 (P.boxtimes id1 ω)) μ) id1)) μ :=
          preoperad_fTwo_mul_reassoc hf2_coassoc rel1 id1 ω id1
    _ = P.comp (P.comp f2 (P.boxtimes (P.comp f0 η) id1)) μ := by rw [rel5]
    _ = P.comp (P.comp f2 (P.boxtimes f0 id1)) (P.comp (P.boxtimes η id1) μ) := by
          have hf : P.boxtimes (P.comp f0 η) id1 =
              P.comp (P.boxtimes f0 id1) (P.boxtimes η id1) := by rw [P.boxtimes_comp, P.id_comp]
          rw [hf]; simp only [P.comp_assoc]
    _ = id1 := by rw [hf2_f0_l, P.id_comp, rel2]

/-- Equality of generated multiplicative congruences `(≡_{Z_{\mathrm{G}}}) = (≡_{Y_{\mathrm{G}}})`
in `\mathrm{FREE}_0^{\mathrm{pre}}(X_{\mathrm{G}}) \mathbin{\boxtimes_{\mathrm{bii}}}
\mathrm{FREE}_0^{\mathrm{pre}}(X_{\mathrm{G}})`. -/
theorem equivGenSet_groupLeftRelSet_eq_groupRelSet :
    equivGenSet (freeOperad groupGenSet).preoperad groupLeftRelSet =
      equivGenSet (freeOperad groupGenSet).preoperad groupRelSet := by
  refine equivGenSet_eq_of_subset groupLeftRelSet_subset_groupRelSet ?_
  intro p hp; rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact mem_equivGenSet_of_mem (Or.inl rfl)
  · exact mem_equivGenSet_of_mem (Or.inr (Or.inl rfl))
  · exact groupRelPair3_mem_equivGenSet_groupLeftRelSet
  · exact mem_equivGenSet_of_mem (Or.inr (Or.inr rfl))
  · exact groupRelPair5_mem_equivGenSet_groupLeftRelSet

/-- Equality of presented Eggert-operads
`\mathrm{op}\langle X_{\mathrm{G}} \mid Y_{\mathrm{G}} \rangle =
\mathrm{op}\langle X_{\mathrm{G}} \mid Z_{\mathrm{G}} \rangle`. -/
theorem presentedOperad_groupRelSet_eq_groupLeftRelSet :
    presentedOperad groupGenSet groupRelSet = presentedOperad groupGenSet groupLeftRelSet :=
  presentedOperad_congr equivGenSet_groupLeftRelSet_eq_groupRelSet.symm

/-- Literal equality `\mathrm{GROUP}_0^{\mathrm{fp}} =
\mathrm{op}\langle X_{\mathrm{G}} \mid Z_{\mathrm{G}} \rangle`: associativity, left neutrality, and
left inversion suffice to present `\mathrm{GROUP}_0^{\mathrm{fp}}`. -/
theorem groupFpOperad_eq_presentedOperad_groupLeftRelSet :
    groupFpOperad = presentedOperad groupGenSet groupLeftRelSet :=
  presentedOperad_groupRelSet_eq_groupLeftRelSet

end Papers.arxiv_2305_01854
