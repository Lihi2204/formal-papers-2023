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

public import Papers.arxiv_2305_01854.GroupOperad

/-!
# Operadic Uniqueness and Involution Laws in `\mathrm{GROUP}_0^{\mathrm{fp}}`

This module proves the structural diagonal/projection identities in
`\mathrm{FREE}_0(X_{\mathrm{G}})` and `\mathrm{GROUP}_0^{\mathrm{fp}}`, together with the
operadic uniqueness of the neutral element and inversion, the identity `[[\eta]] \cdot [[\omega]]
= [[\eta]]`, and the involution law `[[\omega]] \cdot [[\omega]] = [[\mathrm{id}_1^{\mathrm{op}}]]`
under standard Lean axioms, following Subsection 4.2 (Lemmas 4.5–4.9) of Roman Haak, *"The free
Eggert-operad and an operadic description of groups"* (`arXiv:2305.01854v1`).

## Main declarations

- `Papers.arxiv_2305_01854.freeGroup_fTwo_coassoc`,
  `Papers.arxiv_2305_01854.freeGroup_fTwo_four`,
  `Papers.arxiv_2305_01854.freeGroup_fTwo_fZero_left`,
  `Papers.arxiv_2305_01854.freeGroup_fTwo_fZero_right`,
  `Papers.arxiv_2305_01854.freeGroup_fTwo_inv_boxtimes_inv`,
  `Papers.arxiv_2305_01854.freeGroup_inv_comp_fZero`: structural identities in
  `\mathrm{FREE}_0^{\mathrm{pre}}(X_{\mathrm{G}})`.
- `Papers.arxiv_2305_01854.groupFp_fTwo_coassoc`, `Papers.arxiv_2305_01854.groupFp_fTwo_four`,
  `Papers.arxiv_2305_01854.groupFp_fTwo_fZero_left`,
  `Papers.arxiv_2305_01854.groupFp_fTwo_fZero_right`,
  `Papers.arxiv_2305_01854.groupFp_fTwo_inv_boxtimes_inv`,
  `Papers.arxiv_2305_01854.groupFp_inv_comp_fZero`: corresponding structural identities in
  `\mathrm{GROUP}_0^{\mathrm{fp}}`.
- `Papers.arxiv_2305_01854.preoperad_id_boxtimes_comp_eq`,
  `Papers.arxiv_2305_01854.preoperad_comp_fZero_boxtimes`,
  `Papers.arxiv_2305_01854.preoperad_fTwo_inv_sq_boxtimes_inv`,
  `Papers.arxiv_2305_01854.preoperad_fTwo_mul_reassoc`: reusable equational helpers on
  preoperads.
- `Papers.arxiv_2305_01854.groupFp_unit_unique`,
  `Papers.arxiv_2305_01854.groupFp_inv_unique`,
  `Papers.arxiv_2305_01854.groupFp_unit_comp_inv`,
  `Papers.arxiv_2305_01854.groupFp_inv_comp_inv`: operadic uniqueness and involution laws in
  `\mathrm{GROUP}_0^{\mathrm{fp}}`.

## Source correspondence

- Subsection 4.2, Lemma 4.5:
  `freeGroup_fTwo_coassoc`..`freeGroup_inv_comp_fZero`,
  `groupFp_fTwo_coassoc`..`groupFp_inv_comp_fZero`.
- Subsection 4.2, Lemma 4.6:
  `groupFp_unit_unique`.
- Subsection 4.2, Lemma 4.7:
  `groupFp_inv_unique`.
- Subsection 4.2, Lemma 4.8:
  `groupFp_unit_comp_inv`.
- Subsection 4.2, Lemma 4.9:
  `groupFp_inv_comp_inv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_01854

universe u

/-! ### Subsection 4.2: Structural identities in `\mathrm{FREE}_0(X_{\mathrm{G}})` and
`\mathrm{GROUP}_0^{\mathrm{fp}}` -/

/-- Coassociativity `[(f^{(2)})^{\mathrm{op}}] \cdot ([(f^{(2)})^{\mathrm{op}}] \boxtimes
[\mathrm{id}_1^{\mathrm{op}}]) = [(f^{(2)})^{\mathrm{op}}] \cdot ([\mathrm{id}_1^{\mathrm{op}}]
\boxtimes [(f^{(2)})^{\mathrm{op}}])` in `\mathrm{FREE}_0^{\mathrm{pre}}(X_{\mathrm{G}})`. -/
theorem freeGroup_fTwo_coassoc :
    (freeOperad groupGenSet).preoperad.comp freeFTwoOp
      ((freeOperad groupGenSet).preoperad.boxtimes freeFTwoOp
        ((freeOperad groupGenSet).preoperad.id 1)) =
      (freeOperad groupGenSet).preoperad.comp freeFTwoOp
        ((freeOperad groupGenSet).preoperad.boxtimes
          ((freeOperad groupGenSet).preoperad.id 1) freeFTwoOp) := by
  have hmap0 :
      map0Op.comp (Preoperad.opMk fTwo) (map0Op.boxtimes (Preoperad.opMk fTwo) (map0Op.id 1)) =
        map0Op.comp (Preoperad.opMk fTwo) (map0Op.boxtimes (map0Op.id 1) (Preoperad.opMk fTwo)) :=
    (Preoperad.opMk_inj).mpr (map0_hom_eq_of_target_one _ _)
  simpa only [freeFTwoOp_def, PreoperadHom.map_comp, PreoperadHom.map_boxtimes,
    PreoperadHom.map_id] using congrArg (freeOperad groupGenSet).structHom.map hmap0

/-- Four-fold diagonal identity `[(f^{(2)})^{\mathrm{op}}] \cdot ([(f^{(2)})^{\mathrm{op}}]
\boxtimes [(f^{(2)})^{\mathrm{op}}]) = [(f^{(2)})^{\mathrm{op}}] \cdot ([(f^{(2)})^{\mathrm{op}}]
\boxtimes [\mathrm{id}_1^{\mathrm{op}}]) \cdot ([\mathrm{id}_1^{\mathrm{op}}] \boxtimes
[(f^{(2)})^{\mathrm{op}}] \boxtimes [\mathrm{id}_1^{\mathrm{op}}])` in
`\mathrm{FREE}_0^{\mathrm{pre}}(X_{\mathrm{G}})`. -/
theorem freeGroup_fTwo_four :
    (freeOperad groupGenSet).preoperad.comp freeFTwoOp
      ((freeOperad groupGenSet).preoperad.boxtimes freeFTwoOp freeFTwoOp) =
      (freeOperad groupGenSet).preoperad.comp
        ((freeOperad groupGenSet).preoperad.comp freeFTwoOp
          ((freeOperad groupGenSet).preoperad.boxtimes freeFTwoOp
            ((freeOperad groupGenSet).preoperad.id 1)))
        ((freeOperad groupGenSet).preoperad.boxtimes
          ((freeOperad groupGenSet).preoperad.boxtimes
            ((freeOperad groupGenSet).preoperad.id 1) freeFTwoOp)
          ((freeOperad groupGenSet).preoperad.id 1)) := by
  have hmap0 :
      map0Op.comp (Preoperad.opMk fTwo)
        (map0Op.boxtimes (Preoperad.opMk fTwo) (Preoperad.opMk fTwo)) =
        map0Op.comp
          (map0Op.comp (Preoperad.opMk fTwo)
            (map0Op.boxtimes (Preoperad.opMk fTwo) (map0Op.id 1)))
          (map0Op.boxtimes (map0Op.boxtimes (map0Op.id 1) (Preoperad.opMk fTwo)) (map0Op.id 1)) :=
    (Preoperad.opMk_inj).mpr (map0_hom_eq_of_target_one _ _)
  simpa only [freeFTwoOp_def, PreoperadHom.map_comp, PreoperadHom.map_boxtimes,
    PreoperadHom.map_id] using congrArg (freeOperad groupGenSet).structHom.map hmap0

/-- Left counitality `[(f^{(2)})^{\mathrm{op}}] \cdot ([(f^{(0)})^{\mathrm{op}}] \boxtimes
[\mathrm{id}_1^{\mathrm{op}}]) = [\mathrm{id}_1^{\mathrm{op}}]` in
`\mathrm{FREE}_0^{\mathrm{pre}}(X_{\mathrm{G}})`. -/
theorem freeGroup_fTwo_fZero_left :
    (freeOperad groupGenSet).preoperad.comp freeFTwoOp
      ((freeOperad groupGenSet).preoperad.boxtimes freeFZeroOp
        ((freeOperad groupGenSet).preoperad.id 1)) =
      (freeOperad groupGenSet).preoperad.id 1 := by
  have hmap0 :
      map0Op.comp (Preoperad.opMk fTwo) (map0Op.boxtimes (Preoperad.opMk fZero) (map0Op.id 1)) =
        map0Op.id 1 :=
    (Preoperad.opMk_inj).mpr (map0_hom_eq_of_target_one _ _)
  simpa only [freeFTwoOp_def, freeFZeroOp_def, PreoperadHom.map_comp, PreoperadHom.map_boxtimes,
    PreoperadHom.map_id] using congrArg (freeOperad groupGenSet).structHom.map hmap0

/-- Right counitality `[(f^{(2)})^{\mathrm{op}}] \cdot ([\mathrm{id}_1^{\mathrm{op}}] \boxtimes
[(f^{(0)})^{\mathrm{op}}]) = [\mathrm{id}_1^{\mathrm{op}}]` in
`\mathrm{FREE}_0^{\mathrm{pre}}(X_{\mathrm{G}})`. -/
theorem freeGroup_fTwo_fZero_right :
    (freeOperad groupGenSet).preoperad.comp freeFTwoOp
      ((freeOperad groupGenSet).preoperad.boxtimes
        ((freeOperad groupGenSet).preoperad.id 1) freeFZeroOp) =
      (freeOperad groupGenSet).preoperad.id 1 := by
  have hmap0 :
      map0Op.comp (Preoperad.opMk fTwo) (map0Op.boxtimes (map0Op.id 1) (Preoperad.opMk fZero)) =
        map0Op.id 1 :=
    (Preoperad.opMk_inj).mpr (map0_hom_eq_of_target_one _ _)
  simpa only [freeFTwoOp_def, freeFZeroOp_def, PreoperadHom.map_comp, PreoperadHom.map_boxtimes,
    PreoperadHom.map_id] using congrArg (freeOperad groupGenSet).structHom.map hmap0

/-- Branching identity `[(f^{(2)})^{\mathrm{op}}] \cdot ([\omega] \boxtimes [\omega]) = [\omega]
\cdot [(f^{(2)})^{\mathrm{op}}]` in `\mathrm{FREE}_0^{\mathrm{pre}}(X_{\mathrm{G}})`. -/
theorem freeGroup_fTwo_inv_boxtimes_inv :
    (freeOperad groupGenSet).preoperad.comp freeFTwoOp
      ((freeOperad groupGenSet).preoperad.boxtimes freeGroupInv freeGroupInv) =
      (freeOperad groupGenSet).preoperad.comp freeGroupInv freeFTwoOp := by
  have hb := (freeOperad groupGenSet).branching 2 freeGroupInv
  rwa [heMap_two_one, (freeOperad groupGenSet).preoperad.tensorPow_two_eq freeGroupInv] at hb

/-- Target-zero identity `[\omega] \cdot [(f^{(0)})^{\mathrm{op}}] = [(f^{(0)})^{\mathrm{op}}]` in
`\mathrm{FREE}_0^{\mathrm{pre}}(X_{\mathrm{G}})`. -/
theorem freeGroup_inv_comp_fZero :
    (freeOperad groupGenSet).preoperad.comp freeGroupInv freeFZeroOp = freeFZeroOp :=
  (freeOperad groupGenSet).hom_zero_eq _ _

/-- Coassociativity of `[[(f^{(2)})^{\mathrm{op}}]]` in `\mathrm{GROUP}_0^{\mathrm{fp}}`. -/
theorem groupFp_fTwo_coassoc :
    groupFpPreoperad.comp groupFpFTwoOp
      (groupFpPreoperad.boxtimes groupFpFTwoOp (groupFpPreoperad.id 1)) =
      groupFpPreoperad.comp groupFpFTwoOp
        (groupFpPreoperad.boxtimes (groupFpPreoperad.id 1) groupFpFTwoOp) := by
  simpa only [EggertOperadHom.map_comp, EggertOperadHom.map_boxtimes, EggertOperadHom.map_id,
    groupFpQuotHom_map_freeFTwoOp] using congrArg groupFpQuotHom.map freeGroup_fTwo_coassoc

/-- Four-fold diagonal identity for `[[(f^{(2)})^{\mathrm{op}}]]` in
`\mathrm{GROUP}_0^{\mathrm{fp}}`. -/
theorem groupFp_fTwo_four :
    groupFpPreoperad.comp groupFpFTwoOp
      (groupFpPreoperad.boxtimes groupFpFTwoOp groupFpFTwoOp) =
      groupFpPreoperad.comp
        (groupFpPreoperad.comp groupFpFTwoOp
          (groupFpPreoperad.boxtimes groupFpFTwoOp (groupFpPreoperad.id 1)))
        (groupFpPreoperad.boxtimes
          (groupFpPreoperad.boxtimes (groupFpPreoperad.id 1) groupFpFTwoOp)
          (groupFpPreoperad.id 1)) := by
  simpa only [EggertOperadHom.map_comp, EggertOperadHom.map_boxtimes, EggertOperadHom.map_id,
    groupFpQuotHom_map_freeFTwoOp] using congrArg groupFpQuotHom.map freeGroup_fTwo_four

/-- Left counitality of `[[(f^{(0)})^{\mathrm{op}}]]` with `[[(f^{(2)})^{\mathrm{op}}]]` in
`\mathrm{GROUP}_0^{\mathrm{fp}}`. -/
theorem groupFp_fTwo_fZero_left :
    groupFpPreoperad.comp groupFpFTwoOp
      (groupFpPreoperad.boxtimes groupFpFZeroOp (groupFpPreoperad.id 1)) =
      groupFpPreoperad.id 1 := by
  simpa only [EggertOperadHom.map_comp, EggertOperadHom.map_boxtimes, EggertOperadHom.map_id,
    groupFpQuotHom_map_freeFTwoOp, groupFpQuotHom_map_freeFZeroOp] using
    congrArg groupFpQuotHom.map freeGroup_fTwo_fZero_left

/-- Right counitality of `[[(f^{(0)})^{\mathrm{op}}]]` with `[[(f^{(2)})^{\mathrm{op}}]]` in
`\mathrm{GROUP}_0^{\mathrm{fp}}`. -/
theorem groupFp_fTwo_fZero_right :
    groupFpPreoperad.comp groupFpFTwoOp
      (groupFpPreoperad.boxtimes (groupFpPreoperad.id 1) groupFpFZeroOp) =
      groupFpPreoperad.id 1 := by
  simpa only [EggertOperadHom.map_comp, EggertOperadHom.map_boxtimes, EggertOperadHom.map_id,
    groupFpQuotHom_map_freeFTwoOp, groupFpQuotHom_map_freeFZeroOp] using
    congrArg groupFpQuotHom.map freeGroup_fTwo_fZero_right

/-- Branching identity `[[(f^{(2)})^{\mathrm{op}}]] \cdot ([[\omega]] \boxtimes [[\omega]]) =
[[\omega]] \cdot [[(f^{(2)})^{\mathrm{op}}]]` in `\mathrm{GROUP}_0^{\mathrm{fp}}`. -/
theorem groupFp_fTwo_inv_boxtimes_inv :
    groupFpPreoperad.comp groupFpFTwoOp
      (groupFpPreoperad.boxtimes groupFpInv groupFpInv) =
      groupFpPreoperad.comp groupFpInv groupFpFTwoOp := by
  simpa only [EggertOperadHom.map_comp, EggertOperadHom.map_boxtimes,
    groupFpQuotHom_map_freeFTwoOp, groupFpQuotHom_map_freeGroupInv] using
    congrArg groupFpQuotHom.map freeGroup_fTwo_inv_boxtimes_inv

/-- Target-zero identity `[[\omega]] \cdot [[(f^{(0)})^{\mathrm{op}}]] =
[[(f^{(0)})^{\mathrm{op}}]]` in `\mathrm{GROUP}_0^{\mathrm{fp}}`. -/
theorem groupFp_inv_comp_fZero :
    groupFpPreoperad.comp groupFpInv groupFpFZeroOp = groupFpFZeroOp := by
  simpa only [EggertOperadHom.map_comp, groupFpQuotHom_map_freeGroupInv,
    groupFpQuotHom_map_freeFZeroOp] using congrArg groupFpQuotHom.map freeGroup_inv_comp_fZero

/-! ### Reusable preoperad equational helpers for group axioms -/

/-- Whiskering identity `(\mathrm{id}_1 \boxtimes f_0) \cdot u = u \boxtimes f_0` in a preoperad
for `u : P(1, 1)` and `f_0 : P(1, 0)`. -/
theorem preoperad_id_boxtimes_comp_eq {P : Preoperad.{u}}
    (u : P.Hom 1 1) (f0 : P.Hom 1 0) :
    P.comp (P.boxtimes (P.id 1) f0) u = P.boxtimes u f0 := by
  conv_lhs => rw [← P.boxtimes_id_zero u]
  rw [P.boxtimes_comp, P.id_comp, P.comp_id]

/-- Whiskering identity `(f_0 \boxtimes \mathrm{id}_1) \cdot v = f_0 \boxtimes v` in a preoperad
for `f_0 : P(1, 0)` and `v : P(1, 2)`. -/
theorem preoperad_comp_fZero_boxtimes {P : Preoperad.{u}}
    (f0 : P.Hom 1 0) (v : P.Hom 1 2) :
    P.comp (P.boxtimes f0 (P.id 1)) v = P.boxtimes f0 v := by
  have hv : P.boxtimes (P.id 0) v = v := P.id_zero_boxtimes_eq v
  conv_lhs => rw [← hv]
  rw [P.boxtimes_comp, P.comp_id, P.id_comp]

/-- Absorption of `\omega^2` against `\omega` in a preoperad satisfying left-inverse, branching,
and target-zero axioms. -/
theorem preoperad_fTwo_inv_sq_boxtimes_inv {P : Preoperad.{u}}
    {μ : P.Hom 2 1} {η : P.Hom 0 1} {ω : P.Hom 1 1} {f2 : P.Hom 1 2} {f0 : P.Hom 1 0}
    (h_inv_mul : P.comp (P.comp f2 (P.boxtimes ω (P.id 1))) μ = P.comp f0 η)
    (h_f2_inv : P.comp f2 (P.boxtimes ω ω) = P.comp ω f2)
    (h_inv_f0 : P.comp ω f0 = f0) :
    P.comp (P.comp f2 (P.boxtimes (P.comp ω ω) ω)) μ = P.comp f0 η := by
  have h1 : P.boxtimes (P.comp ω ω) ω = P.comp (P.boxtimes ω ω) (P.boxtimes ω (P.id 1)) := by
    calc P.boxtimes (P.comp ω ω) ω
      _ = P.boxtimes (P.comp ω ω) (P.comp ω (P.id 1)) := by rw [P.comp_id]
      _ = P.comp (P.boxtimes ω ω) (P.boxtimes ω (P.id 1)) :=
            (P.boxtimes_comp ω ω ω (P.id 1)).symm
  calc
    P.comp (P.comp f2 (P.boxtimes (P.comp ω ω) ω)) μ
      = P.comp (P.comp (P.comp f2 (P.boxtimes ω ω)) (P.boxtimes ω (P.id 1))) μ := by
          rw [h1, ← P.comp_assoc f2]
    _ = P.comp ω (P.comp (P.comp f2 (P.boxtimes ω (P.id 1))) μ) := by
          rw [h_f2_inv, P.comp_assoc ω f2, P.comp_assoc ω]
    _ = P.comp (P.comp ω f0) η := by
          rw [h_inv_mul, ← P.comp_assoc]
    _ = P.comp f0 η := by
          rw [h_inv_f0]

/-- Reassociation of `f_2 \cdot (a \boxtimes (f_2 \cdot (b \boxtimes c) \cdot \mu)) \cdot \mu`
from coassociativity of `f_2` and associativity of `\mu`. -/
theorem preoperad_fTwo_mul_reassoc {P : Preoperad.{u}}
    {μ : P.Hom 2 1} {f2 : P.Hom 1 2}
    (hf2 : P.comp f2 (P.boxtimes f2 (P.id 1)) = P.comp f2 (P.boxtimes (P.id 1) f2))
    (hμ : P.comp (P.boxtimes μ (P.id 1)) μ = P.comp (P.boxtimes (P.id 1) μ) μ)
    (a b c : P.Hom 1 1) :
    P.comp (P.comp f2 (P.boxtimes a (P.comp (P.comp f2 (P.boxtimes b c)) μ))) μ =
      P.comp (P.comp f2 (P.boxtimes (P.comp (P.comp f2 (P.boxtimes a b)) μ) c)) μ := by
  let id1 := P.id 1
  let w : P.Hom 3 3 := P.boxtimes (P.boxtimes a b) c
  have h1 : P.boxtimes a (P.comp (P.comp f2 (P.boxtimes b c)) μ) =
      P.comp (P.boxtimes a (P.comp f2 (P.boxtimes b c))) (P.boxtimes id1 μ) := by
    calc P.boxtimes a (P.comp (P.comp f2 (P.boxtimes b c)) μ)
      _ = P.boxtimes (P.comp a id1) (P.comp (P.comp f2 (P.boxtimes b c)) μ) := by
            rw [P.comp_id]
      _ = P.comp (P.boxtimes a (P.comp f2 (P.boxtimes b c))) (P.boxtimes id1 μ) :=
            (P.boxtimes_comp a id1 _ μ).symm
  have h2 : P.boxtimes a (P.comp f2 (P.boxtimes b c)) = P.comp (P.boxtimes id1 f2) w := by
    have hw : P.boxtimes a (P.boxtimes b c) = w := (P.boxtimes_assoc_eq a b c).symm
    calc P.boxtimes a (P.comp f2 (P.boxtimes b c))
      _ = P.boxtimes (P.comp id1 a) (P.comp f2 (P.boxtimes b c)) := by rw [P.id_comp]
      _ = P.comp (P.boxtimes id1 f2) (P.boxtimes a (P.boxtimes b c)) :=
            (P.boxtimes_comp id1 a f2 _).symm
      _ = P.comp (P.boxtimes id1 f2) w := by rw [hw]
  have hfold : P.comp (P.boxtimes f2 id1) (P.comp w (P.boxtimes μ id1)) =
      P.boxtimes (P.comp (P.comp f2 (P.boxtimes a b)) μ) c := by
    dsimp [w]
    rw [← P.comp_assoc, P.boxtimes_comp, P.id_comp, P.boxtimes_comp, P.comp_id]
  calc
    P.comp (P.comp f2 (P.boxtimes a (P.comp (P.comp f2 (P.boxtimes b c)) μ))) μ
      = P.comp (P.comp f2 (P.boxtimes id1 f2)) (P.comp w (P.comp (P.boxtimes id1 μ) μ)) := by
          rw [h1, h2]; simp only [P.comp_assoc]
    _ = P.comp (P.comp f2 (P.boxtimes f2 id1)) (P.comp w (P.comp (P.boxtimes μ id1) μ)) := by
          rw [← hf2, ← hμ]
    _ = P.comp (P.comp f2 (P.boxtimes (P.comp (P.comp f2 (P.boxtimes a b)) μ) c)) μ := by
          rw [P.comp_assoc f2, ← P.comp_assoc w, ← P.comp_assoc (P.boxtimes f2 id1),
            hfold, ← P.comp_assoc]

/-! ### Operadic uniqueness and involution properties in `\mathrm{GROUP}_0^{\mathrm{fp}}` -/

/-- Operadic uniqueness of the neutral element: every `\eta' \in \mathrm{GROUP}_0^{\mathrm{fp}}
(0, 1)` satisfying `(\eta' \boxtimes [[\mathrm{id}_1^{\mathrm{op}}]]) \cdot [[\mu]] =
[[\mathrm{id}_1^{\mathrm{op}}]]` equals `[[\eta]]`. -/
theorem groupFp_unit_unique (η' : groupFpPreoperad.Hom 0 1)
    (hη' : groupFpPreoperad.comp
      (groupFpPreoperad.boxtimes η' (groupFpPreoperad.id 1)) groupFpMul =
        groupFpPreoperad.id 1) :
    η' = groupFpUnit := by
  let P := groupFpPreoperad
  calc
    η' = P.comp (P.boxtimes η' (P.id 0)) (P.id 1) := by rw [P.boxtimes_id_zero, P.comp_id]
    _ = P.comp (P.boxtimes η' (P.id 0))
          (P.comp (P.boxtimes (P.id 1) groupFpUnit) groupFpMul) := by rw [groupFp_mul_unit]
    _ = P.comp (P.boxtimes η' groupFpUnit) groupFpMul := by
          rw [← P.comp_assoc, P.comp_boxtimes_id_id_boxtimes]
    _ = P.comp (P.boxtimes (P.id 0) groupFpUnit)
          (P.comp (P.boxtimes η' (P.id 1)) groupFpMul) := by
          rw [← P.comp_id_boxtimes_boxtimes_id, P.comp_assoc]
    _ = groupFpUnit := by rw [hη', P.comp_id, P.id_zero_boxtimes_eq groupFpUnit]

/-- Operadic uniqueness of inversion: every `\omega' \in \mathrm{GROUP}_0^{\mathrm{fp}}(1, 1)`
satisfying `[[(f^{(2)})^{\mathrm{op}}]] \cdot (\omega' \boxtimes [[\mathrm{id}_1^{\mathrm{op}}]])
\cdot [[\mu]] = [[(f^{(0)})^{\mathrm{op}}]] \cdot [[\eta]]` equals `[[\omega]]`. -/
theorem groupFp_inv_unique (ω' : groupFpPreoperad.Hom 1 1)
    (hω' : groupFpPreoperad.comp
      (groupFpPreoperad.comp groupFpFTwoOp
        (groupFpPreoperad.boxtimes ω' (groupFpPreoperad.id 1)))
      groupFpMul =
        groupFpPreoperad.comp groupFpFZeroOp groupFpUnit) :
    ω' = groupFpInv := by
  let P := groupFpPreoperad
  let id1 := P.id 1
  let μ := groupFpMul
  let η := groupFpUnit
  let ω := groupFpInv
  let f2 := groupFpFTwoOp
  let f0 := groupFpFZeroOp
  have hend : P.comp (P.comp f2 (P.boxtimes (P.comp f0 η) ω)) μ = ω := by
    have h1 : P.boxtimes (P.comp f0 η) ω =
        P.comp (P.comp (P.boxtimes f0 id1) ω) (P.boxtimes η id1) := by
      calc P.boxtimes (P.comp f0 η) ω
        _ = P.boxtimes (P.comp f0 η) (P.comp ω id1) := by rw [P.comp_id]
        _ = P.comp (P.boxtimes f0 ω) (P.boxtimes η id1) := (P.boxtimes_comp f0 η ω id1).symm
        _ = P.comp (P.comp (P.boxtimes f0 id1) ω) (P.boxtimes η id1) := by
              rw [← P.comp_boxtimes_id_id_boxtimes f0 ω, P.id_zero_boxtimes_eq ω]
    calc
      P.comp (P.comp f2 (P.boxtimes (P.comp f0 η) ω)) μ
        = P.comp (P.comp f2 (P.boxtimes f0 id1))
            (P.comp ω (P.comp (P.boxtimes η id1) μ)) := by rw [h1]; simp only [P.comp_assoc]
      _ = ω := by rw [groupFp_fTwo_fZero_left, P.id_comp, groupFp_unit_mul, P.comp_id]
  calc
    ω' = P.comp (P.comp f2 (P.boxtimes id1 f0)) ω' := by rw [groupFp_fTwo_fZero_right, P.id_comp]
    _ = P.comp (P.comp f2 (P.boxtimes ω' f0)) (P.comp (P.boxtimes id1 η) μ) := by
          rw [P.comp_assoc, preoperad_id_boxtimes_comp_eq ω' f0, groupFp_mul_unit, P.comp_id]
    _ = P.comp (P.comp f2 (P.boxtimes ω' (P.comp f0 η))) μ := by
          have hf : P.comp (P.boxtimes ω' f0) (P.boxtimes id1 η) =
              P.boxtimes ω' (P.comp f0 η) := by rw [P.boxtimes_comp, P.comp_id]
          rw [← P.comp_assoc, P.comp_assoc f2, hf]
    _ = P.comp (P.comp f2 (P.boxtimes ω' (P.comp (P.comp f2 (P.boxtimes id1 ω)) μ))) μ := by
          rw [← groupFp_mul_inv]
    _ = P.comp (P.comp f2 (P.boxtimes (P.comp (P.comp f2 (P.boxtimes ω' id1)) μ) ω)) μ :=
          preoperad_fTwo_mul_reassoc groupFp_fTwo_coassoc groupFp_mul_assoc ω' id1 ω
    _ = P.comp (P.comp f2 (P.boxtimes (P.comp f0 η) ω)) μ := by rw [hω']
    _ = ω := hend

/-- Operadic identity `[[\eta]] \cdot [[\omega]] = [[\eta]]` in `\mathrm{GROUP}_0^{\mathrm{fp}}`
(the inverse of the neutral element is the neutral element). -/
theorem groupFp_unit_comp_inv :
    groupFpPreoperad.comp groupFpUnit groupFpInv = groupFpUnit := by
  let P := groupFpPreoperad
  have h_unit_f0 : P.comp groupFpUnit groupFpFZeroOp = P.id 0 := groupFpOperad.hom_zero_eq _ _
  have h_branch : P.boxtimes groupFpUnit groupFpUnit = P.comp groupFpUnit groupFpFTwoOp := by
    have hb := groupFpOperad.branching 2 groupFpUnit
    rwa [heMap_two_zero, ← map0.op_id 0, groupFpStructHom.map_id, P.id_comp,
      P.tensorPow_two_eq groupFpUnit, heMap_two_one] at hb
  let u := P.comp groupFpUnit groupFpInv
  calc
    u = P.comp (P.boxtimes u (P.id 0)) (P.id 1) := by rw [P.boxtimes_id_zero, P.comp_id]
    _ = P.comp (P.boxtimes u (P.id 0)) (P.comp (P.boxtimes (P.id 1) groupFpUnit) groupFpMul) := by
          rw [groupFp_mul_unit]
    _ = P.comp (P.boxtimes u groupFpUnit) groupFpMul := by
          rw [← P.comp_assoc, P.comp_boxtimes_id_id_boxtimes]
    _ = P.comp (P.comp (P.boxtimes groupFpUnit groupFpUnit)
          (P.boxtimes groupFpInv (P.id 1))) groupFpMul := by
          have hu : P.boxtimes u groupFpUnit =
              P.comp (P.boxtimes groupFpUnit groupFpUnit) (P.boxtimes groupFpInv (P.id 1)) := by
            rw [P.boxtimes_comp, P.comp_id]
          rw [hu]
    _ = P.comp groupFpUnit
          (P.comp (P.comp groupFpFTwoOp (P.boxtimes groupFpInv (P.id 1))) groupFpMul) := by
          rw [h_branch, P.comp_assoc groupFpUnit groupFpFTwoOp, P.comp_assoc groupFpUnit]
    _ = P.comp (P.comp groupFpUnit groupFpFZeroOp) groupFpUnit := by
          rw [groupFp_inv_mul, ← P.comp_assoc]
    _ = groupFpUnit := by rw [h_unit_f0, P.id_comp]

/-- Operadic involution identity `[[\omega]] \cdot [[\omega]] = [[\mathrm{id}_1^{\mathrm{op}}]]` in
`\mathrm{GROUP}_0^{\mathrm{fp}}`. -/
theorem groupFp_inv_comp_inv :
    groupFpPreoperad.comp groupFpInv groupFpInv = groupFpPreoperad.id 1 := by
  let P := groupFpPreoperad
  let id1 := P.id 1
  let μ := groupFpMul
  let η := groupFpUnit
  let ω := groupFpInv
  let f2 := groupFpFTwoOp
  let f0 := groupFpFZeroOp
  let v := P.comp ω ω
  have hvω : P.comp (P.comp f2 (P.boxtimes v ω)) μ = P.comp f0 η :=
    preoperad_fTwo_inv_sq_boxtimes_inv groupFp_inv_mul groupFp_fTwo_inv_boxtimes_inv
      groupFp_inv_comp_fZero
  calc
    v = P.comp (P.comp f2 (P.boxtimes id1 f0)) v := by rw [groupFp_fTwo_fZero_right, P.id_comp]
    _ = P.comp (P.comp f2 (P.boxtimes v f0)) (P.comp (P.boxtimes id1 η) μ) := by
          rw [P.comp_assoc, preoperad_id_boxtimes_comp_eq v f0, groupFp_mul_unit, P.comp_id]
    _ = P.comp (P.comp f2 (P.boxtimes v (P.comp f0 η))) μ := by
          have hf : P.comp (P.boxtimes v f0) (P.boxtimes id1 η) = P.boxtimes v (P.comp f0 η) := by
            rw [P.boxtimes_comp, P.comp_id]
          rw [← P.comp_assoc, P.comp_assoc f2, hf]
    _ = P.comp (P.comp f2 (P.boxtimes v (P.comp (P.comp f2 (P.boxtimes ω id1)) μ))) μ := by
          rw [← groupFp_inv_mul]
    _ = P.comp (P.comp f2 (P.boxtimes (P.comp (P.comp f2 (P.boxtimes v ω)) μ) id1)) μ :=
          preoperad_fTwo_mul_reassoc groupFp_fTwo_coassoc groupFp_mul_assoc v ω id1
    _ = P.comp (P.comp f2 (P.boxtimes (P.comp f0 η) id1)) μ := by rw [hvω]
    _ = P.comp (P.comp f2 (P.boxtimes f0 id1)) (P.comp (P.boxtimes η id1) μ) := by
          have hf : P.boxtimes (P.comp f0 η) id1 = P.comp (P.boxtimes f0 id1) (P.boxtimes η id1) :=
            by rw [P.boxtimes_comp, P.id_comp]
          rw [hf]; simp only [P.comp_assoc]
    _ = id1 := by rw [groupFp_fTwo_fZero_left, P.id_comp, groupFp_unit_mul]

end Papers.arxiv_2305_01854
