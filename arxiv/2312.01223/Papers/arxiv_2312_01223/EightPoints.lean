module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Damásdi, Zichao Dong, Manfred
   Scheucher, Ji Zeng, "Saturation results around the Erdős–Szekeres problem", arXiv:2312.01223,
   https://arxiv.org/abs/2312.01223, DOI: https://doi.org/10.1016/j.ejc.2025.104236. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01223.CupCapDefs

/-!
# Explicit 8-Point $(4, 5)$-Cup–Cap-Saturated Configurations

This module formalizes the explicit 8-point $(4, 5)$-cup–cap-saturated construction from Section 4
and Appendix A of Damásdi, Dong, Scheucher, and Zeng, *Saturation results around the
Erdős–Szekeres problem* (`arXiv:2312.01223`, `main.tex`, `8points.py`), together with a shifted
variant that is
additionally very generic (`IsVeryGeneric`) for Section 5, all under standard Lean axioms.

## Main declarations

- **Explicit point sets**: `Papers.arxiv_2312_01223.eightPointSet` (exact paper construction)
  and `Papers.arxiv_2312_01223.veryGenericEightPointSet` (shifted first point `(-59, 40)`).
- **Properties of `eightPointSet`**: `Papers.arxiv_2312_01223.eightPointSet_card`,
  `Papers.arxiv_2312_01223.isPlanarGeneric_eightPointSet`,
  `Papers.arxiv_2312_01223.isCupCapFree_eightPointSet`,
  `Papers.arxiv_2312_01223.isCupCapSaturated_eightPointSet`.
- **Properties of `veryGenericEightPointSet`**:
  `Papers.arxiv_2312_01223.veryGenericEightPointSet_card`,
  `Papers.arxiv_2312_01223.isVeryGeneric_veryGenericEightPointSet`,
  `Papers.arxiv_2312_01223.isPlanarGeneric_veryGenericEightPointSet`,
  `Papers.arxiv_2312_01223.isCupCapFree_veryGenericEightPointSet`,
  `Papers.arxiv_2312_01223.isCupCapSaturated_veryGenericEightPointSet`.
-/

public section

namespace Papers.arxiv_2312_01223

open EuclideanGeometry Set
open scoped EuclideanSpace

/-! ### Integer Coordinate Helpers, Farkas Certificates, and Decision Trees -/

section Helpers

private abbrev IntPt := ℤ × ℤ
private abbrev IntIneq := ℤ × ℤ × ℤ
private abbrev FarkasCert := ℤ × List (ℕ × ℤ)

private noncomputable def toRealPt (p : IntPt) : EuclideanSpace ℝ (Fin 2) :=
  planarPoint (p.1 : ℝ) (p.2 : ℝ)

private noncomputable def evalPoints (pts : Fin 8 → IntPt) (i : Fin 8) :
    EuclideanSpace ℝ (Fin 2) :=
  toRealPt (pts i)

private noncomputable def pointsFinset (pts : Fin 8 → IntPt) :
    Finset (EuclideanSpace ℝ (Fin 2)) :=
  Finset.univ.image (evalPoints pts)

private def listStrictlySorted : List ℤ → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => decide (x < y) && listStrictlySorted (y :: rest)

private def xSorted8 (pts : Fin 8 → IntPt) : Bool :=
  listStrictlySorted (List.ofFn fun i : Fin 8 ↦ (pts i).1)

private def det3Int (a b c : IntPt) : ℤ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

private def noCollinear3 (pts : Fin 8 → IntPt) : Bool :=
  (List.finRange 8).all fun i ↦ (List.finRange 8).all fun j ↦ (List.finRange 8).all fun k ↦
    !(i < j && j < k) || decide (det3Int (pts i) (pts j) (pts k) ≠ 0)

private def no4Cup5Cap (pts : Fin 8 → IntPt) : Bool :=
  let no4 := (List.finRange 8).all fun i ↦ (List.finRange 8).all fun j ↦
    (List.finRange 8).all fun k ↦ (List.finRange 8).all fun l ↦
      !(i < j && j < k && k < l) ||
        !(0 < det3Int (pts i) (pts j) (pts k) && 0 < det3Int (pts j) (pts k) (pts l))
  let no5 := (List.finRange 8).all fun i ↦ (List.finRange 8).all fun j ↦
    (List.finRange 8).all fun k ↦ (List.finRange 8).all fun l ↦
      (List.finRange 8).all fun m ↦
        !(i < j && j < k && k < l && l < m) ||
          !(det3Int (pts i) (pts j) (pts k) < 0 &&
            det3Int (pts j) (pts k) (pts l) < 0 &&
            det3Int (pts k) (pts l) (pts m) < 0)
  no4 && no5

private def lineIneq (pts : Fin 8 → IntPt) (sgn : ℤ) (i j : Fin 8) : IntIneq :=
  let dx := (pts j).1 - (pts i).1
  let dy := (pts j).2 - (pts i).2
  (sgn * (-dy), sgn * dx, sgn * (dy * (pts i).1 - dx * (pts i).2))

private def checkCert (ineqs : List IntIneq) (target : IntIneq) (cert : FarkasCert) : Bool :=
  let k := cert.1
  let pairs := cert.2
  let sumA := pairs.foldl (fun (acc : ℤ) ⟨idx, c⟩ ↦ acc + c * (ineqs.getD idx (0, 0, 0)).1) 0
  let sumB := pairs.foldl (fun (acc : ℤ) ⟨idx, c⟩ ↦ acc + c * (ineqs.getD idx (0, 0, 0)).2.1) 0
  let sumC := pairs.foldl (fun (acc : ℤ) ⟨idx, c⟩ ↦ acc + c * (ineqs.getD idx (0, 0, 0)).2.2) 0
  decide (0 < k) &&
    pairs.all (fun ⟨idx, c⟩ ↦ decide (idx < ineqs.length) && decide (0 ≤ c)) &&
    pairs.any (fun ⟨_, c⟩ ↦ decide (0 < c)) &&
    decide (sumA = k * target.1) && decide (sumB = k * target.2.1) &&
    decide (sumC ≤ k * target.2.2)

private inductive SlabTree8 : Type
  | node (i j : Fin 8) (above below : SlabTree8)
  | cupLeaf (i j k : Fin 8) (certs : List FarkasCert)
  | capLeaf (i j k l : Fin 8) (certs : List FarkasCert)

private def cupConds (s : Fin 9) (i j k : Fin 8) : List (ℤ × Fin 8 × Fin 8) :=
  if s.1 ≤ i.1 then [(1, i, j)]
  else if s.1 ≤ j.1 then [(-1, i, j), (1, j, k)]
  else if s.1 ≤ k.1 then [(1, i, j), (-1, j, k)]
  else [(1, j, k)]

private def capConds (s : Fin 9) (i j k l : Fin 8) : List (ℤ × Fin 8 × Fin 8) :=
  if s.1 ≤ i.1 then [(-1, i, j)]
  else if s.1 ≤ j.1 then [(1, i, j), (-1, j, k)]
  else if s.1 ≤ k.1 then [(-1, i, j), (1, j, k), (-1, k, l)]
  else if s.1 ≤ l.1 then [(-1, j, k), (1, k, l)]
  else [(-1, k, l)]

private def checkTree (pts : Fin 8 → IntPt) (s : Fin 9) : List IntIneq → SlabTree8 → Bool
  | ineqs, .node i j above below =>
      decide (i < j) &&
        checkTree pts s (ineqs ++ [lineIneq pts 1 i j]) above &&
        checkTree pts s (ineqs ++ [lineIneq pts (-1) i j]) below
  | ineqs, .cupLeaf i j k certs =>
      let conds := cupConds s i j k
      decide (i < j && j < k && 0 < det3Int (pts i) (pts j) (pts k) &&
        certs.length = conds.length) &&
        (conds.zip certs).all fun ⟨⟨sgn, u, v⟩, cert⟩ ↦
          checkCert ineqs (lineIneq pts sgn u v) cert
  | ineqs, .capLeaf i j k l certs =>
      let conds := capConds s i j k l
      decide (i < j && j < k && k < l &&
        det3Int (pts i) (pts j) (pts k) < 0 &&
        det3Int (pts j) (pts k) (pts l) < 0 &&
        certs.length = conds.length) &&
        (conds.zip certs).all fun ⟨⟨sgn, u, v⟩, cert⟩ ↦
          checkCert ineqs (lineIneq pts sgn u v) cert

private def slabBase (pts : Fin 8 → IntPt) (s : Fin 9) : List IntIneq :=
  if _ : s.1 = 0 then [(-1, 0, (pts 0).1)]
  else if _ : s.1 = 8 then [(1, 0, -(pts 7).1)]
  else [(1, 0, -(pts ⟨s.1 - 1, by omega⟩).1), (-1, 0, (pts ⟨s.1, by omega⟩).1)]

private def checkSat8 (pts : Fin 8 → IntPt) (trees : List SlabTree8) : Bool :=
  xSorted8 pts && noCollinear3 pts && no4Cup5Cap pts &&
    decide (trees.length = 9) &&
    (List.finRange 9).all fun s ↦
      checkTree pts s (slabBase pts s) (trees.getD s.1 (.cupLeaf 0 1 2 []))

private def eventX (pts : Fin 8 → IntPt) (ev : ℕ × ℕ × ℕ × ℕ) : ℤ × ℤ :=
  if _ : ev.1 = 8 then ((pts (Fin.ofNat 8 ev.2.1)).1, 1)
  else
    let i1 := Fin.ofNat 8 ev.1
    let j1 := Fin.ofNat 8 ev.2.1
    let i2 := Fin.ofNat 8 ev.2.2.1
    let j2 := Fin.ofNat 8 ev.2.2.2
    let dx1 := (pts j1).1 - (pts i1).1
    let dy1 := (pts j1).2 - (pts i1).2
    let c1 := dy1 * (pts i1).1 - dx1 * (pts i1).2
    let dx2 := (pts j2).1 - (pts i2).1
    let dy2 := (pts j2).2 - (pts i2).2
    let c2 := dy2 * (pts i2).1 - dx2 * (pts i2).2
    let den := dy1 * (-dx2) - dy2 * (-dx1)
    let num := c1 * (-dx2) - c2 * (-dx1)
    if 0 < den then (num, den) else (-num, -den)

private def checkEventOrder (pts : Fin 8 → IntPt) : List (ℕ × ℕ × ℕ × ℕ) → Bool
  | [] | [_] => true
  | e₁ :: e₂ :: rest =>
      let (n₁, d₁) := eventX pts e₁
      let (n₂, d₂) := eventX pts e₂
      decide (0 < d₁ && 0 < d₂ && n₁ * d₂ < n₂ * d₁) && checkEventOrder pts (e₂ :: rest)

private def isPtEvent (k : Fin 8) (ev : ℕ × ℕ × ℕ × ℕ) : Bool :=
  ev.1 = 8 && ev.2.1 = k.1

private def isInterEvent (i₁ j₁ i₂ j₂ : Fin 8) (ev : ℕ × ℕ × ℕ × ℕ) : Bool :=
  ev.1 = i₁.1 && ev.2.1 = j₁.1 && ev.2.2.1 = i₂.1 && ev.2.2.2 = j₂.1

private def checkVeryGenericEvents (pts : Fin 8 → IntPt)
    (evs : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  checkEventOrder pts evs &&
    ((List.finRange 8).all fun k ↦ evs.any (isPtEvent k)) &&
    ((List.finRange 8).all fun i₁ ↦ (List.finRange 8).all fun j₁ ↦
      (List.finRange 8).all fun i₂ ↦ (List.finRange 8).all fun j₂ ↦
        !(decide (i₁ < j₁ && i₂ < j₂ && (i₁.1 < i₂.1 || (i₁.1 = i₂.1 && j₁.1 < j₂.1)) &&
          i₁ ≠ i₂ && i₁ ≠ j₂ && j₁ ≠ i₂ && j₁ ≠ j₂)) ||
          evs.any (isInterEvent i₁ j₁ i₂ j₂))

/-! ### Algebraic Soundness of the Integer Checkers -/

private lemma xSorted8_sound {pts : Fin 8 → IntPt} (h : xSorted8 pts = true) :
    StrictMono (fun i : Fin 8 ↦ ((pts i).1 : ℝ)) := by
  have hlist : ∀ (l : List ℤ), listStrictlySorted l = true →
      ∀ i j, (hi : i < l.length) → (hj : j < l.length) → i < j → l[i] < l[j] := by
    intro l
    induction l with
    | nil => intro _ i j hi; simp at hi
    | cons a t ih =>
        cases t with
        | nil => intro _ i j hi hj hij; simp at hi hj; omega
        | cons b rest =>
            intro hs i j hi hj hij
            simp only [listStrictlySorted, Bool.and_eq_true, decide_eq_true_eq] at hs
            rcases i with _ | i'
            · rcases j with _ | j'
              · omega
              · rcases j' with _ | j''
                · exact hs.1
                · exact hs.1.trans (ih hs.2 0 (j'' + 1) (by simp) (by simpa using hj) (by omega))
            · rcases j with _ | j'
              · omega
              · exact ih hs.2 i' j' (by simpa using hi) (by simpa using hj) (by omega)
  intro i j hij
  have hs := hlist (List.ofFn fun k : Fin 8 ↦ (pts k).1) h i.1 j.1 (by simp) (by simp) hij
  simp only [List.getElem_ofFn] at hs
  exact Int.cast_lt.mpr hs

private lemma evalPoints_fst_strictMono {pts : Fin 8 → IntPt} (h : xSorted8 pts = true) :
    StrictMono (fun i : Fin 8 ↦ evalPoints pts i 0) :=
  fun i j hij ↦ by simpa [evalPoints, toRealPt] using xSorted8_sound h hij

private lemma evalPoints_injective {pts : Fin 8 → IntPt} (h : xSorted8 pts = true) :
    Function.Injective (evalPoints pts) :=
  fun _ _ hij ↦ (evalPoints_fst_strictMono h).injective (congrArg (fun p ↦ p 0) hij)

private lemma pointsFinset_card {pts : Fin 8 → IntPt} (h : xSorted8 pts = true) :
    (pointsFinset pts).card = 8 := by
  rw [pointsFinset, Finset.card_image_of_injective _ (evalPoints_injective h), Finset.card_fin]

private lemma evalPoints_mem_pointsFinset (pts : Fin 8 → IntPt) (i : Fin 8) :
    evalPoints pts i ∈ (pointsFinset pts : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [pointsFinset]
  exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))

private lemma evalPoints_areaForm_eq {pts : Fin 8 → IntPt} (i j k : Fin 8) :
    stdPlaneOrientation.areaForm (evalPoints pts j - evalPoints pts i)
      (evalPoints pts k - evalPoints pts i) = (det3Int (pts i) (pts j) (pts k) : ℝ) := by
  simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, evalPoints, toRealPt,
    planarPoint_apply_zero, planarPoint_apply_one, det3Int]
  push_cast; ring

private lemma isPlanarGeneric_of_check {pts : Fin 8 → IntPt} (hx : xSorted8 pts = true)
    (hnc : noCollinear3 pts = true) :
    IsPlanarGeneric (pointsFinset pts : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hmono := evalPoints_fst_strictMono hx
  have hdet : ∀ i j k : Fin 8, i < j → j < k → det3Int (pts i) (pts j) (pts k) ≠ 0 := by
    intro i j k hij hjk
    simp only [noCollinear3, List.all_eq_true, List.mem_finRange, true_implies,
      Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_eq_eq_false_or_eq_false,
      decide_eq_false_iff_not, not_lt, decide_eq_true_eq] at hnc
    rcases hnc i j k with h | h
    · rcases h with h | h <;> omega
    · exact h
  rw [isPlanarGeneric_iff, inAffineGeneralPosition_fin_two_iff_areaForm_ne_zero]
  refine ⟨?_, fun p hp q hq h0 ↦ ?_⟩
  · intro p hp q hq r hr hpq hpr hqr
    simp only [pointsFinset, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_range] at hp hq hr
    rcases hp with ⟨i, rfl⟩; rcases hq with ⟨j, rfl⟩; rcases hr with ⟨k, rfl⟩
    have hij : i ≠ j := fun h ↦ hpq (congrArg _ h)
    have hik : i ≠ k := fun h ↦ hpr (congrArg _ h)
    have hjk : j ≠ k := fun h ↦ hqr (congrArg _ h)
    have hsort : ∀ a b c : Fin 8, a < b → b < c →
        stdPlaneOrientation.areaForm (evalPoints pts b - evalPoints pts a)
          (evalPoints pts c - evalPoints pts a) ≠ 0 := fun a b c hab hbc ↦ by
      rw [evalPoints_areaForm_eq]; exact Int.cast_ne_zero.mpr (hdet a b c hab hbc)
    have hid1 : ∀ u v w : EuclideanSpace ℝ (Fin 2),
        stdPlaneOrientation.areaForm (v - u) (w - u) =
          -stdPlaneOrientation.areaForm (w - u) (v - u) :=
      fun u v w ↦ stdPlaneOrientation.areaForm_swap _ _
    have hid2 : ∀ u v w : EuclideanSpace ℝ (Fin 2),
        stdPlaneOrientation.areaForm (v - u) (w - u) =
          stdPlaneOrientation.areaForm (w - v) (u - v) := by
      intro u v w; simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
    rcases lt_or_gt_of_ne hij with hij_lt | hji_lt
    · rcases lt_or_gt_of_ne hik with hik_lt | hki_lt
      · rcases lt_or_gt_of_ne hjk with hjk_lt | hkj_lt
        · exact hsort i j k hij_lt hjk_lt
        · rw [hid1]; exact neg_ne_zero.mpr (hsort i k j hik_lt hkj_lt)
      · rw [hid2, hid2]; exact hsort k i j hki_lt hij_lt
    · rcases lt_or_gt_of_ne hjk with hjk_lt | hkj_lt
      · rcases lt_or_gt_of_ne hik with hik_lt | hki_lt
        · rw [hid2, hid1]; exact neg_ne_zero.mpr (hsort j i k hji_lt hik_lt)
        · rw [hid2]; exact hsort j k i hjk_lt hki_lt
      · rw [hid2, hid2, hid1]; exact neg_ne_zero.mpr (hsort k j i hkj_lt hji_lt)
  · simp only [pointsFinset, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_range] at hp hq
    rcases hp with ⟨i, rfl⟩; rcases hq with ⟨j, rfl⟩
    exact congrArg (evalPoints pts) (hmono.injective h0)

private lemma isCupCapFree_of_check {pts : Fin 8 → IntPt} (hx : xSorted8 pts = true)
    (hfree : no4Cup5Cap pts = true) :
    IsCupCapFree (pointsFinset pts : Set (EuclideanSpace ℝ (Fin 2))) 4 5 := by
  have hmono := evalPoints_fst_strictMono hx
  simp only [no4Cup5Cap, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_eq_eq_false_or_eq_false,
    decide_eq_false_iff_not, not_lt] at hfree
  rcases hfree with ⟨hno4, hno5⟩
  have extract_mono : ∀ (C : Finset (EuclideanSpace ℝ (Fin 2)))
      (f : Fin C.card → EuclideanSpace ℝ (Fin 2)),
      Set.range f = (C : Set (EuclideanSpace ℝ (Fin 2))) →
      (C : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (pointsFinset pts : Set (EuclideanSpace ℝ (Fin 2))) →
      StrictMono (fun i ↦ f i 0) →
      ∃ u : Fin C.card → Fin 8, (∀ a, evalPoints pts (u a) = f a) ∧ StrictMono u := by
    intro C f hrange hCS hf
    have hidx : ∀ a : Fin C.card, ∃ u : Fin 8, evalPoints pts u = f a := fun a ↦ by
      have haS := hCS (hrange ▸ Set.mem_range_self a)
      simpa [pointsFinset] using haS
    choose u hu using hidx
    refine ⟨u, hu, fun a b hab ↦ ?_⟩
    have hlt : evalPoints pts (u a) 0 < evalPoints pts (u b) 0 := by rw [hu a, hu b]; exact hf hab
    by_contra hle; exact hlt.not_ge (hmono.monotone (not_lt.mp hle))
  rw [isCupCapFree_iff]
  constructor
  · rintro ⟨C, hCS, hcard, f, hrange, hf⟩
    obtain ⟨u, hu, hu_mono⟩ := extract_mono C f hrange hCS hf.1
    let i := u ⟨0, by omega⟩; let j := u ⟨1, by omega⟩
    let k := u ⟨2, by omega⟩; let l := u ⟨3, by omega⟩
    have hij : i < j := hu_mono (by simp [Fin.lt_def])
    have hjk : j < k := hu_mono (by simp [Fin.lt_def])
    have hkl : k < l := hu_mono (by simp [Fin.lt_def])
    have hs1 : planarSlope (evalPoints pts i) (evalPoints pts j) <
        planarSlope (evalPoints pts j) (evalPoints pts k) := by
      have h := hf.2 0 (by omega)
      simpa [(hu ⟨0, by omega⟩).symm, (hu ⟨1, by omega⟩).symm, (hu ⟨2, by omega⟩).symm] using h
    have hs2 : planarSlope (evalPoints pts j) (evalPoints pts k) <
        planarSlope (evalPoints pts k) (evalPoints pts l) := by
      have h := hf.2 1 (by omega)
      simpa [(hu ⟨1, by omega⟩).symm, (hu ⟨2, by omega⟩).symm, (hu ⟨3, by omega⟩).symm] using h
    rw [← areaForm_pos_iff_planarSlope_lt (hmono hij) (hmono hjk), evalPoints_areaForm_eq] at hs1
    rw [← areaForm_pos_iff_planarSlope_lt (hmono hjk) (hmono hkl), evalPoints_areaForm_eq] at hs2
    have h1 := Int.cast_pos.mp hs1; have h2 := Int.cast_pos.mp hs2
    rcases hno4 i j k l with hord | hneg
    · rcases hord with ((h | h) | h) <;> omega
    · rcases hneg with h | h <;> omega
  · rintro ⟨C, hCS, hcard, f, hrange, hf⟩
    obtain ⟨u, hu, hu_mono⟩ := extract_mono C f hrange hCS hf.1
    let i := u ⟨0, by omega⟩; let j := u ⟨1, by omega⟩; let k := u ⟨2, by omega⟩
    let l := u ⟨3, by omega⟩; let m := u ⟨4, by omega⟩
    have hij : i < j := hu_mono (by simp [Fin.lt_def])
    have hjk : j < k := hu_mono (by simp [Fin.lt_def])
    have hkl : k < l := hu_mono (by simp [Fin.lt_def])
    have hlm : l < m := hu_mono (by simp [Fin.lt_def])
    have hs1 : planarSlope (evalPoints pts j) (evalPoints pts k) <
        planarSlope (evalPoints pts i) (evalPoints pts j) := by
      have h := hf.2 0 (by omega)
      simpa [(hu ⟨0, by omega⟩).symm, (hu ⟨1, by omega⟩).symm, (hu ⟨2, by omega⟩).symm] using h
    have hs2 : planarSlope (evalPoints pts k) (evalPoints pts l) <
        planarSlope (evalPoints pts j) (evalPoints pts k) := by
      have h := hf.2 1 (by omega)
      simpa [(hu ⟨1, by omega⟩).symm, (hu ⟨2, by omega⟩).symm, (hu ⟨3, by omega⟩).symm] using h
    have hs3 : planarSlope (evalPoints pts l) (evalPoints pts m) <
        planarSlope (evalPoints pts k) (evalPoints pts l) := by
      have h := hf.2 2 (by omega)
      simpa [(hu ⟨2, by omega⟩).symm, (hu ⟨3, by omega⟩).symm, (hu ⟨4, by omega⟩).symm] using h
    rw [← areaForm_neg_iff_planarSlope_lt (hmono hij) (hmono hjk), evalPoints_areaForm_eq] at hs1
    rw [← areaForm_neg_iff_planarSlope_lt (hmono hjk) (hmono hkl), evalPoints_areaForm_eq] at hs2
    rw [← areaForm_neg_iff_planarSlope_lt (hmono hkl) (hmono hlm), evalPoints_areaForm_eq] at hs3
    have h1 := Int.cast_lt_zero.mp hs1; have h2 := Int.cast_lt_zero.mp hs2
    have h3 := Int.cast_lt_zero.mp hs3
    rcases hno5 i j k l m with hord | hpos
    · rcases hord with (((h | h) | h) | h) <;> omega
    · rcases hpos with (h | h) | h <;> omega

private def evalIntIneq (ineq : IntIneq) (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (ineq.1 : ℝ) * q 0 + (ineq.2.1 : ℝ) * q 1 + (ineq.2.2 : ℝ)

private lemma evalIntIneq_lineIneq {pts : Fin 8 → IntPt} (sgn : ℤ) (i j : Fin 8)
    (q : EuclideanSpace ℝ (Fin 2)) :
    evalIntIneq (lineIneq pts sgn i j) q =
      (sgn : ℝ) * stdPlaneOrientation.areaForm (evalPoints pts j - evalPoints pts i)
        (q - evalPoints pts i) := by
  simp only [evalIntIneq, lineIneq, stdPlaneOrientation_areaForm_apply, PiLp.sub_apply,
    evalPoints, toRealPt, planarPoint_apply_zero, planarPoint_apply_one]
  push_cast; ring

private lemma lineIneq_pos_iff_above {pts : Fin 8 → IntPt} (hx : xSorted8 pts = true)
    {i j : Fin 8} (hij : i < j) {q : EuclideanSpace ℝ (Fin 2)} :
    0 < evalIntIneq (lineIneq pts 1 i j) q ↔
      StrictAboveLine (evalPoints pts i) (evalPoints pts j) q := by
  rw [evalIntIneq_lineIneq, Int.cast_one, one_mul,
    strictAboveLine_iff_areaForm_pos (evalPoints_fst_strictMono hx hij)]

private lemma lineIneq_neg_iff_below {pts : Fin 8 → IntPt} (hx : xSorted8 pts = true)
    {i j : Fin 8} (hij : i < j) {q : EuclideanSpace ℝ (Fin 2)} :
    0 < evalIntIneq (lineIneq pts (-1) i j) q ↔
      StrictBelowLine (evalPoints pts i) (evalPoints pts j) q := by
  rw [evalIntIneq_lineIneq, Int.cast_neg, Int.cast_one, neg_one_mul,
    strictBelowLine_iff_areaForm_neg (evalPoints_fst_strictMono hx hij)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma checkCert_sound {ineqs : List IntIneq} {target : IntIneq} {cert : FarkasCert}
    {q : EuclideanSpace ℝ (Fin 2)} (hc : checkCert ineqs target cert = true)
    (hineqs : ∀ ineq ∈ ineqs, 0 < evalIntIneq ineq q) :
    0 < evalIntIneq target q := by
  rcases cert with ⟨k, pairs⟩
  simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true] at hc
  rcases hc with ⟨⟨⟨⟨⟨hk_pos, hpairs_ok⟩, ⟨ppos, hppos_mem, hcpos⟩⟩, hA⟩, hB⟩, hC⟩
  have hfold : ∀ (ps : List (ℕ × ℤ)) (a0 b0 c0 : ℤ),
      ps.foldl (fun a ⟨idx, c⟩ ↦ a + (c : ℝ) * evalIntIneq (ineqs.getD idx (0, 0, 0)) q)
        ((a0 : ℝ) * q 0 + (b0 : ℝ) * q 1 + (c0 : ℝ)) =
        ((ps.foldl (fun acc ⟨idx, c⟩ ↦ acc + c * (ineqs.getD idx (0, 0, 0)).1) a0 : ℤ) : ℝ) *
            q 0 +
          ((ps.foldl (fun acc ⟨idx, c⟩ ↦ acc + c * (ineqs.getD idx (0, 0, 0)).2.1) b0 : ℤ) :
            ℝ) * q 1 +
          ((ps.foldl (fun acc ⟨idx, c⟩ ↦ acc + c * (ineqs.getD idx (0, 0, 0)).2.2) c0 : ℤ) :
            ℝ) := by
    intro ps; induction ps with
    | nil => intro a0 b0 c0; simp
    | cons hd tl ih =>
        intro a0 b0 c0; rcases hd with ⟨idx, c⟩
        simp only [List.foldl_cons]
        have heq : ((a0 : ℝ) * q 0 + (b0 : ℝ) * q 1 + (c0 : ℝ)) +
              (c : ℝ) * evalIntIneq (ineqs.getD idx (0, 0, 0)) q =
            ((a0 + c * (ineqs.getD idx (0, 0, 0)).1 : ℤ) : ℝ) * q 0 +
              ((b0 + c * (ineqs.getD idx (0, 0, 0)).2.1 : ℤ) : ℝ) * q 1 +
              ((c0 + c * (ineqs.getD idx (0, 0, 0)).2.2 : ℤ) : ℝ) := by
          simp only [evalIntIneq]; push_cast; ring
        rw [heq]; exact ih _ _ _
  have hfold_pos : ∀ (ps : List (ℕ × ℤ)) (init : ℝ),
      (∀ p ∈ ps, p.1 < ineqs.length ∧ 0 ≤ p.2) →
      (init = 0 ∧ ∃ p ∈ ps, 0 < p.2) →
      0 < ps.foldl (fun a ⟨idx, c⟩ ↦ a + (c : ℝ) * evalIntIneq (ineqs.getD idx (0, 0, 0)) q)
        init := by
    intro ps; induction ps with
    | nil => rintro init _ ⟨_, p, hp, _⟩; simp at hp
    | cons hd tl ih =>
        intro init hok ⟨h0, q_p, hp, hpc⟩; rcases hd with ⟨idx, c⟩
        simp only [List.foldl_cons]
        have hhd := hok (idx, c) (by simp)
        have hmem : ineqs.getD idx (0, 0, 0) ∈ ineqs := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hhd.1,
            Option.getD_some]
          exact List.getElem_mem hhd.1
        have hpos_val := hineqs _ hmem
        have htl_ok : ∀ p ∈ tl, p.1 < ineqs.length ∧ 0 ≤ p.2 := fun p hp ↦ hok p (by simp [hp])
        have hadd_pos : ∀ (ps' : List (ℕ × ℤ)) (x : ℝ), 0 < x →
            (∀ p ∈ ps', p.1 < ineqs.length ∧ 0 ≤ p.2) →
            0 < ps'.foldl (fun a ⟨idx', c'⟩ ↦
              a + (c' : ℝ) * evalIntIneq (ineqs.getD idx' (0, 0, 0)) q) x := by
          intro ps'; induction ps' with
          | nil => intro x hx _; simpa
          | cons hd' tl' ih' =>
              intro x hx hok'; rcases hd' with ⟨idx', c'⟩
              have hhd' := hok' (idx', c') (by simp)
              have hmem' : ineqs.getD idx' (0, 0, 0) ∈ ineqs := by
                simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hhd'.1,
                  Option.getD_some]
                exact List.getElem_mem hhd'.1
              have hnonneg : 0 ≤ (c' : ℝ) * evalIntIneq (ineqs.getD idx' (0, 0, 0)) q :=
                mul_nonneg (Int.cast_nonneg hhd'.2) (hineqs _ hmem').le
              exact ih' _ (add_pos_of_pos_of_nonneg hx hnonneg) (fun p hp ↦ hok' p (by simp [hp]))
        rw [h0]
        rcases List.mem_cons.mp hp with rfl | hptl
        · have hmul : 0 < (c : ℝ) * evalIntIneq (ineqs.getD idx (0, 0, 0)) q :=
            mul_pos (Int.cast_pos.mpr hpc) hpos_val
          rw [zero_add]
          exact hadd_pos tl _ hmul htl_ok
        · have hnonneg : 0 ≤ (c : ℝ) * evalIntIneq (ineqs.getD idx (0, 0, 0)) q :=
            mul_nonneg (Int.cast_nonneg hhd.2) hpos_val.le
          rcases lt_or_eq_of_le hnonneg with hgt | heq0
          · exact hadd_pos tl _ (by linarith) htl_ok
          · have hsum0 : 0 + (c : ℝ) * evalIntIneq (ineqs.getD idx (0, 0, 0)) q = 0 := by linarith
            rw [hsum0]; exact ih 0 htl_ok ⟨rfl, q_p, hptl, hpc⟩
  have hsum_pos := hfold_pos pairs 0 hpairs_ok ⟨rfl, ppos, hppos_mem, hcpos⟩
  have h000 : ((0 : ℤ) : ℝ) * q 0 + ((0 : ℤ) : ℝ) * q 1 + ((0 : ℤ) : ℝ) = 0 := by simp
  have hlin := hfold pairs 0 0 0
  rw [h000] at hlin; rw [hlin, hA, hB] at hsum_pos
  have hC_real : ((pairs.foldl (fun acc ⟨idx, c⟩ ↦
      acc + c * (ineqs.getD idx (0, 0, 0)).2.2) 0 : ℤ) : ℝ) ≤ (k : ℝ) * (target.2.2 : ℝ) := by
    have := Int.cast_le (R := ℝ).mpr hC
    simpa using this
  have hmul : 0 < (k : ℝ) * evalIntIneq target q := by
    simp only [evalIntIneq]; push_cast at hsum_pos ⊢; linarith
  exact (mul_pos_iff_of_pos_left (Int.cast_pos.mpr hk_pos)).mp hmul

private lemma slab_partition (pts : Fin 8 → IntPt)
    (q : EuclideanSpace ℝ (Fin 2)) (hne : ∀ i : Fin 8, q 0 ≠ evalPoints pts i 0) :
    ∃ s : Fin 9, ∀ ineq ∈ slabBase pts s, 0 < evalIntIneq ineq q := by
  have eval_neg : ∀ i : Fin 8, q 0 < evalPoints pts i 0 →
      0 < evalIntIneq (-1, 0, (pts i).1) q := fun i hlt ↦ by
    simp only [evalPoints, toRealPt, planarPoint_apply_zero] at hlt
    simp only [evalIntIneq, Int.cast_neg, Int.cast_one, Int.cast_zero, neg_one_mul, zero_mul,
      add_zero]; linarith
  have eval_pos : ∀ i : Fin 8, evalPoints pts i 0 < q 0 →
      0 < evalIntIneq (1, 0, -(pts i).1) q := fun i hlt ↦ by
    simp only [evalPoints, toRealPt, planarPoint_apply_zero] at hlt
    simp only [evalIntIneq, Int.cast_one, Int.cast_zero, Int.cast_neg, one_mul, zero_mul,
      add_zero]; linarith
  rcases lt_or_gt_of_ne (hne 0) with h0 | h0
  · refine ⟨0, fun ineq hi ↦ ?_⟩
    have hi' : ineq = (-1, 0, (pts 0).1) := by simpa [slabBase] using hi
    subst hi'; exact eval_neg 0 h0
  · rcases lt_or_gt_of_ne (hne 1) with h1 | h1
    · refine ⟨1, fun ineq hi ↦ ?_⟩; simp only [slabBase] at hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact eval_pos 0 h0
      · simp only [List.mem_singleton] at hi; subst hi; exact eval_neg 1 h1
    · rcases lt_or_gt_of_ne (hne 2) with h2 | h2
      · refine ⟨2, fun ineq hi ↦ ?_⟩; simp only [slabBase] at hi
        rcases List.mem_cons.mp hi with rfl | hi
        · exact eval_pos 1 h1
        · simp only [List.mem_singleton] at hi; subst hi; exact eval_neg 2 h2
      · rcases lt_or_gt_of_ne (hne 3) with h3 | h3
        · refine ⟨3, fun ineq hi ↦ ?_⟩; simp only [slabBase] at hi
          rcases List.mem_cons.mp hi with rfl | hi
          · exact eval_pos 2 h2
          · simp only [List.mem_singleton] at hi; subst hi; exact eval_neg 3 h3
        · rcases lt_or_gt_of_ne (hne 4) with h4 | h4
          · refine ⟨4, fun ineq hi ↦ ?_⟩; simp only [slabBase] at hi
            rcases List.mem_cons.mp hi with rfl | hi
            · exact eval_pos 3 h3
            · simp only [List.mem_singleton] at hi; subst hi; exact eval_neg 4 h4
          · rcases lt_or_gt_of_ne (hne 5) with h5 | h5
            · refine ⟨5, fun ineq hi ↦ ?_⟩; simp only [slabBase] at hi
              rcases List.mem_cons.mp hi with rfl | hi
              · exact eval_pos 4 h4
              · simp only [List.mem_singleton] at hi; subst hi; exact eval_neg 5 h5
            · rcases lt_or_gt_of_ne (hne 6) with h6 | h6
              · refine ⟨6, fun ineq hi ↦ ?_⟩; simp only [slabBase] at hi
                rcases List.mem_cons.mp hi with rfl | hi
                · exact eval_pos 5 h5
                · simp only [List.mem_singleton] at hi; subst hi; exact eval_neg 6 h6
              · rcases lt_or_gt_of_ne (hne 7) with h7 | h7
                · refine ⟨7, fun ineq hi ↦ ?_⟩; simp only [slabBase] at hi
                  rcases List.mem_cons.mp hi with rfl | hi
                  · exact eval_pos 6 h6
                  · simp only [List.mem_singleton] at hi; subst hi; exact eval_neg 7 h7
                · refine ⟨8, fun ineq hi ↦ ?_⟩
                  have hi' : ineq = (1, 0, -(pts 7).1) := by simpa [slabBase] using hi
                  subst hi'; exact eval_pos 7 h7

private lemma slabBase_bounds {pts : Fin 8 → IntPt} (hx : xSorted8 pts = true)
    (s : Fin 9) {q : EuclideanSpace ℝ (Fin 2)}
    (hs : ∀ ineq ∈ slabBase pts s, 0 < evalIntIneq ineq q) :
    (∀ i : Fin 8, i.1 < s.1 → evalPoints pts i 0 < q 0) ∧
      (∀ i : Fin 8, s.1 ≤ i.1 → q 0 < evalPoints pts i 0) := by
  have hmono := evalPoints_fst_strictMono hx
  by_cases h0 : s.1 = 0
  · have hq0 : q 0 < evalPoints pts 0 0 := by
      have hm := hs (-1, 0, (pts 0).1) (by simp [slabBase, h0])
      simp only [evalIntIneq, Int.cast_neg, Int.cast_one, Int.cast_zero, neg_one_mul, zero_mul,
        add_zero] at hm
      simp only [evalPoints, toRealPt, planarPoint_apply_zero]; linarith
    exact ⟨fun i hi ↦ by omega, fun i _ ↦ hq0.trans_le (hmono.monotone (Fin.zero_le i))⟩
  · by_cases h8 : s.1 = 8
    · have hq7 : evalPoints pts 7 0 < q 0 := by
        have hm := hs (1, 0, -(pts 7).1) (by simp [slabBase, h8])
        simp only [evalIntIneq, Int.cast_one, Int.cast_zero, Int.cast_neg, one_mul, zero_mul,
          add_zero] at hm
        simp only [evalPoints, toRealPt, planarPoint_apply_zero]; linarith
      exact ⟨fun i _ ↦ (hmono.monotone (Fin.le_last i)).trans_lt hq7, fun i hi ↦ by omega⟩
    · have hs_left : evalPoints pts ⟨s.1 - 1, by omega⟩ 0 < q 0 := by
        have hm := hs (1, 0, -(pts ⟨s.1 - 1, by omega⟩).1) (by simp [slabBase, h0, h8])
        simp only [evalIntIneq, Int.cast_one, Int.cast_zero, Int.cast_neg, one_mul, zero_mul,
          add_zero] at hm
        simp only [evalPoints, toRealPt, planarPoint_apply_zero]; linarith
      have hs_right : q 0 < evalPoints pts ⟨s.1, by omega⟩ 0 := by
        have hm := hs (-1, 0, (pts ⟨s.1, by omega⟩).1) (by simp [slabBase, h0, h8])
        simp only [evalIntIneq, Int.cast_neg, Int.cast_one, Int.cast_zero, neg_one_mul, zero_mul,
          add_zero] at hm
        simp only [evalPoints, toRealPt, planarPoint_apply_zero]; linarith
      exact ⟨fun i hi ↦ (hmono.monotone (show i ≤ ⟨s.1 - 1, by omega⟩ by
          change i.1 ≤ s.1 - 1; omega)).trans_lt hs_left,
        fun i hi ↦ hs_right.trans_le (hmono.monotone (show ⟨s.1, by omega⟩ ≤ i by
          change s.1 ≤ i.1; exact hi))⟩

private lemma hasCup4_of_cupLeaf {pts : Fin 8 → IntPt} (hx : xSorted8 pts = true)
    (s : Fin 9) {q : EuclideanSpace ℝ (Fin 2)}
    (hq_left : ∀ i : Fin 8, i.1 < s.1 → evalPoints pts i 0 < q 0)
    (hq_right : ∀ i : Fin 8, s.1 ≤ i.1 → q 0 < evalPoints pts i 0)
    {i j k : Fin 8} (hij : i < j) (hjk : j < k)
    (hdet : 0 < det3Int (pts i) (pts j) (pts k))
    (hconds : ∀ c ∈ cupConds s i j k, 0 < evalIntIneq (lineIneq pts c.1 c.2.1 c.2.2) q) :
    HasCup (insert q (pointsFinset pts : Set (EuclideanSpace ℝ (Fin 2)))) 4 := by
  have hmono := evalPoints_fst_strictMono hx
  have hs12 : planarSlope (evalPoints pts i) (evalPoints pts j) <
      planarSlope (evalPoints pts j) (evalPoints pts k) := by
    rw [← areaForm_pos_iff_planarSlope_lt (hmono hij) (hmono hjk), evalPoints_areaForm_eq]
    exact Int.cast_pos.mpr hdet
  have hmem_pt := fun u : Fin 8 ↦ Set.mem_insert_of_mem q (evalPoints_mem_pointsFinset pts u)
  have mk_cup : ∀ a b c d : EuclideanSpace ℝ (Fin 2),
      a ∈ insert q (pointsFinset pts : Set _) →
      b ∈ insert q (pointsFinset pts : Set _) →
      c ∈ insert q (pointsFinset pts : Set _) →
      d ∈ insert q (pointsFinset pts : Set _) →
      a 0 < b 0 → b 0 < c 0 → c 0 < d 0 →
      planarSlope a b < planarSlope b c → planarSlope b c < planarSlope c d →
      HasCup (insert q (pointsFinset pts : Set _)) 4 := by
    intro a b c d ha hb hc hd hab hbc hcd hs1 hs2
    refine hasCup_iff_exists_isCupSeq.mpr ⟨![a, b, c, d], fun z hz ↦ ?_,
      fun u v huv ↦ ?_, fun idx hidx ↦ ?_⟩
    · rcases hz with ⟨idx, rfl⟩; fin_cases idx <;> assumption
    · fin_cases u <;> fin_cases v <;>
        try (simp only [Fin.lt_def] at huv; exact absurd huv (by decide))
      exacts [hab, hab.trans hbc, (hab.trans hbc).trans hcd, hbc, hbc.trans hcd, hcd]
    · have hcase : idx = 0 ∨ idx = 1 := by omega
      rcases hcase with rfl | rfl <;> assumption
  by_cases hsi : s.1 ≤ i.1
  · have hq0 := hq_right i hsi
    have habove := (lineIneq_pos_iff_above hx hij).mp (hconds (1, i, j) (by simp [cupConds, hsi]))
    exact mk_cup q (evalPoints pts i) (evalPoints pts j) (evalPoints pts k)
      (Set.mem_insert q _) (hmem_pt i) (hmem_pt j) (hmem_pt k) hq0 (hmono hij) (hmono hjk)
      ((planarSlope_lt_iff_strictAboveLine_left hq0 (hmono hij)).mpr habove) hs12
  · by_cases hsj : s.1 ≤ j.1
    · have hiq := hq_left i (by omega); have hqj := hq_right j hsj
      have hbelow := (lineIneq_neg_iff_below hx hij).mp
        (hconds (-1, i, j) (by simp [cupConds, hsi, hsj]))
      have habove := (lineIneq_pos_iff_above hx hjk).mp
        (hconds (1, j, k) (by simp [cupConds, hsi, hsj]))
      exact mk_cup (evalPoints pts i) q (evalPoints pts j) (evalPoints pts k)
        (hmem_pt i) (Set.mem_insert q _) (hmem_pt j) (hmem_pt k) hiq hqj (hmono hjk)
        ((planarSlope_lt_iff_strictBelowLine_mid hiq hqj).mpr hbelow)
        ((planarSlope_lt_iff_strictAboveLine_left hqj (hmono hjk)).mpr habove)
    · by_cases hsk : s.1 ≤ k.1
      · have hjq := hq_left j (by omega); have hqk := hq_right k hsk
        have habove := (lineIneq_pos_iff_above hx hij).mp
          (hconds (1, i, j) (by simp [cupConds, hsi, hsj, hsk]))
        have hbelow := (lineIneq_neg_iff_below hx hjk).mp
          (hconds (-1, j, k) (by simp [cupConds, hsi, hsj, hsk]))
        exact mk_cup (evalPoints pts i) (evalPoints pts j) q (evalPoints pts k)
          (hmem_pt i) (hmem_pt j) (Set.mem_insert q _) (hmem_pt k) (hmono hij) hjq hqk
          ((planarSlope_lt_iff_strictAboveLine_right (hmono hij) hjq).mpr habove)
          ((planarSlope_lt_iff_strictBelowLine_mid hjq hqk).mpr hbelow)
      · have hkq := hq_left k (by omega)
        have habove := (lineIneq_pos_iff_above hx hjk).mp
          (hconds (1, j, k) (by simp [cupConds, hsi, hsj, hsk]))
        exact mk_cup (evalPoints pts i) (evalPoints pts j) (evalPoints pts k) q
          (hmem_pt i) (hmem_pt j) (hmem_pt k) (Set.mem_insert q _) (hmono hij) (hmono hjk) hkq
          hs12 ((planarSlope_lt_iff_strictAboveLine_right (hmono hjk) hkq).mpr habove)

private lemma strictBelowLine_iff_slope_gt_left {p r q : EuclideanSpace ℝ (Fin 2)}
    (hqr : q 0 < p 0) (hpr : p 0 < r 0) :
    StrictBelowLine p r q ↔ planarSlope p r < planarSlope q p := by
  have href := planarSlope_lt_iff_strictAboveLine_left (p := planarReflectY q)
    (q := planarReflectY p) (r := planarReflectY r)
  simp only [planarReflectY_apply_zero, planarSlope_planarReflectY, neg_lt_neg_iff] at href
  have heq : StrictAboveLine (planarReflectY p) (planarReflectY r) (planarReflectY q) ↔
      StrictBelowLine p r q := by
    rw [strictAboveLine_iff_areaForm_pos (by simpa using hpr),
      strictBelowLine_iff_areaForm_neg hpr]
    simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, planarReflectY_apply_zero,
      planarReflectY_apply_one]
    have hcalc : (r 0 - p 0) * (-q 1 - -p 1) - (-r 1 - -p 1) * (q 0 - p 0) =
        -((r 0 - p 0) * (q 1 - p 1) - (r 1 - p 1) * (q 0 - p 0)) := by ring
    rw [hcalc, neg_pos]
  exact heq.symm.trans (href hqr hpr).symm

private lemma strictAboveLine_iff_slope_gt_mid {p r q : EuclideanSpace ℝ (Fin 2)}
    (hpq : p 0 < q 0) (hqr : q 0 < r 0) :
    StrictAboveLine p r q ↔ planarSlope q r < planarSlope p q := by
  have href := planarSlope_lt_iff_strictBelowLine_mid (p := planarReflectY p)
    (q := planarReflectY q) (r := planarReflectY r)
  simp only [planarReflectY_apply_zero, planarSlope_planarReflectY, neg_lt_neg_iff] at href
  have heq : StrictBelowLine (planarReflectY p) (planarReflectY r) (planarReflectY q) ↔
      StrictAboveLine p r q := by
    rw [strictBelowLine_iff_areaForm_neg (by simpa using hpq.trans hqr),
      strictAboveLine_iff_areaForm_pos (hpq.trans hqr)]
    simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, planarReflectY_apply_zero,
      planarReflectY_apply_one]
    have hcalc : (r 0 - p 0) * (-q 1 - -p 1) - (-r 1 - -p 1) * (q 0 - p 0) =
        -((r 0 - p 0) * (q 1 - p 1) - (r 1 - p 1) * (q 0 - p 0)) := by ring
    rw [hcalc, neg_lt_zero]
  exact heq.symm.trans (href hpq hqr).symm

private lemma strictBelowLine_iff_slope_gt_right {p q r : EuclideanSpace ℝ (Fin 2)}
    (hpq : p 0 < q 0) (hqr : q 0 < r 0) :
    StrictBelowLine p q r ↔ planarSlope q r < planarSlope p q := by
  have href := planarSlope_lt_iff_strictAboveLine_right (p := planarReflectY p)
    (q := planarReflectY q) (r := planarReflectY r)
  simp only [planarReflectY_apply_zero, planarSlope_planarReflectY, neg_lt_neg_iff] at href
  have heq : StrictAboveLine (planarReflectY p) (planarReflectY q) (planarReflectY r) ↔
      StrictBelowLine p q r := by
    rw [strictAboveLine_iff_areaForm_pos (by simpa using hpq),
      strictBelowLine_iff_areaForm_neg hpq]
    simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, planarReflectY_apply_zero,
      planarReflectY_apply_one]
    have hcalc : (q 0 - p 0) * (-r 1 - -p 1) - (-q 1 - -p 1) * (r 0 - p 0) =
        -((q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)) := by ring
    rw [hcalc, neg_pos]
  exact heq.symm.trans (href hpq hqr).symm

private lemma hasCap5_of_capLeaf {pts : Fin 8 → IntPt} (hx : xSorted8 pts = true)
    (s : Fin 9) {q : EuclideanSpace ℝ (Fin 2)}
    (hq_left : ∀ i : Fin 8, i.1 < s.1 → evalPoints pts i 0 < q 0)
    (hq_right : ∀ i : Fin 8, s.1 ≤ i.1 → q 0 < evalPoints pts i 0)
    {i j k l : Fin 8} (hij : i < j) (hjk : j < k) (hkl : k < l)
    (hdet1 : det3Int (pts i) (pts j) (pts k) < 0)
    (hdet2 : det3Int (pts j) (pts k) (pts l) < 0)
    (hconds : ∀ c ∈ capConds s i j k l, 0 < evalIntIneq (lineIneq pts c.1 c.2.1 c.2.2) q) :
    HasCap (insert q (pointsFinset pts : Set (EuclideanSpace ℝ (Fin 2)))) 5 := by
  have hmono := evalPoints_fst_strictMono hx
  have hs12 : planarSlope (evalPoints pts j) (evalPoints pts k) <
      planarSlope (evalPoints pts i) (evalPoints pts j) := by
    rw [← areaForm_neg_iff_planarSlope_lt (hmono hij) (hmono hjk), evalPoints_areaForm_eq]
    exact Int.cast_lt_zero.mpr hdet1
  have hs23 : planarSlope (evalPoints pts k) (evalPoints pts l) <
      planarSlope (evalPoints pts j) (evalPoints pts k) := by
    rw [← areaForm_neg_iff_planarSlope_lt (hmono hjk) (hmono hkl), evalPoints_areaForm_eq]
    exact Int.cast_lt_zero.mpr hdet2
  have hmem_pt := fun u : Fin 8 ↦ Set.mem_insert_of_mem q (evalPoints_mem_pointsFinset pts u)
  have mk_cap : ∀ a b c d e : EuclideanSpace ℝ (Fin 2),
      a ∈ insert q (pointsFinset pts : Set _) →
      b ∈ insert q (pointsFinset pts : Set _) →
      c ∈ insert q (pointsFinset pts : Set _) →
      d ∈ insert q (pointsFinset pts : Set _) →
      e ∈ insert q (pointsFinset pts : Set _) →
      a 0 < b 0 → b 0 < c 0 → c 0 < d 0 → d 0 < e 0 →
      planarSlope b c < planarSlope a b → planarSlope c d < planarSlope b c →
      planarSlope d e < planarSlope c d →
      HasCap (insert q (pointsFinset pts : Set _)) 5 := by
    intro a b c d e ha hb hc hd he hab hbc hcd hde hs1 hs2 hs3
    refine hasCap_iff_exists_isCapSeq.mpr ⟨![a, b, c, d, e], fun z hz ↦ ?_,
      fun u v huv ↦ ?_, fun idx hidx ↦ ?_⟩
    · rcases hz with ⟨idx, rfl⟩; fin_cases idx <;> assumption
    · fin_cases u <;> fin_cases v <;>
        try (simp only [Fin.lt_def] at huv; exact absurd huv (by decide))
      exacts [hab, hab.trans hbc, (hab.trans hbc).trans hcd,
        ((hab.trans hbc).trans hcd).trans hde, hbc, hbc.trans hcd, (hbc.trans hcd).trans hde,
        hcd, hcd.trans hde, hde]
    · have hcase : idx = 0 ∨ idx = 1 ∨ idx = 2 := by omega
      rcases hcase with rfl | rfl | rfl <;> assumption
  by_cases hsi : s.1 ≤ i.1
  · have hq0 := hq_right i hsi
    have hbelow := (lineIneq_neg_iff_below hx hij).mp
      (hconds (-1, i, j) (by simp [capConds, hsi]))
    exact mk_cap q (evalPoints pts i) (evalPoints pts j) (evalPoints pts k) (evalPoints pts l)
      (Set.mem_insert q _) (hmem_pt i) (hmem_pt j) (hmem_pt k) (hmem_pt l)
      hq0 (hmono hij) (hmono hjk) (hmono hkl)
      ((strictBelowLine_iff_slope_gt_left hq0 (hmono hij)).mp hbelow) hs12 hs23
  · by_cases hsj : s.1 ≤ j.1
    · have hiq := hq_left i (by omega); have hqj := hq_right j hsj
      have habove := (lineIneq_pos_iff_above hx hij).mp
        (hconds (1, i, j) (by simp [capConds, hsi, hsj]))
      have hbelow := (lineIneq_neg_iff_below hx hjk).mp
        (hconds (-1, j, k) (by simp [capConds, hsi, hsj]))
      exact mk_cap (evalPoints pts i) q (evalPoints pts j) (evalPoints pts k) (evalPoints pts l)
        (hmem_pt i) (Set.mem_insert q _) (hmem_pt j) (hmem_pt k) (hmem_pt l)
        hiq hqj (hmono hjk) (hmono hkl)
        ((strictAboveLine_iff_slope_gt_mid hiq hqj).mp habove)
        ((strictBelowLine_iff_slope_gt_left hqj (hmono hjk)).mp hbelow) hs23
    · by_cases hsk : s.1 ≤ k.1
      · have hjq := hq_left j (by omega); have hqk := hq_right k hsk
        have hbelow1 := (lineIneq_neg_iff_below hx hij).mp
          (hconds (-1, i, j) (by simp [capConds, hsi, hsj, hsk]))
        have habove2 := (lineIneq_pos_iff_above hx hjk).mp
          (hconds (1, j, k) (by simp [capConds, hsi, hsj, hsk]))
        have hbelow3 := (lineIneq_neg_iff_below hx hkl).mp
          (hconds (-1, k, l) (by simp [capConds, hsi, hsj, hsk]))
        exact mk_cap (evalPoints pts i) (evalPoints pts j) q (evalPoints pts k) (evalPoints pts l)
          (hmem_pt i) (hmem_pt j) (Set.mem_insert q _) (hmem_pt k) (hmem_pt l)
          (hmono hij) hjq hqk (hmono hkl)
          ((strictBelowLine_iff_slope_gt_right (hmono hij) hjq).mp hbelow1)
          ((strictAboveLine_iff_slope_gt_mid hjq hqk).mp habove2)
          ((strictBelowLine_iff_slope_gt_left hqk (hmono hkl)).mp hbelow3)
      · by_cases hsl : s.1 ≤ l.1
        · have hkq := hq_left k (by omega); have hql := hq_right l hsl
          have hbelow1 := (lineIneq_neg_iff_below hx hjk).mp
            (hconds (-1, j, k) (by simp [capConds, hsi, hsj, hsk, hsl]))
          have habove2 := (lineIneq_pos_iff_above hx hkl).mp
            (hconds (1, k, l) (by simp [capConds, hsi, hsj, hsk, hsl]))
          exact mk_cap (evalPoints pts i) (evalPoints pts j) (evalPoints pts k) q
            (evalPoints pts l)
            (hmem_pt i) (hmem_pt j) (hmem_pt k) (Set.mem_insert q _) (hmem_pt l)
            (hmono hij) (hmono hjk) hkq hql hs12
            ((strictBelowLine_iff_slope_gt_right (hmono hjk) hkq).mp hbelow1)
            ((strictAboveLine_iff_slope_gt_mid hkq hql).mp habove2)
        · have hlq := hq_left l (by omega)
          have hbelow := (lineIneq_neg_iff_below hx hkl).mp
            (hconds (-1, k, l) (by simp [capConds, hsi, hsj, hsk, hsl]))
          exact mk_cap (evalPoints pts i) (evalPoints pts j) (evalPoints pts k)
            (evalPoints pts l) q
            (hmem_pt i) (hmem_pt j) (hmem_pt k) (hmem_pt l) (Set.mem_insert q _)
            (hmono hij) (hmono hjk) (hmono hkl) hlq hs12 hs23
            ((strictBelowLine_iff_slope_gt_right (hmono hkl) hlq).mp hbelow)

private lemma checkTree_sound {pts : Fin 8 → IntPt} (hx : xSorted8 pts = true) (s : Fin 9)
    {q : EuclideanSpace ℝ (Fin 2)}
    (hq_left : ∀ i : Fin 8, i.1 < s.1 → evalPoints pts i 0 < q 0)
    (hq_right : ∀ i : Fin 8, s.1 ≤ i.1 → q 0 < evalPoints pts i 0)
    (hgen : IsPlanarGeneric (insert q (pointsFinset pts : Set (EuclideanSpace ℝ (Fin 2))))) :
    ∀ (t : SlabTree8) (ineqs : List IntIneq),
      checkTree pts s ineqs t = true →
      (∀ ineq ∈ ineqs, 0 < evalIntIneq ineq q) →
      HasCup (insert q (pointsFinset pts : Set (EuclideanSpace ℝ (Fin 2)))) 4 ∨
        HasCap (insert q (pointsFinset pts : Set (EuclideanSpace ℝ (Fin 2)))) 5 := by
  intro t
  induction t with
  | node i j above below ihA ihB =>
      intro ineqs hchk hineqs
      simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨hij, hA⟩, hB⟩
      have hqi : q ≠ evalPoints pts i := fun heq ↦ by
        rcases Nat.lt_or_ge i.1 s.1 with hlt | hle
        · exact (hq_left i hlt).ne' (congrArg (fun p ↦ p 0) heq)
        · exact (hq_right i hle).ne (congrArg (fun p ↦ p 0) heq)
      have hqj : q ≠ evalPoints pts j := fun heq ↦ by
        rcases Nat.lt_or_ge j.1 s.1 with hlt | hle
        · exact (hq_left j hlt).ne' (congrArg (fun p ↦ p 0) heq)
        · exact (hq_right j hle).ne (congrArg (fun p ↦ p 0) heq)
      have hne : stdPlaneOrientation.areaForm (evalPoints pts j - evalPoints pts i)
          (q - evalPoints pts i) ≠ 0 :=
        hgen.areaForm_ne_zero (Set.mem_insert_of_mem _ (evalPoints_mem_pointsFinset pts i))
          (Set.mem_insert_of_mem _ (evalPoints_mem_pointsFinset pts j)) (Set.mem_insert q _)
          ((evalPoints_injective hx).ne hij.ne) hqi.symm hqj.symm
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · refine ihB (ineqs ++ [lineIneq pts (-1) i j]) hB fun ineq hi ↦ ?_
        rcases List.mem_append.mp hi with hi | hi
        · exact hineqs ineq hi
        · simp only [List.mem_singleton] at hi; subst hi
          rw [evalIntIneq_lineIneq, Int.cast_neg, Int.cast_one, neg_one_mul, neg_pos]
          exact hneg
      · refine ihA (ineqs ++ [lineIneq pts 1 i j]) hA fun ineq hi ↦ ?_
        rcases List.mem_append.mp hi with hi | hi
        · exact hineqs ineq hi
        · simp only [List.mem_singleton] at hi; subst hi
          rw [evalIntIneq_lineIneq, Int.cast_one, one_mul]
          exact hpos
  | cupLeaf i j k certs =>
      intro ineqs hchk hineqs
      simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
      rcases hchk with ⟨⟨⟨⟨hij, hjk⟩, hdet⟩, hlen⟩, hcerts⟩
      left
      refine hasCup4_of_cupLeaf hx s hq_left hq_right hij hjk hdet fun c hc ↦ ?_
      obtain ⟨idx, hidx_lt, rfl⟩ := List.getElem_of_mem hc
      have hzip_mem : ((cupConds s i j k)[idx], certs[idx]'(hlen ▸ hidx_lt)) ∈
          (cupConds s i j k).zip certs := by
        rw [List.mem_iff_getElem]; exact ⟨idx, by simp [hidx_lt, hlen], by simp⟩
      exact checkCert_sound (hcerts _ hzip_mem) hineqs
  | capLeaf i j k l certs =>
      intro ineqs hchk hineqs
      simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
      rcases hchk with ⟨⟨⟨⟨⟨⟨hij, hjk⟩, hkl⟩, hdet1⟩, hdet2⟩, hlen⟩, hcerts⟩
      right
      refine hasCap5_of_capLeaf hx s hq_left hq_right hij hjk hkl hdet1 hdet2 fun c hc ↦ ?_
      obtain ⟨idx, hidx_lt, rfl⟩ := List.getElem_of_mem hc
      have hzip_mem : ((capConds s i j k l)[idx], certs[idx]'(hlen ▸ hidx_lt)) ∈
          (capConds s i j k l).zip certs := by
        rw [List.mem_iff_getElem]; exact ⟨idx, by simp [hidx_lt, hlen], by simp⟩
      exact checkCert_sound (hcerts _ hzip_mem) hineqs

private lemma checkSat8_sound {pts : Fin 8 → IntPt} {trees : List SlabTree8}
    (h : checkSat8 pts trees = true) :
    IsCupCapSaturated 4 5 (pointsFinset pts) := by
  simp only [checkSat8, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, true_implies] at h
  rcases h with ⟨⟨⟨⟨hx, hnc⟩, hfree⟩, _⟩, htrees⟩
  rw [isCupCapSaturated_iff]
  refine ⟨isPlanarGeneric_of_check hx hnc, isCupCapFree_of_check hx hfree,
    fun q hqP hgen hqfree ↦ ?_⟩
  have hne : ∀ i : Fin 8, q 0 ≠ evalPoints pts i 0 := fun i h0 ↦ by
    have himem := evalPoints_mem_pointsFinset pts i
    exact hqP ((hgen.2 (Set.mem_insert q _) (Set.mem_insert_of_mem _ himem) h0) ▸ himem)
  obtain ⟨s, hs⟩ := slab_partition pts q hne
  obtain ⟨hq_left, hq_right⟩ := slabBase_bounds hx s hs
  have hres := checkTree_sound hx s hq_left hq_right hgen
    (trees.getD s.1 (.cupLeaf 0 1 2 [])) (slabBase pts s) (htrees s) hs
  rw [isCupCapFree_iff] at hqfree
  exact hres.elim hqfree.1 hqfree.2

private lemma checkEventOrder_sound {pts : Fin 8 → IntPt} (evs : List (ℕ × ℕ × ℕ × ℕ))
    (h : checkEventOrder pts evs = true) :
    ∀ a b, (ha : a < evs.length) → (hb : b < evs.length) → a < b →
      ((eventX pts evs[a]).1 : ℝ) / ((eventX pts evs[a]).2 : ℝ) <
        ((eventX pts evs[b]).1 : ℝ) / ((eventX pts evs[b]).2 : ℝ) := by
  induction evs with
  | nil => intro a b ha; simp at ha
  | cons e₁ rest ih =>
      cases rest with
      | nil => intro a b ha hb hab; simp at ha hb; omega
      | cons e₂ tl =>
          intro a b ha hb hab
          simp only [checkEventOrder, Bool.and_eq_true, decide_eq_true_eq] at h
          rcases h with ⟨⟨⟨hd1, hd2⟩, hnd⟩, hrest⟩
          have h12 : ((eventX pts e₁).1 : ℝ) / ((eventX pts e₁).2 : ℝ) <
              ((eventX pts e₂).1 : ℝ) / ((eventX pts e₂).2 : ℝ) := by
            rw [div_lt_div_iff₀ (Int.cast_pos.mpr hd1) (Int.cast_pos.mpr hd2)]
            exact_mod_cast hnd
          rcases a with _ | a'
          · rcases b with _ | b'
            · omega
            · rcases b' with _ | b''
              · exact h12
              · exact h12.trans (ih hrest 0 (b'' + 1) (by simp) (by simpa using hb) (by omega))
          · rcases b with _ | b'
            · omega
            · exact ih hrest a' b' (by simpa using ha) (by simpa using hb) (by omega)

private lemma intersection_fst_eq_eventX {pts : Fin 8 → IntPt} (hx : xSorted8 pts = true)
    {i₁ j₁ i₂ j₂ : Fin 8} (hij1 : i₁ < j₁) (hij2 : i₂ < j₂)
    {z : EuclideanSpace ℝ (Fin 2)}
    (hz1 : z ∈ line[ℝ, evalPoints pts i₁, evalPoints pts j₁])
    (hz2 : z ∈ line[ℝ, evalPoints pts i₂, evalPoints pts j₂])
    (hd0 : (eventX pts (i₁.1, j₁.1, i₂.1, j₂.1)).2 > 0) :
    z 0 = ((eventX pts (i₁.1, j₁.1, i₂.1, j₂.1)).1 : ℝ) /
      ((eventX pts (i₁.1, j₁.1, i₂.1, j₂.1)).2 : ℝ) := by
  have hmono := evalPoints_fst_strictMono hx
  have hp1 := mem_spannedLine_iff_of_ne (hmono hij1).ne |>.mp hz1
  have hp2 := mem_spannedLine_iff_of_ne (hmono hij2).ne |>.mp hz2
  simp only [planarSlope_def, evalPoints, toRealPt, planarPoint_apply_zero,
    planarPoint_apply_one] at hp1 hp2
  have hi1 : i₁.1 < 8 := i₁.2
  have h8 : i₁.1 ≠ 8 := by omega
  let dx1 : ℤ := (pts j₁).1 - (pts i₁).1; let dy1 : ℤ := (pts j₁).2 - (pts i₁).2
  let c1 : ℤ := dy1 * (pts i₁).1 - dx1 * (pts i₁).2
  let dx2 : ℤ := (pts j₂).1 - (pts i₂).1; let dy2 : ℤ := (pts j₂).2 - (pts i₂).2
  let c2 : ℤ := dy2 * (pts i₂).1 - dx2 * (pts i₂).2
  let den : ℤ := dy1 * (-dx2) - dy2 * (-dx1)
  let num : ℤ := c1 * (-dx2) - c2 * (-dx1)
  have hdx1 : (dx1 : ℝ) ≠ 0 := by
    simpa [dx1, evalPoints, toRealPt] using sub_ne_zero.mpr (hmono hij1).ne'
  have hdx2 : (dx2 : ℝ) ≠ 0 := by
    simpa [dx2, evalPoints, toRealPt] using sub_ne_zero.mpr (hmono hij2).ne'
  have hlin1 : (dy1 : ℝ) * z 0 + ((-dx1 : ℤ) : ℝ) * z 1 = (c1 : ℝ) := by
    have hp1' : z 1 - ((pts i₁).2 : ℝ) = ((dy1 : ℝ) / (dx1 : ℝ)) * (z 0 - ((pts i₁).1 : ℝ)) := by
      have := congrArg (· - ((pts i₁).2 : ℝ)) hp1; simpa [dx1, dy1] using this
    have hmul := congrArg (· * (dx1 : ℝ)) hp1'
    have hdiv : ((dy1 : ℝ) / (dx1 : ℝ)) * (z 0 - ((pts i₁).1 : ℝ)) * (dx1 : ℝ) =
        (dy1 : ℝ) * (z 0 - ((pts i₁).1 : ℝ)) := by field_simp [hdx1]
    rw [hdiv] at hmul
    simp only [c1]; push_cast; linarith
  have hlin2 : (dy2 : ℝ) * z 0 + ((-dx2 : ℤ) : ℝ) * z 1 = (c2 : ℝ) := by
    have hp2' : z 1 - ((pts i₂).2 : ℝ) = ((dy2 : ℝ) / (dx2 : ℝ)) * (z 0 - ((pts i₂).1 : ℝ)) := by
      have := congrArg (· - ((pts i₂).2 : ℝ)) hp2; simpa [dx2, dy2] using this
    have hmul := congrArg (· * (dx2 : ℝ)) hp2'
    have hdiv : ((dy2 : ℝ) / (dx2 : ℝ)) * (z 0 - ((pts i₂).1 : ℝ)) * (dx2 : ℝ) =
        (dy2 : ℝ) * (z 0 - ((pts i₂).1 : ℝ)) := by field_simp [hdx2]
    rw [hdiv] at hmul
    simp only [c2]; push_cast; linarith
  have hden_mul : z 0 * (den : ℝ) = (num : ℝ) := by
    have h1 := congrArg (· * ((-dx2 : ℤ) : ℝ)) hlin1
    have h2 := congrArg (· * ((-dx1 : ℤ) : ℝ)) hlin2
    have hid : z 0 * (den : ℝ) =
        ((dy1 : ℝ) * z 0 + ((-dx1 : ℤ) : ℝ) * z 1) * ((-dx2 : ℤ) : ℝ) -
        ((dy2 : ℝ) * z 0 + ((-dx2 : ℤ) : ℝ) * z 1) * ((-dx1 : ℤ) : ℝ) := by
      simp only [den]; push_cast; ring
    rw [hid, h1, h2]
    simp only [num]; push_cast; ring
  have hden_ne : (den : ℝ) ≠ 0 := by
    simp only [eventX, h8, ↓reduceDIte, Fin.ofNat_eq_cast, Fin.cast_val_eq_self] at hd0
    split_ifs at hd0 with hpos
    · exact Int.cast_ne_zero.mpr hpos.ne'
    · intro h0_real
      have h0_int : den = 0 := Int.cast_eq_zero.mp h0_real
      change 0 < -den at hd0
      rw [h0_int, neg_zero] at hd0
      exact lt_irrefl 0 hd0
  have hz0 : z 0 = (num : ℝ) / (den : ℝ) := eq_div_of_mul_eq hden_ne hden_mul
  simp only [eventX, h8, ↓reduceDIte, Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
  by_cases hpos : 0 < den
  · have hpair : (if 0 < den then (num, den) else (-num, -den)) = (num, den) :=
      ite_eq_left_iff.mpr fun h ↦ absurd hpos h
    change z 0 = ((if 0 < den then (num, den) else (-num, -den)).1 : ℝ) /
      ((if 0 < den then (num, den) else (-num, -den)).2 : ℝ)
    rw [hpair]; exact hz0
  · have hpair : (if 0 < den then (num, den) else (-num, -den)) = (-num, -den) :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hpos
    change z 0 = ((if 0 < den then (num, den) else (-num, -den)).1 : ℝ) /
      ((if 0 < den then (num, den) else (-num, -den)).2 : ℝ)
    rw [hpair]; push_cast; rw [neg_div_neg_eq]; exact hz0

private lemma checkVeryGenericEvents_sound {pts : Fin 8 → IntPt} (evs : List (ℕ × ℕ × ℕ × ℕ))
    (hx : xSorted8 pts = true) (hnc : noCollinear3 pts = true)
    (hvg : checkVeryGenericEvents pts evs = true) :
    IsVeryGeneric (pointsFinset pts : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hgen := isPlanarGeneric_of_check hx hnc
  have hinj := evalPoints_injective hx
  have hmono := evalPoints_fst_strictMono hx
  simp only [checkVeryGenericEvents, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    true_implies, List.any_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, not_and] at hvg
  rcases hvg with ⟨⟨hord, hpts_cov⟩, hinter_cov⟩
  have hinter_cov' : ∀ i₁ j₁ i₂ j₂ : Fin 8, i₁ < j₁ → i₂ < j₂ →
      (i₁.1 < i₂.1 ∨ (i₁.1 = i₂.1 ∧ j₁.1 < j₂.1)) →
      i₁ ≠ i₂ → i₁ ≠ j₂ → j₁ ≠ i₂ → j₁ ≠ j₂ →
      ∃ ev ∈ evs, isInterEvent i₁ j₁ i₂ j₂ ev = true := by
    intro i₁ j₁ i₂ j₂ hij1 hij2 hlt hd1 hd2 hd3 hd4
    rcases hinter_cov i₁ j₁ i₂ j₂ with hneg | hfound
    · exact absurd hd4 (hneg ⟨⟨⟨⟨⟨hij1, hij2⟩, hlt⟩, hd1⟩, hd2⟩, hd3⟩)
    · exact hfound
  have hstrict := checkEventOrder_sound evs hord
  have hevs_pos : ∀ e ∈ evs, 0 < (eventX pts e).2 := fun e he ↦ by
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem he
    have hlen : 2 ≤ evs.length := by
      rcases hpts_cov 0 with ⟨e0, he0, h0⟩; rcases hpts_cov 1 with ⟨e1, he1, h1⟩
      have hne : e0 ≠ e1 := fun heq ↦ by
        subst heq; simp only [isPtEvent, Bool.and_eq_true, decide_eq_true_eq] at h0 h1; omega
      rcases List.getElem_of_mem he0 with ⟨i0, hi0, rfl⟩
      rcases List.getElem_of_mem he1 with ⟨i1, hi1, rfl⟩
      by_contra hlt2
      have : i0 = i1 := by omega
      subst this; exact hne rfl
    have hchk : ∀ (l : List (ℕ × ℕ × ℕ × ℕ)), checkEventOrder pts l = true → 2 ≤ l.length →
        ∀ a, (ha : a < l.length) → 0 < (eventX pts l[a]).2 := fun l ↦ by
      induction l with
      | nil => intro _ hl; simp at hl
      | cons a₁ tl ih =>
          cases tl with
          | nil => intro _ hl; simp at hl
          | cons a₂ tl' =>
              intro hc _ idx' hidx'
              simp only [checkEventOrder, Bool.and_eq_true, decide_eq_true_eq] at hc
              rcases hc with ⟨⟨⟨hd1, hd2⟩, _⟩, hrest⟩
              rcases idx' with _ | idx''
              · exact hd1
              · cases tl' with
                | nil =>
                    have h0 : idx'' = 0 := by simp at hidx'; omega
                    subst h0; exact hd2
                | cons a₃ tl'' => exact ih hrest (by simp) idx'' (by simpa using hidx')
    exact hchk evs hord hlen idx hidx
  have hev_inj : ∀ a b : ℕ, (ha : a < evs.length) → (hb : b < evs.length) →
      ((eventX pts (evs[a]'ha)).1 : ℝ) / ((eventX pts (evs[a]'ha)).2 : ℝ) =
        ((eventX pts (evs[b]'hb)).1 : ℝ) / ((eventX pts (evs[b]'hb)).2 : ℝ) →
        a = b := fun a b ha hb heq ↦ by
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact absurd heq (hstrict a b ha hb hlt).ne
    · rfl
    · exact absurd heq.symm (hstrict b a hb ha hgt).ne
  have hmem_to_idx : ∀ z ∈ (pointsFinset pts : Set (EuclideanSpace ℝ (Fin 2))) ∪
      spannedLineIntersections (pointsFinset pts : Set (EuclideanSpace ℝ (Fin 2))),
      (∃ k : Fin 8, z = evalPoints pts k ∧ ∃ idx : ℕ, ∃ hidx : idx < evs.length,
        isPtEvent k (evs[idx]'hidx) = true ∧
        z 0 = ((eventX pts (evs[idx]'hidx)).1 : ℝ) /
          ((eventX pts (evs[idx]'hidx)).2 : ℝ)) ∨
      (∃ i₁ j₁ i₂ j₂ : Fin 8, i₁ < j₁ ∧ i₂ < j₂ ∧
        (i₁.1 < i₂.1 ∨ (i₁.1 = i₂.1 ∧ j₁.1 < j₂.1)) ∧
        i₁ ≠ i₂ ∧ i₁ ≠ j₂ ∧ j₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧
        z ∈ line[ℝ, evalPoints pts i₁, evalPoints pts j₁] ∧
        z ∈ line[ℝ, evalPoints pts i₂, evalPoints pts j₂] ∧
        ∃ idx : ℕ, ∃ hidx : idx < evs.length, isInterEvent i₁ j₁ i₂ j₂ (evs[idx]'hidx) = true ∧
        z 0 = ((eventX pts (evs[idx]'hidx)).1 : ℝ) /
          ((eventX pts (evs[idx]'hidx)).2 : ℝ)) := by
    intro z hz
    rcases hz with hz | hz
    · simp only [pointsFinset, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.mem_range] at hz
      rcases hz with ⟨k, rfl⟩
      rcases hpts_cov k with ⟨ev, hev, hpk⟩
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hev
      left; refine ⟨k, rfl, idx, hidx, hpk, ?_⟩
      simp only [isPtEvent, Bool.and_eq_true, decide_eq_true_eq] at hpk
      simp only [eventX, hpk.1, ↓reduceDIte, hpk.2, Fin.ofNat_eq_cast, Fin.cast_val_eq_self,
        evalPoints, toRealPt, planarPoint_apply_zero, Int.cast_one, div_one]
    · rw [spannedLineIntersections_def] at hz
      rcases hz with ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, p₄, hp₄, hne12, hne34, hline, hz1, hz2⟩
      simp only [pointsFinset, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.mem_range] at hp₁ hp₂ hp₃ hp₄
      rcases hp₁ with ⟨a, rfl⟩; rcases hp₂ with ⟨b, rfl⟩
      rcases hp₃ with ⟨c, rfl⟩; rcases hp₄ with ⟨d, rfl⟩
      have hab : a ≠ b := fun h ↦ hne12 (congrArg _ h)
      have hcd : c ≠ d := fun h ↦ hne34 (congrArg _ h)
      have norm_pair : ∀ u v : Fin 8, u ≠ v → ∃ u' v' : Fin 8, u' < v' ∧
          line[ℝ, evalPoints pts u, evalPoints pts v] =
            line[ℝ, evalPoints pts u', evalPoints pts v'] := fun u v huv ↦
        (lt_or_gt_of_ne huv).elim (fun h ↦ ⟨u, v, h, rfl⟩)
          (fun h ↦ ⟨v, u, h, by rw [Set.pair_comm]⟩)
      obtain ⟨i₁, j₁, hij1, heqL1⟩ := norm_pair a b hab
      obtain ⟨i₂, j₂, hij2, heqL2⟩ := norm_pair c d hcd
      rw [heqL1] at hz1 hline; rw [heqL2] at hz2 hline
      have hL_diff : (i₁, j₁) ≠ (i₂, j₂) :=
        fun h ↦ by rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩; exact hline rfl
      have hcol : ∀ x y w : Fin 8, x ≠ y → x ≠ w → y ≠ w →
          z ∈ line[ℝ, evalPoints pts x, evalPoints pts y] →
          z ∈ line[ℝ, evalPoints pts x, evalPoints pts w] → z = evalPoints pts x := by
        intro x y w hxy hxw hyw hx1 hx2
        by_contra hzx
        have hslope1 := mem_spannedLine_iff_of_ne (hgen.fst_ne (evalPoints_mem_pointsFinset pts x)
          (evalPoints_mem_pointsFinset pts y) (hinj.ne hxy)) |>.mp hx1
        have hslope2 := mem_spannedLine_iff_of_ne (hgen.fst_ne (evalPoints_mem_pointsFinset pts x)
          (evalPoints_mem_pointsFinset pts w) (hinj.ne hxw)) |>.mp hx2
        have hx0 : z 0 ≠ evalPoints pts x 0 := fun heq0 ↦
          hzx (ext_fin_two.mpr ⟨heq0, by simp [hslope1, heq0]⟩)
        have hsl : planarSlope (evalPoints pts x) (evalPoints pts y) =
            planarSlope (evalPoints pts x) (evalPoints pts w) :=
          mul_right_cancel₀ (sub_ne_zero.mpr hx0) (by linarith)
        have hdx1 : evalPoints pts y 0 - evalPoints pts x 0 ≠ 0 :=
          sub_ne_zero.mpr (hgen.fst_ne (evalPoints_mem_pointsFinset pts x)
            (evalPoints_mem_pointsFinset pts y) (hinj.ne hxy)).symm
        have hdx2 : evalPoints pts w 0 - evalPoints pts x 0 ≠ 0 :=
          sub_ne_zero.mpr (hgen.fst_ne (evalPoints_mem_pointsFinset pts x)
            (evalPoints_mem_pointsFinset pts w) (hinj.ne hxw)).symm
        rw [planarSlope_def, planarSlope_def] at hsl
        have hdet0 : stdPlaneOrientation.areaForm (evalPoints pts y - evalPoints pts x)
            (evalPoints pts w - evalPoints pts x) = 0 := by
          rw [stdPlaneOrientation_areaForm_apply]; simp only [PiLp.sub_apply]
          field_simp [hdx1, hdx2] at hsl; linarith
        exact hgen.areaForm_ne_zero (evalPoints_mem_pointsFinset pts x)
          (evalPoints_mem_pointsFinset pts y) (evalPoints_mem_pointsFinset pts w)
          (hinj.ne hxy) (hinj.ne hxw) (hinj.ne hyw) hdet0
      by_cases hdisj : i₁ ≠ i₂ ∧ i₁ ≠ j₂ ∧ j₁ ≠ i₂ ∧ j₁ ≠ j₂
      · have handle : ∀ u₁ v₁ u₂ v₂ : Fin 8, u₁ < v₁ → u₂ < v₂ →
            (u₁.1 < u₂.1 ∨ (u₁.1 = u₂.1 ∧ v₁.1 < v₂.1)) →
            u₁ ≠ u₂ → u₁ ≠ v₂ → v₁ ≠ u₂ → v₁ ≠ v₂ →
            z ∈ line[ℝ, evalPoints pts u₁, evalPoints pts v₁] →
            z ∈ line[ℝ, evalPoints pts u₂, evalPoints pts v₂] →
            ∃ u₁' v₁' u₂' v₂' : Fin 8, u₁' < v₁' ∧ u₂' < v₂' ∧
              (u₁'.1 < u₂'.1 ∨ (u₁'.1 = u₂'.1 ∧ v₁'.1 < v₂'.1)) ∧
              u₁' ≠ u₂' ∧ u₁' ≠ v₂' ∧ v₁' ≠ u₂' ∧ v₁' ≠ v₂' ∧
              z ∈ line[ℝ, evalPoints pts u₁', evalPoints pts v₁'] ∧
              z ∈ line[ℝ, evalPoints pts u₂', evalPoints pts v₂'] ∧
              ∃ idx : ℕ, ∃ hidx : idx < evs.length,
                isInterEvent u₁' v₁' u₂' v₂' (evs[idx]'hidx) = true ∧
                z 0 = ((eventX pts (evs[idx]'hidx)).1 : ℝ) /
                  ((eventX pts (evs[idx]'hidx)).2 : ℝ) := by
          intro u₁ v₁ u₂ v₂ huv1 huv2 hlt hd1 hd2 hd3 hd4 hzA hzB
          rcases hinter_cov' u₁ v₁ u₂ v₂ huv1 huv2 hlt hd1 hd2 hd3 hd4 with ⟨ev, hev, heqev⟩
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hev
          have heqev' := heqev
          simp only [isInterEvent, Bool.and_eq_true, decide_eq_true_eq] at heqev'
          have hev_eq : evs[idx] = (u₁.1, v₁.1, u₂.1, v₂.1) := by
            rcases heqev' with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
            exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
          have hz_eq := intersection_fst_eq_eventX hx huv1 huv2 hzA hzB
            (hev_eq ▸ hevs_pos _ (List.getElem_mem hidx))
          refine ⟨u₁, v₁, u₂, v₂, huv1, huv2, hlt, hd1, hd2, hd3, hd4, hzA, hzB, idx, hidx,
            heqev, by rw [hev_eq]; exact hz_eq⟩
        have hlex : (i₁.1 < i₂.1 ∨ (i₁.1 = i₂.1 ∧ j₁.1 < j₂.1)) ∨
            (i₂.1 < i₁.1 ∨ (i₂.1 = i₁.1 ∧ j₂.1 < j₁.1)) := by
          rcases lt_trichotomy i₁.1 i₂.1 with hi | hi | hi
          · exact Or.inl (Or.inl hi)
          · rcases lt_trichotomy j₁.1 j₂.1 with hj | hj | hj
            · exact Or.inl (Or.inr ⟨hi, hj⟩)
            · exfalso; exact hL_diff (Prod.ext (Fin.ext hi) (Fin.ext hj))
            · exact Or.inr (Or.inr ⟨hi.symm, hj⟩)
          · exact Or.inr (Or.inl hi)
        rcases hlex with hlt | hgt
        · exact Or.inr (handle i₁ j₁ i₂ j₂ hij1 hij2 hlt hdisj.1 hdisj.2.1 hdisj.2.2.1
            hdisj.2.2.2 hz1 hz2)
        · exact Or.inr (handle i₂ j₂ i₁ j₁ hij2 hij1 hgt hdisj.1.symm hdisj.2.2.1.symm
            hdisj.2.1.symm hdisj.2.2.2.symm hz2 hz1)
      · have hs : i₁ = i₂ ∨ i₁ = j₂ ∨ j₁ = i₂ ∨ j₁ = j₂ := by tauto
        have hk : ∃ k : Fin 8, z = evalPoints pts k := by
          rcases hs with rfl | rfl | rfl | rfl
          · exact ⟨i₁, hcol i₁ j₁ j₂ hij1.ne hij2.ne (fun h ↦ hL_diff (by subst h; rfl)) hz1 hz2⟩
          · exact ⟨i₁, hcol i₁ j₁ i₂ hij1.ne hij2.ne' (by omega) hz1
              (by rw [Set.pair_comm]; exact hz2)⟩
          · exact ⟨j₁, hcol j₁ i₁ j₂ hij1.ne' hij2.ne (by omega)
              (by rw [Set.pair_comm]; exact hz1) hz2⟩
          · exact ⟨j₁, hcol j₁ i₁ i₂ hij1.ne' hij2.ne' (fun h ↦ hL_diff (by subst h; rfl))
              (by rw [Set.pair_comm]; exact hz1) (by rw [Set.pair_comm]; exact hz2)⟩
        obtain ⟨k, rfl⟩ := hk
        rcases hpts_cov k with ⟨ev, hev, hpk⟩
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hev
        left; refine ⟨k, rfl, idx, hidx, hpk, ?_⟩
        simp only [isPtEvent, Bool.and_eq_true, decide_eq_true_eq] at hpk
        simp only [eventX, hpk.1, ↓reduceDIte, hpk.2, Fin.ofNat_eq_cast, Fin.cast_val_eq_self,
          evalPoints, toRealPt, planarPoint_apply_zero, Int.cast_one, div_one]
  rw [isVeryGeneric_iff]
  refine ⟨hgen.1, fun z₁ hz₁ z₂ hz₂ hx_eq ↦ ?_⟩
  rcases hmem_to_idx z₁ hz₁ with ⟨k₁, rfl, idx₁, hidx1, hpk1, hx1⟩ |
    ⟨i₁, j₁, i₂, j₂, hij1, hij2, _, _, _, _, _, hz1a, hz1b, idx₁, hidx1, hiv1, hx1⟩ <;>
  rcases hmem_to_idx z₂ hz₂ with ⟨k₂, rfl, idx₂, hidx2, hpk2, hx2⟩ |
    ⟨a₁, b₁, a₂, b₂, hab1, hab2, _, _, _, _, _, hz2a, hz2b, idx₂, hidx2, hiv2, hx2⟩
  · have heq := hev_inj idx₁ idx₂ hidx1 hidx2 (by linarith)
    subst heq; simp only [isPtEvent, Bool.and_eq_true, decide_eq_true_eq] at hpk1 hpk2
    have hk : k₁ = k₂ := Fin.ext (by omega); subst hk; rfl
  · have heq := hev_inj idx₁ idx₂ hidx1 hidx2 (by linarith)
    subst heq
    simp only [isPtEvent, isInterEvent, Bool.and_eq_true, decide_eq_true_eq] at hpk1 hiv2
    omega
  · have heq := hev_inj idx₁ idx₂ hidx1 hidx2 (by linarith)
    subst heq
    simp only [isPtEvent, isInterEvent, Bool.and_eq_true, decide_eq_true_eq] at hpk2 hiv1
    omega
  · have heq := hev_inj idx₁ idx₂ hidx1 hidx2 (by linarith)
    subst heq
    simp only [isInterEvent, Bool.and_eq_true, decide_eq_true_eq] at hiv1 hiv2
    have hi1 : i₁ = a₁ := Fin.ext (by omega); have hj1 : j₁ = b₁ := Fin.ext (by omega)
    subst hi1 hj1
    have h1 := mem_spannedLine_iff_of_ne (hmono hij1).ne |>.mp hz1a
    have h2 := mem_spannedLine_iff_of_ne (hmono hij1).ne |>.mp hz2a
    dsimp only at hx_eq
    rw [hx_eq] at h1
    exact ext_fin_two.mpr ⟨hx_eq, h1.trans h2.symm⟩

end Helpers

/-! ### Explicit 8-Point Configurations and Decision-Tree Certificates -/

private def eightPointCoords : Fin 8 → IntPt
  | 0 => (-60, 40) | 1 => (-40, 20) | 2 => (-20, 16) | 3 => (0, 10)
  | 4 => (5, -50)  | 5 => (15, -40) | 6 => (25, -40) | 7 => (125, -230)

private def vgEightPointCoords : Fin 8 → IntPt
  | 0 => (-59, 40) | 1 => (-40, 20) | 2 => (-20, 16) | 3 => (0, 10)
  | 4 => (5, -50)  | 5 => (15, -40) | 6 => (25, -40) | 7 => (125, -230)

/-- The explicit 8-point $(4, 5)$-cup–cap-saturated set from `main.tex:564` and `8points.py`:
`{(-60,40), (-40,20), (-20,16), (0,10), (5,-50), (15,-40), (25,-40), (125,-230)}`. -/
noncomputable def eightPointSet : Finset (EuclideanSpace ℝ (Fin 2)) :=
  pointsFinset eightPointCoords

/-- The shifted 8-point variant with `(-60, 40)` replaced by `(-59, 40)`, which is both
$(4, 5)$-cup–cap-saturated and very generic (`IsVeryGeneric`). -/
noncomputable def veryGenericEightPointSet : Finset (EuclideanSpace ℝ (Fin 2)) :=
  pointsFinset vgEightPointCoords

private def eightPointTrees : List SlabTree8 := [
  .node 0 1
    (.cupLeaf 0 1 2 [(1, [(1, 1)])])
    (.capLeaf 0 1 5 7 [(1, [(1, 1)])]),
  .node 1 5
    (.cupLeaf 1 5 6 [(1, [(2, 1)])])
    (.node 1 2
      (.node 0 1
        (.capLeaf 0 1 5 7 [(1, [(4, 1)]), (1, [(2, 1)])])
        (.cupLeaf 0 1 2 [(1, [(4, 1)]), (1, [(3, 1)])]))
      (.capLeaf 1 2 3 4 [(1, [(3, 1)])])),
  .node 2 5
    (.cupLeaf 2 5 6 [(1, [(2, 1)])])
    (.node 1 2
      (.capLeaf 1 2 5 7 [(1, [(3, 1)]), (1, [(2, 1)])])
      (.node 0 1
        (.cupLeaf 0 1 2 [(1, [(4, 1)]), (1, [(3, 1)])])
        (.node 1 5
          (.capLeaf 0 1 5 7 [(1, [(4, 1)]), (1, [(5, 1)]), (7, [(1, 98), (2, 22)])])
          (.node 4 5
            (.node 0 4
              (.cupLeaf 1 5 6 [(1, [(5, 1)]), (13, [(1, 180), (7, 2)])])
              (.cupLeaf 0 4 5 [(1, [(7, 1)]), (1, [(6, 1)])]))
            (.capLeaf 4 5 6 7 [(1, [(6, 1)])]))))),
  .node 3 6
    (.cupLeaf 3 6 7 [(1, [(2, 1)])])
    (.node 4 5
      (.node 2 4
        (.node 2 5
          (.node 1 2
            (.cupLeaf 0 1 2 [(1, [(6, 1)])])
            (.node 2 3
              (.capLeaf 1 2 3 4 [(1, [(6, 1)]), (1, [(7, 1)]), (5, [(1, 250), (2, 1)])])
              (.node 0 2
                (.cupLeaf 0 2 3 [(1, [(8, 1)]), (1, [(7, 1)])])
                (.node 5 7
                  (.cupLeaf 0 1 3 [(7, [(1, 84), (5, 4)]), (248, [(8, 325), (9, 28)])])
                  (.capLeaf 0 2 5 7 [(1, [(8, 1)]), (1, [(5, 1)]), (1, [(9, 1)])])))))
          (.cupLeaf 2 5 6 [(1, [(5, 1)]), (5, [(1, 132), (4, 2)])]))
        (.cupLeaf 2 4 5 [(1, [(4, 1)]), (1, [(3, 1)])]))
      (.capLeaf 4 5 6 7 [(1, [(3, 1)])])),
  .node 2 3
    (.cupLeaf 0 2 3 [(1, [(2, 1)])])
    (.node 3 4
      (.capLeaf 1 2 3 4 [(1, [(2, 1)]), (1, [(3, 1)])])
      (.node 1 5
        (.cupLeaf 3 4 5 [(1, [(3, 1)]), (11, [(1, 230), (4, 2)])])
        (.node 1 4
          (.cupLeaf 3 4 5 [(1, [(3, 1)]), (9, [(1, 230), (5, 2)])])
          (.node 0 4
            (.cupLeaf 1 4 5 [(1, [(5, 1)]), (13, [(1, 310), (6, 2)])])
            (.node 4 5
              (.cupLeaf 0 4 5 [(1, [(6, 1)]), (1, [(7, 1)])])
              (.capLeaf 4 5 6 7 [(1, [(7, 1)])])))))),
  .node 2 3
    (.cupLeaf 0 2 3 [(1, [(2, 1)])])
    (.node 3 5
      (.capLeaf 1 2 3 5 [(1, [(2, 1)]), (1, [(3, 1)])])
      (.node 5 6
        (.cupLeaf 3 5 6 [(1, [(3, 1)]), (1, [(4, 1)])])
        (.node 3 4
          (.node 0 4
            (.node 4 5
              (.capLeaf 4 5 6 7 [(1, [(7, 1)]), (1, [(4, 1)])])
              (.cupLeaf 0 4 5 [(1, [(6, 1)]), (1, [(7, 1)])]))
            (.cupLeaf 3 4 5 [(1, [(5, 1)]), (13, [(0, 310), (6, 2)])]))
          (.capLeaf 1 2 3 4 [(1, [(5, 1)])])))),
  .node 4 5
    (.cupLeaf 0 4 5 [(1, [(2, 1)])])
    (.node 3 5
      (.node 5 6
        (.node 6 7
          (.node 3 6
            (.capLeaf 1 2 3 6 [(1, [(1, 26), (2, 2)]), (1, [(6, 1)])])
            (.cupLeaf 3 6 7 [(1, [(6, 1)]), (1, [(5, 1)])]))
          (.capLeaf 4 5 6 7 [(1, [(2, 1)]), (1, [(4, 1)]), (1, [(5, 1)])]))
        (.cupLeaf 3 5 6 [(1, [(3, 1)]), (1, [(4, 1)])]))
      (.capLeaf 1 2 3 5 [(1, [(3, 1)])])),
  .node 5 6
    (.cupLeaf 0 1 6 [(2, [(0, 120), (2, 13)])])
    (.node 6 7
      (.capLeaf 4 5 6 7 [(1, [(2, 1)]), (1, [(3, 1)])])
      (.node 3 5
        (.node 5 7
          (.node 3 6
            (.cupLeaf 3 6 7 [(1, [(6, 1)]), (1, [(3, 1)])])
            (.capLeaf 1 2 3 6 [(1, [(6, 1)])]))
          (.cupLeaf 3 5 7 [(1, [(4, 1)]), (1, [(5, 1)])]))
        (.capLeaf 1 2 3 5 [(1, [(4, 1)])]))),
  .node 5 7
    (.cupLeaf 3 5 7 [(1, [(1, 1)])])
    (.capLeaf 0 1 5 7 [(1, [(1, 1)])])
]

private def vgEightPointTrees : List SlabTree8 := [
  .node 0 1
    (.cupLeaf 0 1 2 [(1, [(1, 1)])])
    (.capLeaf 0 1 5 7 [(1, [(1, 1)])]),
  .node 1 5
    (.cupLeaf 1 5 6 [(1, [(2, 1)])])
    (.node 1 2
      (.node 0 1
        (.capLeaf 0 1 5 7 [(1, [(4, 1)]), (1, [(2, 1)])])
        (.cupLeaf 0 1 2 [(1, [(4, 1)]), (1, [(3, 1)])]))
      (.capLeaf 1 2 3 4 [(1, [(3, 1)])])),
  .node 2 5
    (.cupLeaf 2 5 6 [(1, [(2, 1)])])
    (.node 1 2
      (.capLeaf 1 2 5 7 [(1, [(3, 1)]), (1, [(2, 1)])])
      (.node 0 1
        (.cupLeaf 0 1 2 [(1, [(4, 1)]), (1, [(3, 1)])])
        (.node 1 5
          (.capLeaf 0 1 5 7 [(1, [(4, 1)]), (1, [(5, 1)]), (7, [(1, 98), (2, 22)])])
          (.node 4 5
            (.node 0 4
              (.cupLeaf 1 5 6 [(1, [(5, 1)]), (32, [(1, 450), (7, 5)])])
              (.cupLeaf 0 4 5 [(1, [(7, 1)]), (1, [(6, 1)])]))
            (.capLeaf 4 5 6 7 [(1, [(6, 1)])]))))),
  .node 3 6
    (.cupLeaf 3 6 7 [(1, [(2, 1)])])
    (.node 4 5
      (.node 2 4
        (.node 2 5
          (.node 1 2
            (.cupLeaf 0 1 2 [(1, [(6, 1)])])
            (.node 2 3
              (.capLeaf 1 2 3 4 [(1, [(6, 1)]), (1, [(7, 1)]), (5, [(1, 250), (2, 1)])])
              (.node 0 2
                (.cupLeaf 0 2 3 [(1, [(8, 1)]), (1, [(7, 1)])])
                (.node 5 7
                  (.cupLeaf 0 1 3 [(35, [(1, 364), (5, 19)]), (477, [(8, 650), (9, 57)])])
                  (.capLeaf 0 2 5 7 [(1, [(8, 1)]), (1, [(5, 1)]), (1, [(9, 1)])])))))
          (.cupLeaf 2 5 6 [(1, [(5, 1)]), (5, [(1, 132), (4, 2)])]))
        (.cupLeaf 2 4 5 [(1, [(4, 1)]), (1, [(3, 1)])]))
      (.capLeaf 4 5 6 7 [(1, [(3, 1)])])),
  .node 2 3
    (.cupLeaf 0 2 3 [(1, [(2, 1)])])
    (.node 3 4
      (.capLeaf 1 2 3 4 [(1, [(2, 1)]), (1, [(3, 1)])])
      (.node 1 5
        (.cupLeaf 3 4 5 [(1, [(3, 1)]), (11, [(1, 230), (4, 2)])])
        (.node 1 4
          (.cupLeaf 3 4 5 [(1, [(3, 1)]), (9, [(1, 230), (5, 2)])])
          (.node 0 4
            (.cupLeaf 1 4 5 [(1, [(5, 1)]), (32, [(1, 770), (6, 5)])])
            (.node 4 5
              (.cupLeaf 0 4 5 [(1, [(6, 1)]), (1, [(7, 1)])])
              (.capLeaf 4 5 6 7 [(1, [(7, 1)])])))))),
  .node 2 3
    (.cupLeaf 0 2 3 [(1, [(2, 1)])])
    (.node 3 5
      (.capLeaf 1 2 3 5 [(1, [(2, 1)]), (1, [(3, 1)])])
      (.node 5 6
        (.cupLeaf 3 5 6 [(1, [(3, 1)]), (1, [(4, 1)])])
        (.node 3 4
          (.node 0 4
            (.node 4 5
              (.capLeaf 4 5 6 7 [(1, [(7, 1)]), (1, [(4, 1)])])
              (.cupLeaf 0 4 5 [(1, [(6, 1)]), (1, [(7, 1)])]))
            (.cupLeaf 3 4 5 [(1, [(5, 1)]), (32, [(0, 770), (6, 5)])]))
          (.capLeaf 1 2 3 4 [(1, [(5, 1)])])))),
  .node 4 5
    (.cupLeaf 0 4 5 [(1, [(2, 1)])])
    (.node 3 5
      (.node 5 6
        (.node 6 7
          (.node 3 6
            (.capLeaf 1 2 3 6 [(1, [(1, 26), (2, 2)]), (1, [(6, 1)])])
            (.cupLeaf 3 6 7 [(1, [(6, 1)]), (1, [(5, 1)])]))
          (.capLeaf 4 5 6 7 [(1, [(2, 1)]), (1, [(4, 1)]), (1, [(5, 1)])]))
        (.cupLeaf 3 5 6 [(1, [(3, 1)]), (1, [(4, 1)])]))
      (.capLeaf 1 2 3 5 [(1, [(3, 1)])])),
  .node 5 6
    (.cupLeaf 0 1 6 [(2, [(0, 120), (2, 13)])])
    (.node 6 7
      (.capLeaf 4 5 6 7 [(1, [(2, 1)]), (1, [(3, 1)])])
      (.node 3 5
        (.node 5 7
          (.node 3 6
            (.cupLeaf 3 6 7 [(1, [(6, 1)]), (1, [(3, 1)])])
            (.capLeaf 1 2 3 6 [(1, [(6, 1)])]))
          (.cupLeaf 3 5 7 [(1, [(4, 1)]), (1, [(5, 1)])]))
        (.capLeaf 1 2 3 5 [(1, [(4, 1)])]))),
  .node 5 7
    (.cupLeaf 3 5 7 [(1, [(1, 1)])])
    (.capLeaf 0 1 5 7 [(1, [(1, 1)])])
]

private def vgEvents : List (ℕ × ℕ × ℕ × ℕ) := [
  (0, 4, 2, 6), (0, 7, 2, 6), (2, 6, 4, 7), (1, 7, 2, 6), (1, 4, 2, 6), (2, 4, 3, 6),
  (0, 2, 1, 6), (2, 4, 3, 7), (0, 3, 1, 6), (0, 4, 1, 5), (0, 7, 1, 5), (2, 4, 6, 7),
  (8, 0, 0, 0), (0, 3, 1, 5), (0, 2, 1, 5), (0, 7, 1, 6), (0, 4, 1, 6), (0, 6, 1, 5),
  (0, 3, 4, 7), (0, 2, 4, 7), (0, 3, 1, 7), (0, 3, 1, 4), (0, 2, 1, 7), (0, 2, 1, 4),
  (0, 7, 2, 3), (0, 6, 4, 7), (0, 4, 2, 3), (0, 7, 1, 3), (0, 7, 1, 2), (1, 5, 4, 7),
  (0, 4, 1, 3), (0, 1, 4, 7), (0, 4, 1, 2), (0, 5, 4, 7), (1, 6, 4, 7), (2, 3, 4, 7),
  (0, 5, 1, 6), (0, 6, 1, 7), (0, 5, 2, 3), (1, 6, 2, 3), (0, 6, 1, 4), (0, 1, 2, 3),
  (1, 5, 2, 3), (1, 3, 4, 7), (1, 2, 4, 7), (1, 7, 2, 3), (1, 4, 2, 3), (0, 5, 1, 3),
  (0, 5, 1, 2), (0, 6, 2, 3), (8, 1, 0, 0), (0, 5, 1, 4), (0, 5, 1, 7), (0, 6, 1, 2),
  (0, 6, 1, 3), (0, 3, 2, 6), (2, 4, 5, 7), (0, 3, 2, 5), (0, 3, 2, 7), (0, 3, 2, 4),
  (8, 2, 0, 0), (0, 3, 5, 7), (1, 3, 2, 4), (1, 3, 2, 7), (1, 3, 2, 5), (1, 3, 2, 6),
  (0, 2, 1, 3), (1, 2, 5, 7), (2, 3, 5, 7), (1, 3, 5, 7), (0, 2, 5, 7), (0, 6, 2, 4),
  (1, 6, 2, 4), (2, 6, 5, 7), (0, 1, 2, 4), (1, 5, 2, 4), (0, 5, 2, 4), (0, 3, 1, 2),
  (0, 7, 5, 6), (1, 2, 6, 7), (0, 6, 2, 7), (0, 4, 5, 6), (0, 3, 6, 7), (4, 7, 5, 6),
  (2, 3, 6, 7), (1, 3, 6, 7), (1, 4, 5, 6), (1, 6, 2, 7), (1, 2, 3, 7), (1, 2, 3, 6),
  (1, 2, 3, 5), (1, 7, 5, 6), (1, 2, 3, 4), (8, 3, 0, 0), (3, 4, 6, 7), (0, 6, 2, 5),
  (0, 2, 3, 4), (2, 4, 5, 6), (1, 6, 2, 5), (3, 5, 6, 7), (2, 6, 3, 4), (0, 2, 3, 5),
  (3, 4, 5, 7), (0, 6, 3, 4), (1, 6, 3, 4), (2, 5, 3, 4), (0, 6, 5, 7), (2, 7, 3, 4),
  (0, 1, 3, 4), (0, 2, 6, 7), (0, 7, 4, 6), (1, 5, 3, 4), (0, 5, 3, 4), (1, 7, 2, 4),
  (0, 7, 4, 5), (1, 6, 5, 7), (3, 4, 5, 6), (0, 2, 3, 6), (1, 7, 3, 4), (0, 2, 3, 7),
  (8, 4, 0, 0), (0, 7, 3, 4), (1, 7, 4, 5), (1, 7, 4, 6), (0, 1, 2, 7), (0, 7, 2, 4),
  (2, 6, 3, 5), (1, 5, 2, 7), (0, 5, 2, 7), (0, 6, 3, 5), (0, 1, 2, 5), (1, 6, 3, 5),
  (0, 1, 5, 7), (2, 7, 5, 6), (2, 7, 4, 5), (0, 1, 3, 5), (8, 5, 0, 0), (2, 7, 4, 6),
  (0, 1, 4, 5), (3, 5, 4, 6), (0, 1, 5, 6), (2, 7, 3, 5), (4, 6, 5, 7), (2, 5, 4, 6),
  (1, 5, 4, 6), (0, 5, 4, 6), (0, 1, 4, 6), (1, 6, 4, 5), (0, 6, 4, 5), (2, 6, 4, 5),
  (4, 5, 6, 7), (3, 6, 4, 5), (0, 4, 1, 7), (3, 7, 4, 5), (8, 6, 0, 0), (3, 7, 4, 6),
  (3, 7, 5, 6), (1, 6, 3, 7), (0, 6, 3, 7), (0, 4, 3, 5), (1, 7, 3, 5), (2, 6, 3, 7),
  (3, 5, 4, 7), (1, 4, 3, 5), (0, 7, 3, 5), (0, 1, 3, 6), (0, 1, 6, 7), (0, 2, 4, 5),
  (0, 5, 3, 6), (1, 5, 3, 6), (0, 1, 3, 7), (0, 5, 6, 7), (1, 5, 6, 7), (0, 5, 3, 7),
  (1, 5, 3, 7), (0, 3, 4, 5), (0, 7, 1, 4), (2, 3, 4, 5), (0, 2, 4, 6), (1, 3, 4, 5),
  (1, 2, 4, 5), (0, 3, 4, 6), (2, 5, 3, 6), (2, 4, 3, 5), (0, 1, 2, 6), (0, 2, 5, 6),
  (2, 3, 4, 6), (2, 5, 6, 7), (2, 5, 3, 7), (1, 3, 4, 6), (0, 4, 2, 7), (3, 6, 5, 7),
  (0, 4, 3, 6), (0, 4, 5, 7), (0, 5, 2, 6), (2, 7, 3, 6), (1, 2, 4, 6), (1, 5, 2, 6),
  (0, 3, 5, 6), (0, 4, 6, 7), (0, 4, 3, 7), (1, 7, 3, 6), (3, 6, 4, 7), (0, 7, 3, 6),
  (1, 4, 3, 6), (8, 7, 0, 0), (0, 4, 2, 5), (1, 4, 3, 7), (1, 4, 6, 7), (1, 4, 5, 7),
  (2, 3, 5, 6), (1, 4, 2, 7), (1, 3, 5, 6), (0, 7, 2, 5), (1, 2, 5, 6), (2, 5, 4, 7),
  (1, 7, 2, 5), (1, 4, 2, 5)
]

/-! ### Verified Theorems for `eightPointSet` and `veryGenericEightPointSet` -/

/-- `eightPointSet` has cardinality `8`. -/
theorem eightPointSet_card : eightPointSet.card = 8 :=
  pointsFinset_card (by decide)

/-- `eightPointSet` is planar generic. -/
theorem isPlanarGeneric_eightPointSet :
    IsPlanarGeneric (eightPointSet : Set (EuclideanSpace ℝ (Fin 2))) :=
  isPlanarGeneric_of_check (by decide) (by decide)

/-- `eightPointSet` is $(4, 5)$-cup–cap-free. -/
theorem isCupCapFree_eightPointSet :
    IsCupCapFree (eightPointSet : Set (EuclideanSpace ℝ (Fin 2))) 4 5 :=
  isCupCapFree_of_check (by decide) (by decide)

/-- `eightPointSet` is $(4, 5)$-cup–cap-saturated (`main.tex:564`, `8points.py`). -/
theorem isCupCapSaturated_eightPointSet :
    IsCupCapSaturated 4 5 eightPointSet :=
  checkSat8_sound (trees := eightPointTrees) (by decide)

/-- `veryGenericEightPointSet` has cardinality `8`. -/
theorem veryGenericEightPointSet_card : veryGenericEightPointSet.card = 8 :=
  pointsFinset_card (by decide)

/-- `veryGenericEightPointSet` is planar generic. -/
theorem isPlanarGeneric_veryGenericEightPointSet :
    IsPlanarGeneric (veryGenericEightPointSet : Set (EuclideanSpace ℝ (Fin 2))) :=
  isPlanarGeneric_of_check (by decide) (by decide)

/-- `veryGenericEightPointSet` is very generic (`IsVeryGeneric`). -/
theorem isVeryGeneric_veryGenericEightPointSet :
    IsVeryGeneric (veryGenericEightPointSet : Set (EuclideanSpace ℝ (Fin 2))) :=
  checkVeryGenericEvents_sound vgEvents (by decide) (by decide) (by decide)

/-- `veryGenericEightPointSet` is $(4, 5)$-cup–cap-free. -/
theorem isCupCapFree_veryGenericEightPointSet :
    IsCupCapFree (veryGenericEightPointSet : Set (EuclideanSpace ℝ (Fin 2))) 4 5 :=
  isCupCapFree_of_check (by decide) (by decide)

/-- `veryGenericEightPointSet` is $(4, 5)$-cup–cap-saturated. -/
theorem isCupCapSaturated_veryGenericEightPointSet :
    IsCupCapSaturated 4 5 veryGenericEightPointSet :=
  checkSat8_sound (trees := vgEightPointTrees) (by decide)

end Papers.arxiv_2312_01223
