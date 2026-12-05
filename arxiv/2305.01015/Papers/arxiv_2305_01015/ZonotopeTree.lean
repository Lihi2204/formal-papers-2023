module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Gupta, Marc van Kreveld, Othon
   Michail, Andreas Padalkin, "Collision Detection for Modular Robots -- it is easy to cause
   collisions and hard to avoid them", arXiv:2305.01015, https://arxiv.org/abs/2305.01015.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01015.Model
public import Papers.arxiv_2305_01015.LineDir
public import Papers.arxiv_2305_01015.AugAVL
public import Papers.arxiv_2305_01015.ZonotopeBase
public import Papers.arxiv_2305_01015.ZonotopeQuery
public import Papers.arxiv_2305_01015.ContinuousReduction
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Continuous Colliding Schedule on Trees (`arXiv:2305.01015`, Theorem 2, Bullets 1 & 2)

This module formalizes the dynamic-zonotope tree DFS algorithm of `arXiv:2305.01015`, Section 3.1:

* `representsVecs_size_le_n`, `representsVecs_size_le_couplingSizeLe`,
  `representsVecs_size_le_axisAligned`: `AugAVL` size bounds along simple paths in the general,
  bounded-coupling-size, and axis-aligned regimes;
* `updateVecInTree` / `updateForEdge`: `O(log |t|)` step-counted path-vector updates;
* `treeCollidingScheduleAlg`: tree DFS from every root `v` maintaining `AugAVL` path-vector trees
  and calling `testZonotopeCollision`, proving Theorem 2 bullets 1 and 2 (`O(n² log² n)` general,
  `O_B(n²)` under `CouplingSizeLe B`, and `O(n²)` under `CouplingAxisAligned`).
-/

namespace Papers.arxiv_2305_01015

public section

/-! ### `AugAVL` size bounds along simple paths -/

private theorem exists_coupling_of_mem_represents {k : ℕ} {t : AugAVL} {vecs : Fin k → GridPos}
    (hrep : RepresentsVecs t vecs) {d : LineDir} (hd : d ∈ t.toList.map Prod.fst) :
    ∃ (c : Fin k) (hc : vecs c ≠ (0, 0)), (dirOfVec (vecs c) hc).2.1 = d := by
  rcases hrep with ⟨hv, hp, hlk⟩
  rw [List.mem_map] at hd
  rcases hd with ⟨e, he, rfl⟩
  have hpos : 0 < e.2.1 + e.2.2 := hp e he
  have heq : AugAVL.lookup e.1 t = (e.2.1, e.2.2) := lookup_eq_of_mem_toList hv.1 he
  rcases hlk e.1 with ⟨hp_sum, hn_sum⟩
  rw [heq] at hp_sum hn_sum
  by_cases h1 : 0 < e.2.1
  · rw [hp_sum] at h1
    rcases Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt h1) with ⟨c, _, hc⟩
    by_cases hne : vecs c ≠ (0, 0)
    · rw [dite_eq_left_of_eq_true (eq_true hne)] at hc
      dsimp only at hc
      split_ifs at hc with hcond
      · exact ⟨c, hne, hcond.2⟩
      · exact absurd rfl hc
    · rw [dite_eq_right_of_eq_false (eq_false hne)] at hc; exact absurd rfl hc
  · have h2 : 0 < e.2.2 := by omega
    rw [hn_sum] at h2
    rcases Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt h2) with ⟨c, _, hc⟩
    by_cases hne : vecs c ≠ (0, 0)
    · rw [dite_eq_left_of_eq_true (eq_true hne)] at hc
      dsimp only at hc
      split_ifs at hc with hcond
      · exact ⟨c, hne, hcond.2⟩
      · exact absurd rfl hc
    · rw [dite_eq_right_of_eq_false (eq_false hne)] at hc; exact absurd rfl hc

/-- General tree-size bound: any `AugAVL` representing coupling vectors of a simple path has size
at most `S.n`. -/
theorem representsVecs_size_le_n {S : Shape} (ops : OpSystem S)
    {u v : Fin S.n} {p : S.adj.Walk u v} (hp : p.IsPath)
    {t : AugAVL} (hrep : RepresentsVecs t (fun c => ops.walkCouplingDelta c p)) :
    t.size ≤ S.n := by
  let vecs := fun c => ops.walkCouplingDelta c p
  have hlen : t.size = (t.toList.map Prod.fst).toFinset.card := by
    rw [← AugAVL.length_toList_eq_size hrep.1.2.1, ← List.length_map Prod.fst,
      List.toFinset_card_of_nodup (ordered_keys_nodup hrep.1.1)]
  let active : Finset (Fin ops.numCouplings) := Finset.univ.filter (fun c => vecs c ≠ (0, 0))
  let dirMap : Fin ops.numCouplings → Option LineDir := fun c =>
    if h : vecs c ≠ (0, 0) then some (dirOfVec (vecs c) h).2.1 else none
  have hsub : (t.toList.map Prod.fst).toFinset.image some ⊆ active.image dirMap := by
    intro o ho
    rcases Finset.mem_image.mp ho with ⟨d, hd, rfl⟩
    rcases exists_coupling_of_mem_represents hrep (List.mem_toFinset.mp hd) with ⟨c, hc, hcd⟩
    refine Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩, ?_⟩
    dsimp only [dirMap, vecs]
    rw [dite_eq_left_of_eq_true (eq_true hc), hcd]
  have hcard1 : t.size ≤ active.card := by
    calc t.size
        = ((t.toList.map Prod.fst).toFinset.image some).card := by
          rw [hlen, Finset.card_image_of_injective _ (Option.some_injective LineDir)]
      _ ≤ (active.image dirMap).card := Finset.card_le_card hsub
      _ ≤ active.card := Finset.card_image_le
  have hcard2 : active.card ≤ ∑ c : Fin ops.numCouplings, l1Norm (ops.walkCouplingDelta c p) := by
    calc active.card
        = ∑ _c ∈ active, 1 := by simp
      _ ≤ ∑ c ∈ active, l1Norm (ops.walkCouplingDelta c p) := Finset.sum_le_sum fun c hc => by
          have hne : ops.walkCouplingDelta c p ≠ (0, 0) := (Finset.mem_filter.mp hc).2
          rw [l1Norm_eq]
          by_contra hlt
          apply hne
          ext <;> omega
      _ ≤ ∑ c : Fin ops.numCouplings, l1Norm (ops.walkCouplingDelta c p) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hsum := sum_l1Norm_walkCouplingDelta_le_length ops p
  have hplen := isPath_length_le_n_sub_one hp
  omega

/-- Constant-coupling-size tree bound: under `CouplingSizeLe B`, any `AugAVL` representing
coupling vectors of a simple path has size at most `(2 * B + 1) * (B + 1)`. -/
theorem representsVecs_size_le_couplingSizeLe {S : Shape} {ops : OpSystem S} {B : ℕ}
    (hB : ops.CouplingSizeLe B) {u v : Fin S.n} {p : S.adj.Walk u v} (hp : p.IsPath)
    {t : AugAVL} (hrep : RepresentsVecs t (fun c => ops.walkCouplingDelta c p)) :
    t.size ≤ (2 * B + 1) * (B + 1) := by
  have hlen : t.size = (t.toList.map Prod.fst).toFinset.card := by
    rw [← AugAVL.length_toList_eq_size hrep.1.2.1, ← List.length_map Prod.fst,
      List.toFinset_card_of_nodup (ordered_keys_nodup hrep.1.1)]
  let box : Finset (ℤ × ℤ) := Finset.Icc (-(B : ℤ)) (B : ℤ) ×ˢ Finset.Icc (0 : ℤ) (B : ℤ)
  have hsub : (t.toList.map Prod.fst).toFinset.image LineDir.toVec ⊆ box := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨d, hd, rfl⟩
    rcases exists_coupling_of_mem_represents hrep (List.mem_toFinset.mp hd) with ⟨c, hc, hcd⟩
    have hnorm := l1Norm_walkCouplingDelta_le_B hB c hp
    have hrec := dirOfVec_reconstruct (ops.walkCouplingDelta c p) hc
    have hmp := dirOfVec_mult_pos (ops.walkCouplingDelta c p) hc
    dsimp only at hrec
    rw [hcd] at hrec
    have hrec1 : (if (dirOfVec (ops.walkCouplingDelta c p) hc).1 = true then
          ((dirOfVec (ops.walkCouplingDelta c p) hc).2.2 : ℤ)
        else -((dirOfVec (ops.walkCouplingDelta c p) hc).2.2 : ℤ)) * d.dx =
        (ops.walkCouplingDelta c p).1 := congrArg Prod.fst hrec
    have hrec2 : (if (dirOfVec (ops.walkCouplingDelta c p) hc).1 = true then
          ((dirOfVec (ops.walkCouplingDelta c p) hc).2.2 : ℤ)
        else -((dirOfVec (ops.walkCouplingDelta c p) hc).2.2 : ℤ)) * d.dy =
        (ops.walkCouplingDelta c p).2 := congrArg Prod.snd hrec
    have hdx_le : d.dx.natAbs ≤ B := by
      have hx : ((ops.walkCouplingDelta c p).1).natAbs =
          (dirOfVec (ops.walkCouplingDelta c p) hc).2.2 * d.dx.natAbs := by
        rw [← hrec1]
        cases (dirOfVec (ops.walkCouplingDelta c p) hc).1 <;>
          simp [Int.natAbs_mul, Int.natAbs_neg]
      have h1 : d.dx.natAbs ≤ (dirOfVec (ops.walkCouplingDelta c p) hc).2.2 * d.dx.natAbs :=
        Nat.le_mul_of_pos_left _ hmp
      rw [l1Norm_eq] at hnorm
      omega
    have hdy_le : d.dy.natAbs ≤ B := by
      have hy : ((ops.walkCouplingDelta c p).2).natAbs =
          (dirOfVec (ops.walkCouplingDelta c p) hc).2.2 * d.dy.natAbs := by
        rw [← hrec2]
        cases (dirOfVec (ops.walkCouplingDelta c p) hc).1 <;>
          simp [Int.natAbs_mul, Int.natAbs_neg]
      have h1 : d.dy.natAbs ≤ (dirOfVec (ops.walkCouplingDelta c p) hc).2.2 * d.dy.natAbs :=
        Nat.le_mul_of_pos_left _ hmp
      rw [l1Norm_eq] at hnorm
      omega
    have hhalf := d.inHalf
    simp only [box, LineDir.toVec_fst, LineDir.toVec_snd, Finset.mem_product, Finset.mem_Icc]
    omega
  have hinj : Function.Injective LineDir.toVec := fun d₁ d₂ h =>
    LineDir.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hbox_card : box.card = (2 * B + 1) * (B + 1) := by
    simp only [box, Finset.card_product, Int.card_Icc]
    have h1 : ((B : ℤ) + 1 - -(B : ℤ)).toNat = 2 * B + 1 := by omega
    have h2 : ((B : ℤ) + 1 - 0).toNat = B + 1 := by omega
    rw [h1, h2]
  calc t.size
      = ((t.toList.map Prod.fst).toFinset.image LineDir.toVec).card := by
        rw [hlen, Finset.card_image_of_injective _ hinj]
    _ ≤ box.card := Finset.card_le_card hsub
    _ = (2 * B + 1) * (B + 1) := hbox_card

private theorem walkCouplingDelta_axisAligned {S : Shape} {ops : OpSystem S}
    (hA : ops.CouplingAxisAligned) (c : Fin ops.numCouplings)
    {u v : Fin S.n} (p : S.adj.Walk u v) :
    (ops.walkCouplingDelta c p).2 = 0 ∨ (ops.walkCouplingDelta c p).1 = 0 := by
  rcases hA c with hH | hV
  · left
    induction p with
    | nil => rfl
    | @cons a b d _ rest ih =>
      simp only [OpSystem.walkCouplingDelta_cons, vecAdd_snd, ih, add_zero,
        OpSystem.couplingEdgeDelta_eq]
      split_ifs with hc
      · have hy := hH a b hc
        rw [OpSystem.edgeDelta_eq]
        cases ops.op a b with
        | none => rfl
        | some k => cases k <;> dsimp only <;> omega
      · rfl
  · right
    induction p with
    | nil => rfl
    | @cons a b d _ rest ih =>
      simp only [OpSystem.walkCouplingDelta_cons, vecAdd_fst, ih, add_zero,
        OpSystem.couplingEdgeDelta_eq]
      split_ifs with hc
      · have hx := hV a b hc
        rw [OpSystem.edgeDelta_eq]
        cases ops.op a b with
        | none => rfl
        | some k => cases k <;> dsimp only <;> omega
      · rfl

/-- Axis-aligned coupling tree bound: under `CouplingAxisAligned`, every `AugAVL` representing
coupling vectors of a walk has size at most `2` (only `LineDir.horiz` and `LineDir.vert`). -/
theorem representsVecs_size_le_axisAligned {S : Shape} {ops : OpSystem S}
    (hA : ops.CouplingAxisAligned) {u v : Fin S.n} (p : S.adj.Walk u v)
    {t : AugAVL} (hrep : RepresentsVecs t (fun c => ops.walkCouplingDelta c p)) :
    t.size ≤ 2 := by
  have hlen : t.size = (t.toList.map Prod.fst).toFinset.card := by
    rw [← AugAVL.length_toList_eq_size hrep.1.2.1, ← List.length_map Prod.fst,
      List.toFinset_card_of_nodup (ordered_keys_nodup hrep.1.1)]
  have hsub : (t.toList.map Prod.fst).toFinset ⊆
      ({LineDir.horiz, LineDir.vert} : Finset LineDir) := by
    intro d hd
    rcases exists_coupling_of_mem_represents hrep (List.mem_toFinset.mp hd) with ⟨c, hc, hcd⟩
    have hrec := dirOfVec_reconstruct (ops.walkCouplingDelta c p) hc
    have hmp := dirOfVec_mult_pos (ops.walkCouplingDelta c p) hc
    dsimp only at hrec
    rw [hcd] at hrec
    have hrec1 : (if (dirOfVec (ops.walkCouplingDelta c p) hc).1 = true then
          ((dirOfVec (ops.walkCouplingDelta c p) hc).2.2 : ℤ)
        else -((dirOfVec (ops.walkCouplingDelta c p) hc).2.2 : ℤ)) * d.dx =
        (ops.walkCouplingDelta c p).1 := congrArg Prod.fst hrec
    have hrec2 : (if (dirOfVec (ops.walkCouplingDelta c p) hc).1 = true then
          ((dirOfVec (ops.walkCouplingDelta c p) hc).2.2 : ℤ)
        else -((dirOfVec (ops.walkCouplingDelta c p) hc).2.2 : ℤ)) * d.dy =
        (ops.walkCouplingDelta c p).2 := congrArg Prod.snd hrec
    have hsne : (if (dirOfVec (ops.walkCouplingDelta c p) hc).1 = true then
          ((dirOfVec (ops.walkCouplingDelta c p) hc).2.2 : ℤ)
        else -((dirOfVec (ops.walkCouplingDelta c p) hc).2.2 : ℤ)) ≠ 0 := by
      cases (dirOfVec (ops.walkCouplingDelta c p) hc).1 <;> simp <;> omega
    rcases walkCouplingDelta_axisAligned hA c p with hy0 | hx0
    · rw [hy0] at hrec2
      have hdy0 : d.dy = 0 := (mul_eq_zero.mp hrec2).resolve_left hsne
      have hcop := d.coprime
      rw [hdy0] at hcop
      have hdx1 : d.dx.natAbs = 1 := by simpa using hcop
      have hhalf := d.inHalf
      have hd_eq : d = LineDir.horiz := LineDir.ext (by change d.dx = 1; omega) hdy0
      simp [hd_eq]
    · rw [hx0] at hrec1
      have hdx0 : d.dx = 0 := (mul_eq_zero.mp hrec1).resolve_left hsne
      have hcop := d.coprime
      rw [hdx0] at hcop
      have hdy1 : d.dy.natAbs = 1 := by simpa using hcop
      have hhalf := d.inHalf
      have hd_eq : d = LineDir.vert := LineDir.ext hdx0 (by change d.dy = 1; omega)
      simp [hd_eq]
  calc t.size
      = (t.toList.map Prod.fst).toFinset.card := hlen
    _ ≤ ({LineDir.horiz, LineDir.vert} : Finset LineDir).card := Finset.card_le_card hsub
    _ ≤ 2 := le_trans (Finset.card_insert_le _ _) (by simp)

/-! ### Step-counted `AugAVL` path-vector update -/

/-- Step-counted replacement of a single coupling vector `oldV ↦ newV` in an `AugAVL` tree `t`
using at most one `subKey` and one `addKey` (`O(log |t|)` steps). -/
@[expose] def updateVecInTree (oldV newV : GridPos) (t : AugAVL) : Timed AugAVL :=
  let t1 : Timed AugAVL :=
    if h : oldV ≠ (0, 0) then
      let r := dirOfVec oldV h
      AugAVL.subKey r.2.1 r.1 r.2.2 t
    else
      Timed.tick 1 t
  t1.bind fun t' =>
    if h' : newV ≠ (0, 0) then
      let r' := dirOfVec newV h'
      AugAVL.addKey r'.2.1 r'.1 r'.2.2 t'
    else
      Timed.tick 1 t'

private def dirWeight (v : GridPos) (s : Bool) (d : LineDir) : ℕ :=
  if h : v ≠ (0, 0) then
    let r := dirOfVec v h
    if r.1 = s ∧ r.2.1 = d then r.2.2 else 0
  else 0

/-- `updateVecInTree` preserves `RepresentsVecs` under updating one entry `c₀ ↦ newV` and runs in
`≤ 4 * Nat.log 2 (t.size + 1) + 6` steps. -/
theorem updateVecInTree_spec {k : ℕ} {t : AugAVL} {vecs : Fin k → GridPos}
    (hrep : RepresentsVecs t vecs) (c₀ : Fin k) (newV : GridPos) :
    RepresentsVecs (updateVecInTree (vecs c₀) newV t).val (Function.update vecs c₀ newV) ∧
      (updateVecInTree (vecs c₀) newV t).steps ≤ 4 * Nat.log 2 (t.size + 1) + 6 := by
  rcases hrep with ⟨hv, hp, hlk⟩
  set t1 : Timed AugAVL :=
    if h : vecs c₀ ≠ (0, 0) then
      let r := dirOfVec (vecs c₀) h
      AugAVL.subKey r.2.1 r.1 r.2.2 t
    else Timed.tick 1 t
  have ht1 : t1.val.Valid ∧ t1.val.PosMult ∧ t1.val.height ≤ t.height ∧
      t1.steps ≤ t.height + 2 ∧
      ∀ d : LineDir,
        (AugAVL.lookup d t1.val).1 = ∑ c ∈ Finset.univ.erase c₀, dirWeight (vecs c) true d ∧
        (AugAVL.lookup d t1.val).2 = ∑ c ∈ Finset.univ.erase c₀, dirWeight (vecs c) false d := by
    by_cases h0 : vecs c₀ ≠ (0, 0)
    · have ht1_eq : t1 = AugAVL.subKey (dirOfVec (vecs c₀) h0).2.1
          (dirOfVec (vecs c₀) h0).1 (dirOfVec (vecs c₀) h0).2.2 t := by
        simp only [t1, dite_eq_left_of_eq_true (eq_true h0)]
      rw [ht1_eq]
      rcases AugAVL.subKey_spec (dirOfVec (vecs c₀) h0).2.1 (dirOfVec (vecs c₀) h0).1
          (dirOfVec (vecs c₀) h0).2.2 hv with ⟨hv1, _, hh1, hs1⟩
      refine ⟨hv1, AugAVL.posMult_subKey hv hp, hh1, hs1, fun d => ?_⟩
      rw [AugAVL.lookup_subKey _ _ _ hv d]
      rcases hlk d with ⟨h1, h2⟩
      have hsp1 : ∑ c : Fin k, dirWeight (vecs c) true d =
          dirWeight (vecs c₀) true d + ∑ c ∈ Finset.univ.erase c₀, dirWeight (vecs c) true d :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c₀)).symm
      have hsp2 : ∑ c : Fin k, dirWeight (vecs c) false d =
          dirWeight (vecs c₀) false d + ∑ c ∈ Finset.univ.erase c₀, dirWeight (vecs c) false d :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c₀)).symm
      change (AugAVL.lookup d t).1 = ∑ c : Fin k, dirWeight (vecs c) true d at h1
      change (AugAVL.lookup d t).2 = ∑ c : Fin k, dirWeight (vecs c) false d at h2
      rw [hsp1] at h1; rw [hsp2] at h2
      by_cases hdeq : d = (dirOfVec (vecs c₀) h0).2.1
      · subst hdeq
        simp only [↓reduceIte, h1, h2, dirWeight, dite_eq_left_of_eq_true (eq_true h0)]
        cases (dirOfVec (vecs c₀) h0).1 <;> simp
      · have hne' : (dirOfVec (vecs c₀) h0).2.1 ≠ d := fun h => hdeq h.symm
        simp only [hdeq, ↓reduceIte, h1, h2, dirWeight, dite_eq_left_of_eq_true (eq_true h0),
          hne', and_false, zero_add, and_self]
    · have ht1_eq : t1 = Timed.tick 1 t := by
        simp only [t1, dite_eq_right_of_eq_false (eq_false h0)]
      rw [ht1_eq]
      refine ⟨hv, hp, le_rfl, by simp, fun d => ?_⟩
      rcases hlk d with ⟨h1, h2⟩
      have hsp1 : ∑ c : Fin k, dirWeight (vecs c) true d =
          dirWeight (vecs c₀) true d + ∑ c ∈ Finset.univ.erase c₀, dirWeight (vecs c) true d :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c₀)).symm
      have hsp2 : ∑ c : Fin k, dirWeight (vecs c) false d =
          dirWeight (vecs c₀) false d + ∑ c ∈ Finset.univ.erase c₀, dirWeight (vecs c) false d :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c₀)).symm
      have hdw1 : dirWeight (vecs c₀) true d = 0 := by
        simp only [dirWeight, dite_eq_right_of_eq_false (eq_false h0)]
      have hdw2 : dirWeight (vecs c₀) false d = 0 := by
        simp only [dirWeight, dite_eq_right_of_eq_false (eq_false h0)]
      change (AugAVL.lookup d t).1 = ∑ c : Fin k, dirWeight (vecs c) true d at h1
      change (AugAVL.lookup d t).2 = ∑ c : Fin k, dirWeight (vecs c) false d at h2
      simp only [Timed.val_tick, h1, h2, hsp1, hsp2, hdw1, hdw2, zero_add, and_self]
  rcases ht1 with ⟨hv1, hp1, hh1, hs1, hlk1⟩
  have hht := hv.height_le_two_mul_log
  have hsum_upd : ∀ (s : Bool) (d : LineDir),
      ∑ c : Fin k, dirWeight (Function.update vecs c₀ newV c) s d =
        dirWeight newV s d + ∑ c ∈ Finset.univ.erase c₀, dirWeight (vecs c) s d := fun s d => by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c₀)]
    simp only [Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hc).1]
  unfold updateVecInTree
  change RepresentsVecs (t1.bind fun t' =>
      if h' : newV ≠ (0, 0) then
        let r' := dirOfVec newV h'
        AugAVL.addKey r'.2.1 r'.1 r'.2.2 t'
      else Timed.tick 1 t').val (Function.update vecs c₀ newV) ∧
    (t1.bind fun t' =>
      if h' : newV ≠ (0, 0) then
        let r' := dirOfVec newV h'
        AugAVL.addKey r'.2.1 r'.1 r'.2.2 t'
      else Timed.tick 1 t').steps ≤ 4 * Nat.log 2 (t.size + 1) + 6
  by_cases h1 : newV ≠ (0, 0)
  · simp only [Timed.val_bind, Timed.steps_bind, dite_eq_left_of_eq_true (eq_true h1)]
    rcases AugAVL.addKey_spec (dirOfVec newV h1).2.1 (dirOfVec newV h1).1
        (dirOfVec newV h1).2.2 hv1 with ⟨hv2, _, _, hs2⟩
    refine ⟨⟨hv2, AugAVL.posMult_addKey (dirOfVec_mult_pos newV h1) hp1, fun d => ?_⟩, by omega⟩
    rw [AugAVL.lookup_addKey _ _ _ hv1 d]
    change (if d = (dirOfVec newV h1).2.1 then
        (if (dirOfVec newV h1).1 = true then
          (AugAVL.lookup (dirOfVec newV h1).2.1 t1.val).1 + (dirOfVec newV h1).2.2
        else (AugAVL.lookup (dirOfVec newV h1).2.1 t1.val).1,
        if (dirOfVec newV h1).1 = true then
          (AugAVL.lookup (dirOfVec newV h1).2.1 t1.val).2
        else (AugAVL.lookup (dirOfVec newV h1).2.1 t1.val).2 + (dirOfVec newV h1).2.2)
      else AugAVL.lookup d t1.val).1 =
        ∑ c : Fin k, dirWeight (Function.update vecs c₀ newV c) true d ∧
      (if d = (dirOfVec newV h1).2.1 then
        (if (dirOfVec newV h1).1 = true then
          (AugAVL.lookup (dirOfVec newV h1).2.1 t1.val).1 + (dirOfVec newV h1).2.2
        else (AugAVL.lookup (dirOfVec newV h1).2.1 t1.val).1,
        if (dirOfVec newV h1).1 = true then
          (AugAVL.lookup (dirOfVec newV h1).2.1 t1.val).2
        else (AugAVL.lookup (dirOfVec newV h1).2.1 t1.val).2 + (dirOfVec newV h1).2.2)
      else AugAVL.lookup d t1.val).2 =
        ∑ c : Fin k, dirWeight (Function.update vecs c₀ newV c) false d
    rw [hsum_upd true d, hsum_upd false d]
    by_cases hdeq : d = (dirOfVec newV h1).2.1
    · subst hdeq
      simp only [↓reduceIte, (hlk1 _).1, (hlk1 _).2, dirWeight,
        dite_eq_left_of_eq_true (eq_true h1)]
      cases (dirOfVec newV h1).1 <;> simp [add_comm]
    · have hne' : (dirOfVec newV h1).2.1 ≠ d := fun h => hdeq h.symm
      simp only [hdeq, ↓reduceIte, (hlk1 d).1, (hlk1 d).2, dirWeight,
        dite_eq_left_of_eq_true (eq_true h1), hne', and_false, zero_add, and_self]
  · simp only [Timed.val_bind, Timed.steps_bind, dite_eq_right_of_eq_false (eq_false h1),
      Timed.val_tick, Timed.steps_tick]
    refine ⟨⟨hv1, hp1, fun d => ?_⟩, by omega⟩
    change (AugAVL.lookup d t1.val).1 =
        ∑ c : Fin k, dirWeight (Function.update vecs c₀ newV c) true d ∧
      (AugAVL.lookup d t1.val).2 =
        ∑ c : Fin k, dirWeight (Function.update vecs c₀ newV c) false d
    rw [hsum_upd true d, hsum_upd false d]
    simp only [dirWeight, dite_eq_right_of_eq_false (eq_false h1), zero_add, (hlk1 d).1,
      (hlk1 d).2, and_self]

/-- Step-counted update of `(curVec, t)` across a tree edge `(w, w')`. -/
@[expose] def updateForEdge {S : Shape} (ops : OpSystem S) (w w' : Fin S.n)
    (curVec : Fin ops.numCouplings → GridPos) (t : AugAVL) :
    Timed ((Fin ops.numCouplings → GridPos) × AugAVL) :=
  match ops.coupling w w' with
  | none => Timed.tick 1 (curVec, t)
  | some c =>
    let oldV := curVec c
    let newV := vecAdd oldV (ops.edgeDelta w w')
    Timed.charge 1 ((updateVecInTree oldV newV t).map fun t' =>
      (Function.update curVec c newV, t'))

/-- `updateForEdge` updates `treePathVecs hT ops v w` to `treePathVecs hT ops v w'` across any tree
edge `w - w'`, preserving `RepresentsVecs` in `≤ 4 * Nat.log 2 (t.size + 1) + 7` steps. -/
theorem updateForEdge_spec {S : Shape} (hT : S.IsTree) (ops : OpSystem S)
    (v w w' : Fin S.n) (hadj : S.adj.Adj w w')
    {t : AugAVL} (hrep : RepresentsVecs t (treePathVecs hT ops v w)) :
    (updateForEdge ops w w' (treePathVecs hT ops v w) t).val.1 = treePathVecs hT ops v w' ∧
      RepresentsVecs (updateForEdge ops w w' (treePathVecs hT ops v w) t).val.2
        (treePathVecs hT ops v w') ∧
      (updateForEdge ops w w' (treePathVecs hT ops v w) t).steps ≤
        4 * Nat.log 2 (t.size + 1) + 7 := by
  have hstep : ∀ c, treePathVecs hT ops v w' c =
      vecAdd (treePathVecs hT ops v w c) (ops.couplingEdgeDelta c w w') := fun c =>
    walkCouplingDelta_treePath_edge hT ops c v w w' hadj
  unfold updateForEdge
  cases hc : ops.coupling w w' with
  | none =>
    have heq : treePathVecs hT ops v w = treePathVecs hT ops v w' := by
      funext c
      rw [hstep c, OpSystem.couplingEdgeDelta_eq]
      simp [hc]
    refine ⟨heq, heq ▸ hrep, by simp⟩
  | some c₀ =>
    have heq : Function.update (treePathVecs hT ops v w) c₀
        (vecAdd (treePathVecs hT ops v w c₀) (ops.edgeDelta w w')) =
        treePathVecs hT ops v w' := by
      funext c
      rw [hstep c]
      by_cases hcc : c = c₀
      · subst hcc; simp [OpSystem.couplingEdgeDelta_of_eq hc]
      · simp [Function.update_of_ne hcc, OpSystem.couplingEdgeDelta_eq, hc, Ne.symm hcc]
    rcases updateVecInTree_spec hrep c₀
        (vecAdd (treePathVecs hT ops v w c₀) (ops.edgeDelta w w')) with ⟨hrep', hsteps⟩
    rw [heq] at hrep'
    exact ⟨heq, hrep', by simp only [Timed.steps_charge, Timed.steps_map]; omega⟩

/-! ### Tree subtree partition lemmas for DFS accounting -/

/-- The subtree of nodes whose unique path from root `v` passes through `w`. -/
noncomputable def subtreeSet {S : Shape} (hT : S.IsTree) (v w : Fin S.n) : Finset (Fin S.n) :=
  Finset.univ.filter (fun x => w ∈ (S.treePath hT v x).support)

private theorem mem_subtreeSet_self {S : Shape} (hT : S.IsTree) (v w : Fin S.n) :
    w ∈ subtreeSet hT v w := by
  simp [subtreeSet, SimpleGraph.Walk.end_mem_support]

private theorem subtreeSet_root {S : Shape} (hT : S.IsTree) (v : Fin S.n) :
    subtreeSet hT v v = Finset.univ := by
  ext x; simp [subtreeSet, SimpleGraph.Walk.start_mem_support]

private def IsTreeParent {S : Shape} (hT : S.IsTree) (v w : Fin S.n) : Option (Fin S.n) → Prop
  | none => w = v
  | some p => ∃ hpw : S.adj.Adj p w, S.treePath hT v w = (S.treePath hT v p).append (.cons hpw .nil)

private theorem isTreeParent_child {S : Shape} (hT : S.IsTree) {v w w' : Fin S.n}
    {parent : Option (Fin S.n)} (hp : IsTreeParent hT v w parent)
    (hadj : S.adj.Adj w w') (hne : some w' ≠ parent) :
    w' ∉ (S.treePath hT v w).support ∧
      S.treePath hT v w' = (S.treePath hT v w).append (.cons hadj .nil) := by
  have hnotmem : w' ∉ (S.treePath hT v w).support := by
    intro hmem
    cases parent with
    | none =>
      rcases hp with rfl
      have hnil : S.treePath hT w w = .nil :=
        (S.eq_treePath_of_isPath hT SimpleGraph.Walk.IsPath.nil).symm
      rw [hnil] at hmem
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hmem
      exact hadj.ne.symm hmem
    | some p =>
      rcases hp with ⟨hpw, hpath_eq⟩
      have hwp_ne : w' ≠ p := fun h => hne (h ▸ rfl)
      have hww'_ne : w' ≠ w := hadj.ne.symm
      have hmem_p : w' ∈ (S.treePath hT v p).support := by
        rw [hpath_eq, SimpleGraph.Walk.support_append] at hmem
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
          List.mem_append, List.mem_singleton] at hmem
        rcases hmem with h | h
        · exact h
        · exact absurd h hww'_ne
      let q := (S.treePath hT v p).takeUntil w' hmem_p
      have hq_path : q.IsPath := (S.treePath_isPath hT v p).takeUntil hmem_p
      have hw_not_q : w ∉ q.support := by
        intro hwq
        have hwp : w ∈ (S.treePath hT v p).support :=
          SimpleGraph.Walk.support_takeUntil_subset_support _ _ hwq
        have hnd := (S.treePath_isPath hT v w).support_nodup
        rw [hpath_eq, SimpleGraph.Walk.support_append] at hnd
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
          List.nodup_append] at hnd
        exact hnd.2.2 w hwp w (by simp) rfl
      have hq_ext : (q.append (.cons hadj.symm .nil)).IsPath := by
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
          List.nodup_append]
        refine ⟨hq_path.support_nodup, by simp, fun x hx y hy => ?_⟩
        simp only [List.mem_singleton] at hy; subst hy
        exact fun hxw => hw_not_q (hxw ▸ hx)
      have heq_w : q.append (.cons hadj.symm .nil) = S.treePath hT v w :=
        S.eq_treePath_of_isPath hT hq_ext
      rw [hpath_eq] at heq_w
      have hsup : (q.append (.cons hadj.symm .nil)).support =
          ((S.treePath hT v p).append (.cons hpw .nil)).support :=
        congrArg SimpleGraph.Walk.support heq_w
      simp only [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons,
        SimpleGraph.Walk.support_nil, List.tail_cons] at hsup
      have hq_sup : q.support = (S.treePath hT v p).support :=
        List.append_cancel_right hsup
      have hlast : q.support.getLast (SimpleGraph.Walk.support_ne_nil q) =
          (S.treePath hT v p).support.getLast (SimpleGraph.Walk.support_ne_nil _) := by
        simp [hq_sup]
      rw [SimpleGraph.Walk.getLast_support, SimpleGraph.Walk.getLast_support] at hlast
      exact hwp_ne hlast
  have hext_path : ((S.treePath hT v w).append (.cons hadj .nil)).IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
      List.nodup_append]
    refine ⟨(S.treePath_isPath hT v w).support_nodup, by simp, fun x hx y hy => ?_⟩
    simp only [List.mem_singleton] at hy; subst hy
    exact fun hxw' => hnotmem (hxw' ▸ hx)
  exact ⟨hnotmem, (S.eq_treePath_of_isPath hT hext_path).symm⟩

private theorem subtreeSet_child_subset {S : Shape} (hT : S.IsTree) {v w w' : Fin S.n}
    {parent : Option (Fin S.n)} (hp : IsTreeParent hT v w parent)
    (hadj : S.adj.Adj w w') (hne : some w' ≠ parent) :
    subtreeSet hT v w' ⊆ (subtreeSet hT v w).erase w := by
  rcases isTreeParent_child hT hp hadj hne with ⟨hw'_not, hpath_w'⟩
  intro x hx
  simp only [subtreeSet, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  have htake : (S.treePath hT v x).takeUntil w' hx = S.treePath hT v w' :=
    S.eq_treePath_of_isPath hT ((S.treePath_isPath hT v x).takeUntil hx)
  refine ⟨fun hxw => ?_, ?_⟩
  · subst hxw; exact hw'_not hx
  · have hw_in : w ∈ (S.treePath hT v w').support := by
      rw [hpath_w', SimpleGraph.Walk.support_append]
      exact List.mem_append_left _ (SimpleGraph.Walk.end_mem_support _)
    rw [← htake] at hw_in
    exact SimpleGraph.Walk.support_takeUntil_subset_support _ _ hw_in

private theorem subtreeSet_children_disjoint {S : Shape} (hT : S.IsTree) {v w w₁ w₂ : Fin S.n}
    {parent : Option (Fin S.n)} (hp : IsTreeParent hT v w parent)
    (h1 : S.adj.Adj w w₁) (hne1 : some w₁ ≠ parent)
    (h2 : S.adj.Adj w w₂) (hne2 : some w₂ ≠ parent) (h12 : w₁ ≠ w₂) :
    Disjoint (subtreeSet hT v w₁) (subtreeSet hT v w₂) := by
  rcases isTreeParent_child hT hp h1 hne1 with ⟨_, hpath1⟩
  rcases isTreeParent_child hT hp h2 hne2 with ⟨_, hpath2⟩
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  simp only [subtreeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
  have htake1 : (S.treePath hT v x).takeUntil w₁ hx1 = S.treePath hT v w₁ :=
    S.eq_treePath_of_isPath hT ((S.treePath_isPath hT v x).takeUntil hx1)
  have htake2 : (S.treePath hT v x).takeUntil w₂ hx2 = S.treePath hT v w₂ :=
    S.eq_treePath_of_isPath hT ((S.treePath_isPath hT v x).takeUntil hx2)
  have hlen1 : (S.treePath hT v w₁).length = (S.treePath hT v w).length + 1 := by
    rw [hpath1, SimpleGraph.Walk.length_append]; simp
  have hlen2 : (S.treePath hT v w₂).length = (S.treePath hT v w).length + 1 := by
    rw [hpath2, SimpleGraph.Walk.length_append]; simp
  have hidx1 : (S.treePath hT v x).support[(S.treePath hT v w).length + 1]? = some w₁ := by
    have hspec := SimpleGraph.Walk.take_spec (S.treePath hT v x) hx1
    have hsup : (S.treePath hT v x).support =
        (S.treePath hT v w₁).support ++ ((S.treePath hT v x).dropUntil w₁ hx1).support.tail := by
      rw [← htake1, ← SimpleGraph.Walk.support_append, hspec]
    rw [hsup, List.getElem?_append_left]
    · have hlen_s : (S.treePath hT v w₁).support.length = (S.treePath hT v w).length + 2 := by
        rw [SimpleGraph.Walk.length_support, hlen1]
      rw [List.getElem?_eq_getElem (by omega)]
      congr 1
      have := SimpleGraph.Walk.getLast_support (S.treePath hT v w₁)
      rw [List.getLast_eq_getElem] at this
      simpa [hlen_s] using this
    · rw [SimpleGraph.Walk.length_support, hlen1]; omega
  have hidx2 : (S.treePath hT v x).support[(S.treePath hT v w).length + 1]? = some w₂ := by
    have hspec := SimpleGraph.Walk.take_spec (S.treePath hT v x) hx2
    have hsup : (S.treePath hT v x).support =
        (S.treePath hT v w₂).support ++ ((S.treePath hT v x).dropUntil w₂ hx2).support.tail := by
      rw [← htake2, ← SimpleGraph.Walk.support_append, hspec]
    rw [hsup, List.getElem?_append_left]
    · have hlen_s : (S.treePath hT v w₂).support.length = (S.treePath hT v w).length + 2 := by
        rw [SimpleGraph.Walk.length_support, hlen2]
      rw [List.getElem?_eq_getElem (by omega)]
      congr 1
      have := SimpleGraph.Walk.getLast_support (S.treePath hT v w₂)
      rw [List.getLast_eq_getElem] at this
      simpa [hlen_s] using this
    · rw [SimpleGraph.Walk.length_support, hlen2]; omega
  exact h12 (Option.some.inj (hidx1.symm.trans hidx2))

private theorem subtreeSet_mem_some_child {S : Shape} (hT : S.IsTree) {v w x : Fin S.n}
    {parent : Option (Fin S.n)} (hp : IsTreeParent hT v w parent)
    (hx : x ∈ subtreeSet hT v w) (hxw : x ≠ w) :
    ∃ w' : Fin S.n, S.adj.Adj w w' ∧ some w' ≠ parent ∧ x ∈ subtreeSet hT v w' := by
  simp only [subtreeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  let rest := (S.treePath hT v x).dropUntil w hx
  cases hrest : rest with
  | nil => exact absurd rfl hxw.symm
  | @cons _ w' _ hww' tail =>
    have hw'_mem : w' ∈ (S.treePath hT v x).support := by
      have hspec := SimpleGraph.Walk.take_spec (S.treePath hT v x) hx
      rw [← hspec, SimpleGraph.Walk.support_append]
      refine List.mem_append_right _ ?_
      change w' ∈ rest.support.tail
      rw [hrest, SimpleGraph.Walk.support_cons, List.tail_cons]
      exact SimpleGraph.Walk.start_mem_support tail
    have hne : some w' ≠ parent := by
      intro hpeq
      cases parent with
      | none => cases hpeq
      | some p =>
        have hwp : w' = p := Option.some.inj hpeq
        subst hwp
        rcases hp with ⟨hpw, hpath_w⟩
        have htake : (S.treePath hT v x).takeUntil w hx = S.treePath hT v w :=
          S.eq_treePath_of_isPath hT ((S.treePath_isPath hT v x).takeUntil hx)
        have hnd := (S.treePath_isPath hT v x).support_nodup
        have hspec := SimpleGraph.Walk.take_spec (S.treePath hT v x) hx
        rw [← hspec, htake, SimpleGraph.Walk.support_append, List.nodup_append] at hnd
        have hp_in_left : w' ∈ (S.treePath hT v w).support := by
          rw [hpath_w, SimpleGraph.Walk.support_append]
          exact List.mem_append_left _ (SimpleGraph.Walk.end_mem_support _)
        have hp_in_right : w' ∈ rest.support.tail := by
          rw [hrest, SimpleGraph.Walk.support_cons, List.tail_cons]
          exact SimpleGraph.Walk.start_mem_support tail
        exact hnd.2.2 w' hp_in_left w' hp_in_right rfl
    exact ⟨w', hww', hne, by simp [subtreeSet, hw'_mem]⟩

/-! ### Step-counted tree DFS algorithm and Theorem 2 (bullets 1 & 2) -/

mutual
  /-- Step-counted DFS visit of node `w` (and its subtree) rooted at `v` in a tree shape `S`,
  skipping collision tests for pairs where `exempt v w = true`. -/
  @[expose] def treeDfsVisitExempt {S : Shape} (G : AdjList S) (ops : OpSystem S)
      (exempt : Fin S.n → Fin S.n → Bool) (v : Fin S.n) :
      ℕ → Fin S.n → Option (Fin S.n) → (Fin ops.numCouplings → GridPos) → AugAVL → Timed Bool
    | 0, _, _, _, _ => Timed.tick 1 false
    | fuel + 1, w, parent, curVec, t =>
      let testRes : Timed Bool :=
        if w ≠ v ∧ exempt v w = false then
          testZonotopeCollision (S.pos w) (S.pos v) t
        else
          Timed.tick 1 false
      testRes.bind fun hit =>
        if hit then Timed.tick 1 true
        else treeDfsChildrenExempt G ops exempt v fuel w parent curVec t (G.nbrs w)

  /-- Step-counted traversal of the neighbor list `nbrs` of `w` during tree DFS from `v`. -/
  @[expose] def treeDfsChildrenExempt {S : Shape} (G : AdjList S) (ops : OpSystem S)
      (exempt : Fin S.n → Fin S.n → Bool) (v : Fin S.n) (fuel : ℕ) (w : Fin S.n)
      (parent : Option (Fin S.n)) (curVec : Fin ops.numCouplings → GridPos) (t : AugAVL) :
      List (Fin S.n) → Timed Bool
    | [] => Timed.tick 1 false
    | w' :: rest =>
      if some w' = parent then
        Timed.charge 1 (treeDfsChildrenExempt G ops exempt v fuel w parent curVec t rest)
      else
        (updateForEdge ops w w' curVec t).bind fun st =>
          (treeDfsVisitExempt G ops exempt v fuel w' (some w) st.1 st.2).bind fun hit =>
            if hit then Timed.tick 1 true
            else Timed.charge 1 (treeDfsChildrenExempt G ops exempt v fuel w parent curVec t rest)
end

/-- Step-counted tree DFS from a single root module `v` with custom exemption predicate. -/
@[expose] def treeDfsFromRootExempt {S : Shape} (G : AdjList S) (ops : OpSystem S)
    (exempt : Fin S.n → Fin S.n → Bool) (v : Fin S.n) : Timed Bool :=
  treeDfsVisitExempt G ops exempt v S.n v none (fun _ => (0, 0)) AugAVL.nil

/-- Step-counted loop running `treeDfsFromRootExempt` over a list of candidate roots. -/
@[expose] def treeCollidingLoopExempt {S : Shape} (G : AdjList S) (ops : OpSystem S)
    (exempt : Fin S.n → Fin S.n → Bool) : List (Fin S.n) → Timed Bool
  | [] => Timed.tick 1 false
  | v :: rest =>
    (treeDfsFromRootExempt G ops exempt v).bind fun hit =>
      if hit then Timed.tick 1 true
      else Timed.charge 1 (treeCollidingLoopExempt G ops exempt rest)

/-- Parameterized zonotope-tree DFS deciding whether any non-exempt distinct pair `(v, w)` can
collide along `S`. Used both directly on trees and on spanning trees of general graphs. -/
@[expose] def treeCollidingScheduleAlgExempt {S : Shape} (G : AdjList S) (ops : OpSystem S)
    (exempt : Fin S.n → Fin S.n → Bool) : Timed Bool :=
  treeCollidingLoopExempt G ops exempt (List.finRange S.n)

/-- **Algorithm for Theorem 2 (bullets 1 & 2, `arXiv:2305.01015`)**:
runs a tree DFS from every module `v ∈ V`, dynamically maintaining `AugAVL` path-vector trees and
querying `testZonotopeCollision` at each visited node `w`. -/
@[expose] def treeCollidingScheduleAlg {S : Shape} (G : AdjList S) (ops : OpSystem S) :
    Timed Bool :=
  treeCollidingScheduleAlgExempt G ops (fun v w => decide (ops.op v w = some .contract))

/-- Per-node step budget as a function of an upper bound `M` on the `AugAVL` tree size. -/
@[expose] def treeNodeBudget (M : ℕ) : ℕ :=
  8 * (Nat.log 2 (M + 3) + 3) * (2 * Nat.log 2 (M + 3) + 6) +
    16 * Nat.log 2 (M + 1) + 90

/-- Closed formula for `treeNodeBudget`. -/
theorem treeNodeBudget_eq (M : ℕ) :
    treeNodeBudget M =
      8 * (Nat.log 2 (M + 3) + 3) * (2 * Nat.log 2 (M + 3) + 6) +
        16 * Nat.log 2 (M + 1) + 90 := rfl

private theorem treeDfsVisitExempt_spec {S : Shape} (hT : S.IsTree) (G : AdjList S)
    (ops : OpSystem S) (exempt : Fin S.n → Fin S.n → Bool) (v : Fin S.n) (M : ℕ)
    (hM : ∀ (x : Fin S.n) (t : AugAVL),
      RepresentsVecs t (treePathVecs hT ops v x) → t.size ≤ M) :
    ∀ (fuel : ℕ) (w : Fin S.n) (parent : Option (Fin S.n)) (t : AugAVL),
      IsTreeParent hT v w parent →
      RepresentsVecs t (treePathVecs hT ops v w) →
      (subtreeSet hT v w).card ≤ fuel →
      ((treeDfsVisitExempt G ops exempt v fuel w parent (treePathVecs hT ops v w) t).val = true ↔
        ∃ x ∈ subtreeSet hT v w, x ≠ v ∧ exempt v x = false ∧
          ∃ p ∈ zonotopeAt (S.pos x) (treePathVecs hT ops v x),
            |((S.pos v).1 : ℝ) - p.1| < 1 ∧ |((S.pos v).2 : ℝ) - p.2| < 1) ∧
      (treeDfsVisitExempt G ops exempt v fuel w parent (treePathVecs hT ops v w) t).steps ≤
        treeNodeBudget M * (subtreeSet hT v w).card := by
  intro fuel
  induction fuel with
  | zero =>
    intro w _ _ _ _ hle
    have hpos : 0 < (subtreeSet hT v w).card :=
      Finset.card_pos.mpr ⟨w, mem_subtreeSet_self hT v w⟩
    omega
  | succ fuel ih =>
    intro w parent t hp hrep hle
    have htM : t.size ≤ M := hM w t hrep
    have hlog1 : Nat.log 2 (t.size + 1) ≤ Nat.log 2 (M + 1) := Nat.log_mono_right (by omega)
    have hlog3 : Nat.log 2 (t.size + 3) ≤ Nat.log 2 (M + 3) := Nat.log_mono_right (by omega)
    set Q := 8 * (Nat.log 2 (M + 3) + 3) * (2 * Nat.log 2 (M + 3) + 6) + 40
    set U := 4 * Nat.log 2 (M + 1) + 9
    set K := treeNodeBudget M
    have hK_eq : K = Q + 4 * U + 14 := by
      dsimp only [K, Q, U, treeNodeBudget]; omega
    let testRes : Timed Bool :=
      if w ≠ v ∧ exempt v w = false then
        testZonotopeCollision (S.pos w) (S.pos v) t
      else Timed.tick 1 false
    have htest_iff : testRes.val = true ↔
        w ≠ v ∧ exempt v w = false ∧
          ∃ p ∈ zonotopeAt (S.pos w) (treePathVecs hT ops v w),
            |((S.pos v).1 : ℝ) - p.1| < 1 ∧ |((S.pos v).2 : ℝ) - p.2| < 1 := by
      dsimp only [testRes]
      by_cases hc : w ≠ v ∧ exempt v w = false
      · have htrue : (w ≠ v ∧ exempt v w = false) ↔ True := iff_true_intro hc
        simp only [htrue, ↓reduceIte]
        rw [(testZonotopeCollision_spec (S.pos w) (S.pos v) hrep.1 hrep.2.1).1,
          treeZonotope_eq_zonotopeAt (S.pos w) hrep]
        exact ⟨fun h => ⟨hc.1, hc.2, h⟩, fun h => h.2.2⟩
      · have hfalse : (w ≠ v ∧ exempt v w = false) ↔ False := iff_false_intro hc
        simp only [hfalse, ↓reduceIte, Timed.val_tick, Bool.false_eq_true, false_iff]
        rintro ⟨h1, h2, _⟩; exact hc ⟨h1, h2⟩
    have htest_steps : testRes.steps ≤ Q := by
      dsimp only [testRes]
      split_ifs
      · have hs := (testZonotopeCollision_spec (S.pos w) (S.pos v) hrep.1 hrep.2.1).2
        have hmul8 : 8 * (Nat.log 2 (t.size + 3) + 3) * (2 * Nat.log 2 (t.size + 3) + 6) ≤
            8 * (Nat.log 2 (M + 3) + 3) * (2 * Nat.log 2 (M + 3) + 6) := by nlinarith
        dsimp only [Q]; omega
      · simp only [Timed.steps_tick]; dsimp only [Q]; omega
    have hchildren : ∀ (L : List (Fin S.n)),
        L.Nodup → (∀ w' ∈ L, S.adj.Adj w w') →
        ((treeDfsChildrenExempt G ops exempt v fuel w parent (treePathVecs hT ops v w) t L).val =
            true ↔
          ∃ w' ∈ L, some w' ≠ parent ∧
            ∃ x ∈ subtreeSet hT v w', x ≠ v ∧ exempt v x = false ∧
              ∃ p ∈ zonotopeAt (S.pos x) (treePathVecs hT ops v x),
                |((S.pos v).1 : ℝ) - p.1| < 1 ∧ |((S.pos v).2 : ℝ) - p.2| < 1) ∧
        (treeDfsChildrenExempt G ops exempt v fuel w parent (treePathVecs hT ops v w) t L).steps ≤
          L.length * U + 1 +
            K * ((L.filter (fun w' => decide (some w' ≠ parent))).map
              (fun w' => (subtreeSet hT v w').card)).sum := by
      intro L
      induction L with
      | nil =>
        intro _ _
        simp [treeDfsChildrenExempt]
      | cons w' rest ihL =>
        intro hnd hsub
        simp only [List.nodup_cons] at hnd
        have hww' : S.adj.Adj w w' := hsub w' (List.mem_cons_self ..)
        have hsub_rest : ∀ u ∈ rest, S.adj.Adj w u := fun u hu =>
          hsub u (List.mem_cons_of_mem _ hu)
        rcases ihL hnd.2 hsub_rest with ⟨ih_val, ih_steps⟩
        unfold treeDfsChildrenExempt
        by_cases hpar : some w' = parent
        · have hdec : decide (some w' ≠ parent) = false := by simp [hpar]
          simp only [hpar, ↓reduceIte, Timed.val_charge, Timed.steps_charge, List.length_cons]
          rw [List.filter_cons, hdec]
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨?_, ?_⟩
          · rw [ih_val]
            constructor
            · rintro ⟨u, hu, hup, hx⟩; exact ⟨u, List.mem_cons_of_mem _ hu, hup, hx⟩
            · rintro ⟨u, hu, hup, hx⟩
              simp only [List.mem_cons] at hu
              rcases hu with rfl | hu
              · exact absurd hpar hup
              · exact ⟨u, hu, hup, hx⟩
          · have hU1 : 1 ≤ U := by dsimp only [U]; omega
            nlinarith
        · have hdec : decide (some w' ≠ parent) = true := by simp [hpar]
          simp only [hpar, ↓reduceIte, Timed.val_bind, Timed.steps_bind, List.length_cons]
          rw [List.filter_cons, hdec]
          simp only [↓reduceIte, List.map_cons, List.sum_cons]
          rcases updateForEdge_spec hT ops v w w' hww' hrep with ⟨hvec', hrep', hupd_steps⟩
          have hp' : IsTreeParent hT v w' (some w) :=
            ⟨hww', (isTreeParent_child hT hp hww' hpar).2⟩
          have hsub_w' : subtreeSet hT v w' ⊆ (subtreeSet hT v w).erase w :=
            subtreeSet_child_subset hT hp hww' hpar
          have hcard_lt : (subtreeSet hT v w').card ≤ fuel := by
            have h1 := Finset.card_le_card hsub_w'
            rw [Finset.card_erase_of_mem (mem_subtreeSet_self hT v w)] at h1
            omega
          rcases ih w' (some w) _ hp' hrep' hcard_lt with ⟨hc_val, hc_steps⟩
          rw [hvec']
          set hit := (treeDfsVisitExempt G ops exempt v fuel w' (some w) (treePathVecs hT ops v w')
            (updateForEdge ops w w' (treePathVecs hT ops v w) t).val.2).val
          have hupdU : (updateForEdge ops w w' (treePathVecs hT ops v w) t).steps + 1 ≤ U := by
            dsimp only [U]; omega
          cases hhit : hit with
          | true =>
            simp only [↓reduceIte, Timed.val_tick, Timed.steps_tick]
            refine ⟨?_, ?_⟩
            · simp only [true_iff]
              exact ⟨w', List.mem_cons_self .., hpar, hc_val.mp hhit⟩
            · have hKmul : K * (subtreeSet hT v w').card ≤
                  K * ((subtreeSet hT v w').card +
                    ((rest.filter (fun u => decide (some u ≠ parent))).map
                      (fun u => (subtreeSet hT v u).card)).sum) :=
                Nat.mul_le_mul_left K (Nat.le_add_right _ _)
              nlinarith
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Timed.val_charge, Timed.steps_charge]
            refine ⟨?_, ?_⟩
            · rw [ih_val]
              constructor
              · rintro ⟨u, hu, hup, hx⟩; exact ⟨u, List.mem_cons_of_mem _ hu, hup, hx⟩
              · rintro ⟨u, hu, hup, hx⟩
                simp only [List.mem_cons] at hu
                rcases hu with rfl | hu
                · have ht := hc_val.mpr hx; rw [hhit] at ht; cases ht
                · exact ⟨u, hu, hup, hx⟩
            · nlinarith
    rcases hchildren (G.nbrs w) (G.nodup w) (fun u hu => (G.mem_iff w u).mp hu) with
      ⟨hch_val, hch_steps⟩
    have hsum_cards :
        (((G.nbrs w).filter (fun w' => decide (some w' ≠ parent))).map
          (fun w' => (subtreeSet hT v w').card)).sum ≤ (subtreeSet hT v w).card - 1 := by
      let chList := (G.nbrs w).filter (fun w' => decide (some w' ≠ parent))
      have hch_nd : chList.Nodup := (G.nodup w).filter _
      have hsum_eq : (chList.map (fun w' => (subtreeSet hT v w').card)).sum =
          ∑ w' ∈ chList.toFinset, (subtreeSet hT v w').card :=
        (List.sum_toFinset _ hch_nd).symm
      rw [hsum_eq, ← Finset.card_biUnion]
      · have hbi_sub : chList.toFinset.biUnion (subtreeSet hT v) ⊆
            (subtreeSet hT v w).erase w := by
          intro x hx
          rcases Finset.mem_biUnion.mp hx with ⟨w', hw', hxw'⟩
          simp only [chList, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hw'
          exact subtreeSet_child_subset hT hp ((G.mem_iff w w').mp hw'.1) hw'.2 hxw'
        calc (chList.toFinset.biUnion (subtreeSet hT v)).card
            ≤ ((subtreeSet hT v w).erase w).card := Finset.card_le_card hbi_sub
          _ = (subtreeSet hT v w).card - 1 := Finset.card_erase_of_mem (mem_subtreeSet_self hT v w)
      · intro w₁ hw₁ w₂ hw₂ h12
        simp only [Finset.mem_coe, chList, List.mem_toFinset, List.mem_filter,
          decide_eq_true_eq] at hw₁ hw₂
        exact subtreeSet_children_disjoint hT hp ((G.mem_iff w w₁).mp hw₁.1) hw₁.2
          ((G.mem_iff w w₂).mp hw₂.1) hw₂.2 h12
    have hcard_pos : 1 ≤ (subtreeSet hT v w).card :=
      Finset.card_pos.mpr ⟨w, mem_subtreeSet_self hT v w⟩
    have hnbr_le : (G.nbrs w).length ≤ 4 := G.length_le_four w
    unfold treeDfsVisitExempt
    simp only [Timed.val_bind, Timed.steps_bind]
    change ((if testRes.val = true then Timed.tick 1 true
        else treeDfsChildrenExempt G ops exempt v fuel w parent (treePathVecs hT ops v w) t
          (G.nbrs w)).val = true ↔
        ∃ x ∈ subtreeSet hT v w, x ≠ v ∧ exempt v x = false ∧
          ∃ p ∈ zonotopeAt (S.pos x) (treePathVecs hT ops v x),
            |((S.pos v).1 : ℝ) - p.1| < 1 ∧ |((S.pos v).2 : ℝ) - p.2| < 1) ∧
      testRes.steps + (if testRes.val = true then Timed.tick 1 true
        else treeDfsChildrenExempt G ops exempt v fuel w parent (treePathVecs hT ops v w) t
          (G.nbrs w)).steps ≤
          K * (subtreeSet hT v w).card
    cases htr : testRes.val with
    | true =>
      simp only [↓reduceIte, Timed.val_tick, Timed.steps_tick]
      refine ⟨?_, ?_⟩
      · simp only [true_iff]
        rcases htest_iff.mp htr with ⟨hne, hcon, hp_ex⟩
        exact ⟨w, mem_subtreeSet_self hT v w, hne, hcon, hp_ex⟩
      · have hK_le : K ≤ K * (subtreeSet hT v w).card := Nat.le_mul_of_pos_right K hcard_pos
        omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · rw [hch_val]
        constructor
        · rintro ⟨w', hw', hne', x, hx, hrest⟩
          have hsub_w' := subtreeSet_child_subset hT hp ((G.mem_iff w w').mp hw') hne'
          exact ⟨x, Finset.mem_of_mem_erase (hsub_w' hx), hrest⟩
        · rintro ⟨x, hx, hne_x, hcon_x, hp_x⟩
          by_cases hxw : x = w
          · subst hxw
            have ht := htest_iff.mpr ⟨hne_x, hcon_x, hp_x⟩
            rw [htr] at ht; cases ht
          · rcases subtreeSet_mem_some_child hT hp hx hxw with ⟨w', hww', hne', hxw'⟩
            exact ⟨w', (G.mem_iff w w').mpr hww', hne', x, hxw', hne_x, hcon_x, hp_x⟩
      · have h1 : (G.nbrs w).length * U ≤ 4 * U := Nat.mul_le_mul_right U hnbr_le
        have h2 : K * (((G.nbrs w).filter (fun w' => decide (some w' ≠ parent))).map
            (fun w' => (subtreeSet hT v w').card)).sum ≤
            K * ((subtreeSet hT v w).card - 1) := Nat.mul_le_mul_left K hsum_cards
        have h3 : K + K * ((subtreeSet hT v w).card - 1) = K * (subtreeSet hT v w).card := by
          have : 1 + ((subtreeSet hT v w).card - 1) = (subtreeSet hT v w).card := by omega
          calc K + K * ((subtreeSet hT v w).card - 1)
              = K * (1 + ((subtreeSet hT v w).card - 1)) := by ring
            _ = K * (subtreeSet hT v w).card := by rw [this]
        omega

private theorem treePathVecs_self {S : Shape} (hT : S.IsTree) (ops : OpSystem S) (v : Fin S.n) :
    treePathVecs hT ops v v = fun _ => (0, 0) := by
  funext c
  rw [treePathVecs_apply]
  have hnil : S.treePath hT v v = .nil :=
    (S.eq_treePath_of_isPath hT SimpleGraph.Walk.IsPath.nil).symm
  rw [hnil]
  rfl

private theorem representsVecs_nil_zero {k : ℕ} :
    RepresentsVecs AugAVL.nil (fun _ : Fin k => (0, 0)) := by
  refine ⟨⟨trivial, trivial, trivial⟩, AugAVL.posMult_nil, fun d => ?_⟩
  simp

private theorem treeDfsFromRootExempt_spec {S : Shape} (hT : S.IsTree) (G : AdjList S)
    (ops : OpSystem S) (exempt : Fin S.n → Fin S.n → Bool) (v : Fin S.n) (M : ℕ)
    (hM : ∀ (x : Fin S.n) (t : AugAVL),
      RepresentsVecs t (treePathVecs hT ops v x) → t.size ≤ M) :
    ((treeDfsFromRootExempt G ops exempt v).val = true ↔
      ∃ w : Fin S.n, w ≠ v ∧ exempt v w = false ∧
        ∃ p ∈ zonotopeAt (S.pos w) (treePathVecs hT ops v w),
          |((S.pos v).1 : ℝ) - p.1| < 1 ∧ |((S.pos v).2 : ℝ) - p.2| < 1) ∧
    (treeDfsFromRootExempt G ops exempt v).steps ≤ treeNodeBudget M * S.n := by
  unfold treeDfsFromRootExempt
  have hrep0 : RepresentsVecs AugAVL.nil (treePathVecs hT ops v v) := by
    rw [treePathVecs_self]; exact representsVecs_nil_zero
  have hcard : (subtreeSet hT v v).card = S.n := by
    rw [subtreeSet_root, Finset.card_univ, Fintype.card_fin]
  have hspec :=
    treeDfsVisitExempt_spec hT G ops exempt v M hM S.n v none AugAVL.nil rfl hrep0 (by omega)
  rw [treePathVecs_self] at hspec
  rw [hcard, subtreeSet_root] at hspec
  refine ⟨?_, hspec.2⟩
  rw [hspec.1]
  constructor
  · rintro ⟨x, _, hne, hcon, hp⟩; exact ⟨x, hne, hcon, hp⟩
  · rintro ⟨x, hne, hcon, hp⟩; exact ⟨x, Finset.mem_univ x, hne, hcon, hp⟩

/-- General parametric correctness and step-count specification of `treeCollidingScheduleAlgExempt`
for any exemption predicate `exempt` and uniform `AugAVL` size bound `M`. -/
theorem treeCollidingScheduleAlgExempt_spec {S : Shape} (hT : S.IsTree) (G : AdjList S)
    (ops : OpSystem S) (exempt : Fin S.n → Fin S.n → Bool) (M : ℕ)
    (hM : ∀ (v x : Fin S.n) (t : AugAVL),
      RepresentsVecs t (treePathVecs hT ops v x) → t.size ≤ M) :
    ((treeCollidingScheduleAlgExempt G ops exempt).val = true ↔
      ∃ v w : Fin S.n, v ≠ w ∧ exempt v w = false ∧
        ∃ p ∈ zonotopeAt (S.pos w) (treePathVecs hT ops v w),
          |((S.pos v).1 : ℝ) - p.1| < 1 ∧ |((S.pos v).2 : ℝ) - p.2| < 1) ∧
      (treeCollidingScheduleAlgExempt G ops exempt).steps ≤
        S.n * (treeNodeBudget M * S.n + 1) + 1 := by
  have hloop : ∀ (L : List (Fin S.n)),
      ((treeCollidingLoopExempt G ops exempt L).val = true ↔
        ∃ v ∈ L, ∃ w : Fin S.n, w ≠ v ∧ exempt v w = false ∧
          ∃ p ∈ zonotopeAt (S.pos w) (treePathVecs hT ops v w),
            |((S.pos v).1 : ℝ) - p.1| < 1 ∧ |((S.pos v).2 : ℝ) - p.2| < 1) ∧
      (treeCollidingLoopExempt G ops exempt L).steps ≤
        L.length * (treeNodeBudget M * S.n + 1) + 1 := by
    intro L
    induction L with
    | nil => simp [treeCollidingLoopExempt]
    | cons v rest ih =>
      rcases treeDfsFromRootExempt_spec hT G ops exempt v M (hM v) with ⟨hv_val, hv_steps⟩
      unfold treeCollidingLoopExempt
      simp only [Timed.val_bind, Timed.steps_bind, List.length_cons]
      cases hhit : (treeDfsFromRootExempt G ops exempt v).val with
      | true =>
        simp only [↓reduceIte, Timed.val_tick, Timed.steps_tick]
        refine ⟨?_, ?_⟩
        · simp only [true_iff]
          exact ⟨v, List.mem_cons_self .., hv_val.mp hhit⟩
        · nlinarith
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Timed.val_charge, Timed.steps_charge]
        refine ⟨?_, ?_⟩
        · rw [ih.1]
          constructor
          · rintro ⟨u, hu, hw⟩; exact ⟨u, List.mem_cons_of_mem _ hu, hw⟩
          · rintro ⟨u, hu, hw⟩
            simp only [List.mem_cons] at hu
            rcases hu with rfl | hu
            · have ht := hv_val.mpr hw; rw [hhit] at ht; cases ht
            · exact ⟨u, hu, hw⟩
        · nlinarith [ih.2]
  rcases hloop (List.finRange S.n) with ⟨hval, hsteps⟩
  unfold treeCollidingScheduleAlgExempt
  refine ⟨?_, by simpa using hsteps⟩
  rw [hval]
  constructor
  · rintro ⟨v, _, w, hne, hcon, hp⟩; exact ⟨v, w, hne.symm, hcon, hp⟩
  · rintro ⟨v, w, hne, hcon, hp⟩; exact ⟨v, List.mem_finRange v, w, hne.symm, hcon, hp⟩

/-- General parametric correctness and step-count specification of `treeCollidingScheduleAlg`
for any uniform `AugAVL` size bound `M` along simple paths of `S`. -/
theorem treeCollidingScheduleAlg_spec {S : Shape} (hT : S.IsTree) (G : AdjList S)
    (ops : OpSystem S) (M : ℕ)
    (hM : ∀ (v x : Fin S.n) (t : AugAVL),
      RepresentsVecs t (treePathVecs hT ops v x) → t.size ≤ M) :
    ((treeCollidingScheduleAlg G ops).val = true ↔ HasCollidingSchedule ops) ∧
      (treeCollidingScheduleAlg G ops).steps ≤ S.n * (treeNodeBudget M * S.n + 1) + 1 := by
  rcases treeCollidingScheduleAlgExempt_spec hT G ops
      (fun v w => decide (ops.op v w = some .contract)) M hM with ⟨hval, hsteps⟩
  refine ⟨?_, hsteps⟩
  rw [treeCollidingScheduleAlg, hval, tree_hasCollidingSchedule_iff hT ops]
  simp only [decide_eq_false_iff_not]

/-- **Theorem 2, Bullet 1 (`arXiv:2305.01015`, Section 3.1)**:
for any tree shape `S` of `n` modules with arbitrary coupled operations, `treeCollidingScheduleAlg`
decides `HasCollidingSchedule ops` in `O(n² log² n)` unit-cost steps. -/
theorem theorem2_general {S : Shape} (hT : S.IsTree) (G : AdjList S) (ops : OpSystem S) :
    ((treeCollidingScheduleAlg G ops).val = true ↔ HasCollidingSchedule ops) ∧
      (treeCollidingScheduleAlg G ops).steps ≤
        S.n * (treeNodeBudget S.n * S.n + 1) + 1 :=
  treeCollidingScheduleAlg_spec hT G ops S.n fun v x _ hrep =>
    representsVecs_size_le_n ops (S.treePath_isPath hT v x) hrep

/-- **Theorem 2, Bullet 2a (`arXiv:2305.01015`, Section 3.1)**:
for any tree shape `S` of `n` modules where every coupling group has size at most a constant `B`,
`treeCollidingScheduleAlg` decides `HasCollidingSchedule ops` in `O_B(n²)` unit-cost steps. -/
theorem theorem2_constCoupling {S : Shape} (hT : S.IsTree) (G : AdjList S)
    {ops : OpSystem S} {B : ℕ} (hB : ops.CouplingSizeLe B) :
    ((treeCollidingScheduleAlg G ops).val = true ↔ HasCollidingSchedule ops) ∧
      (treeCollidingScheduleAlg G ops).steps ≤
        S.n * (treeNodeBudget ((2 * B + 1) * (B + 1)) * S.n + 1) + 1 :=
  treeCollidingScheduleAlg_spec hT G ops ((2 * B + 1) * (B + 1)) fun v x _ hrep =>
    representsVecs_size_le_couplingSizeLe hB (S.treePath_isPath hT v x) hrep

/-- **Theorem 2, Bullet 2b (`arXiv:2305.01015`, Section 3.1)**:
for any tree shape `S` of `n` modules where every coupling group is horizontal-only or
vertical-only, `treeCollidingScheduleAlg` decides `HasCollidingSchedule ops` in `O(n²)` unit-cost
steps (with explicit constant `≤ 550 * n² + 2`). -/
theorem theorem2_axisAligned {S : Shape} (hT : S.IsTree) (G : AdjList S)
    {ops : OpSystem S} (hA : ops.CouplingAxisAligned) :
    ((treeCollidingScheduleAlg G ops).val = true ↔ HasCollidingSchedule ops) ∧
      (treeCollidingScheduleAlg G ops).steps ≤ 550 * S.n * S.n + 2 := by
  have hspec := treeCollidingScheduleAlg_spec hT G ops 2 fun v x _ hrep =>
    representsVecs_size_le_axisAligned hA (S.treePath hT v x) hrep
  have hbud : treeNodeBudget 2 ≤ 548 := by
    unfold treeNodeBudget
    have hlog3 : Nat.log 2 5 = 2 := by decide
    have hlog1 : Nat.log 2 3 = 1 := by decide
    rw [show (2 : ℕ) + 3 = 5 from rfl, show (2 : ℕ) + 1 = 3 from rfl, hlog3, hlog1]
    norm_num
  have hnpos : 1 ≤ S.n := S.n_pos
  refine ⟨hspec.1, ?_⟩
  have h1 : treeNodeBudget 2 * S.n + 1 ≤ 549 * S.n := by nlinarith
  have h2 : S.n * (treeNodeBudget 2 * S.n + 1) ≤ S.n * (549 * S.n) := Nat.mul_le_mul_left S.n h1
  nlinarith [hspec.2]

end

end Papers.arxiv_2305_01015
