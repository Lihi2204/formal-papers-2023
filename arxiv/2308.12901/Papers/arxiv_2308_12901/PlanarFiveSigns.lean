module
/- Source paper attribution (adapted work):
   Adapted in Lean 4 from Alain Albouy and Antonio Carlos Fernandes,
   https://arxiv.org/abs/2308.12901 (v2, (c) 2023 authors, CC BY 4.0
   https://creativecommons.org/licenses/by/4.0/), without warranties; no author endorsement
   implied (see README.md). -/
public import PaperLib.Dynamics.NBody.WintnerConley
public import Papers.arxiv_2308_12901.FourPointGeometry

/-!
# Planar Five-Body Dziobek Sign Eliminations and KLA Obstructions

Discrete `Sign3` elimination via pruned `decide` for strict convex $5$-gons (Case 1), convex
quadrilaterals with an interior fifth point (Case 2), and triangles with two interior points
(Case 3), together with Krediet–Laura–Andoyer (KLA) and Stewart eliminations of the surviving
Case 2 sign patterns.

## Main declarations

- `Dynamics.IsKLAPlanarFive`: KLA sign predicate on a planar five-body central configuration.
- `Dynamics.NoFourCollinear`: non-collinearity of every four-point subset of a five-point
  planar configuration.
- `Dynamics.elim_planar_five_case1`: elimination of strict convex $5$-gons (Case 1).
- `Dynamics.reduce_planar_five_case2`: reduction of $4+1$ configurations (Case 2) to the
  all-negative-quad / all-positive-ray sign structure.
- `Dynamics.elim_planar_five_case3`: elimination of $3+2$ configurations (Case 3).
- `Dynamics.S_le_iff`, `Dynamics.S_lt_iff`, `Dynamics.cross_quad_dist_ineq`,
  `Dynamics.cross_quad_neg_S`: planar distance-ordering and crossing-diagonal inequalities.

## Source correspondence

Supports the unconditional planar $5$-body positive-semidefiniteness pillar used by Theorem 1.2 of
`AlbouyFernandes_5bodies_v2.tex`.
-/

public section

open scoped Matrix RealInnerProductSpace

namespace Papers.«arxiv_2308_12901»

open _root_.Dynamics

namespace Dynamics

/-- Krediet–Laura–Andoyer (KLA) sign predicate for a five-body planar configuration `p` with
shift parameter `z = lam / totalMass m`. -/
@[expose]
def IsKLAPlanarFive (p : Fin 5 → EuclideanSpace ℝ (Fin 2)) (z : ℝ) : Prop :=
  let S : Fin 5 → Fin 5 → ℝ := fun i j ↦ 1 / ‖p i - p j‖ ^ 3 - z
  ∀ {e a b c d : Fin 5},
    e ≠ a → e ≠ b → e ≠ c → e ≠ d → a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    (orient2D (p e) (p a) (p b) ≠ 0 → orient2D (p e) (p c) (p d) ≠ 0 →
      (S a c * S b d - S a d * S b c) *
        (orient2D (p e) (p a) (p b) * orient2D (p e) (p c) (p d)) < 0) ∧
    (orient2D (p e) (p a) (p b) ≠ 0 → orient2D (p e) (p c) (p d) = 0 →
      S a c * S b d - S a d * S b c = 0) ∧
    (orient2D (p e) (p a) (p b) = 0 → orient2D (p e) (p c) (p d) ≠ 0 →
      S a c * S b d - S a d * S b c = 0)

/-- Non-collinearity of every four-point subset of a five-point planar configuration. -/
@[expose]
def NoFourCollinear (p : Fin 5 → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ {a b c d : Fin 5},
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    orient2D (p a) (p b) (p c) ≠ 0 ∨ orient2D (p a) (p b) (p d) ≠ 0 ∨
      orient2D (p a) (p c) (p d) ≠ 0 ∨ orient2D (p b) (p c) (p d) ≠ 0

section DiscreteSignEngine

private inductive Sign3 : Type
  | neg | zero | pos
  deriving DecidableEq

private def Sign3.negate : Sign3 → Sign3
  | .neg => .pos | .zero => .zero | .pos => .neg

private def Sign3.mul : Sign3 → Sign3 → Sign3
  | .zero, _ | _, .zero => .zero
  | .pos, x | x, .pos => x
  | .neg, .neg => .pos

private def Sign3.isNonneg : Sign3 → Bool
  | .neg => false | _ => true

private def Sign3.isNonpos : Sign3 → Bool
  | .pos => false | _ => true

private def allSign3 (f : Sign3 → Bool) : Bool := f .neg && f .zero && f .pos
private def allNonneg3 (f : Sign3 → Bool) : Bool := f .zero && f .pos
private def allNonpos3 (f : Sign3 → Bool) : Bool := f .neg && f .zero

private def canSumZero3 (a b c : Sign3) : Bool :=
  ((a == .pos || b == .pos || c == .pos) && (a == .neg || b == .neg || c == .neg)) ||
  (a == .zero && b == .zero && c == .zero)

private def canSumZero4 (a b c d : Sign3) : Bool :=
  ((a == .pos || b == .pos || c == .pos || d == .pos) &&
   (a == .neg || b == .neg || c == .neg || d == .neg)) ||
  (a == .zero && b == .zero && c == .zero && d == .zero)

private structure OTable where
  (o012 o013 o014 o023 o024 o034 o123 o124 o134 o234 : Sign3)

private def OTable.getSorted (t : OTable) (i j k : Fin 5) : Sign3 :=
  match i, j, k with
  | 0, 1, 2 => t.o012 | 0, 1, 3 => t.o013 | 0, 1, 4 => t.o014
  | 0, 2, 3 => t.o023 | 0, 2, 4 => t.o024 | 0, 3, 4 => t.o034
  | 1, 2, 3 => t.o123 | 1, 2, 4 => t.o124 | 1, 3, 4 => t.o134
  | 2, 3, 4 => t.o234
  | _, _, _ => .zero

private def OTable.get (t : OTable) (i j k : Fin 5) : Sign3 :=
  if i == j || j == k || i == k then .zero
  else if i < j then
    if j < k then t.getSorted i j k
    else if i < k then (t.getSorted i k j).negate
    else t.getSorted k i j
  else
    if i < k then (t.getSorted j i k).negate
    else if j < k then t.getSorted j k i
    else (t.getSorted k j i).negate

private structure STable where
  (s01 s02 s03 s04 s12 s13 s14 s23 s24 s34 : Sign3)

private def STable.get (s : STable) (i j : Fin 5) : Sign3 :=
  if i == j then .zero
  else if i < j then
    match i, j with
    | 0, 1 => s.s01 | 0, 2 => s.s02 | 0, 3 => s.s03 | 0, 4 => s.s04
    | 1, 2 => s.s12 | 1, 3 => s.s13 | 1, 4 => s.s14
    | 2, 3 => s.s23 | 2, 4 => s.s24 | 3, 4 => s.s34 | _, _ => .zero
  else
    match j, i with
    | 0, 1 => s.s01 | 0, 2 => s.s02 | 0, 3 => s.s03 | 0, 4 => s.s04
    | 1, 2 => s.s12 | 1, 3 => s.s13 | 1, 4 => s.s14
    | 2, 3 => s.s23 | 2, 4 => s.s24 | 3, 4 => s.s34 | _, _ => .zero

private def angLineOk (o : OTable) (v k : Fin 5) (sa sb sc : Sign3) (a b c : Fin 5) : Bool :=
  canSumZero3 (sa.mul (o.get v k a)) (sb.mul (o.get v k b)) (sc.mul (o.get v k c))

private def angV4 (o : OTable) (v : Fin 5) (k0 k1 k2 k3 : Fin 5)
    (s0 s1 s2 s3 : Sign3) (ch : Bool) : Bool :=
  angLineOk o v k0 s1 s2 s3 k1 k2 k3 && angLineOk o v k1 s0 s2 s3 k0 k2 k3 &&
  angLineOk o v k2 s0 s1 s3 k0 k1 k3 && angLineOk o v k3 s0 s1 s2 k0 k1 k2 &&
  (!ch || canSumZero4 s0 s1 s2 s3)

private def klaPairOk (o : OTable) (s : STable) (e a b c d : Fin 5) : Bool :=
  let o1 := o.get e a b
  let o2 := o.get e c d
  let p1 := (s.get a c).mul (s.get b d)
  let p2 := (s.get a d).mul (s.get b c)
  match o1.mul o2 with
  | .pos => !(p1.isNonneg && p2.isNonpos)
  | .neg => !(p2.isNonneg && p1.isNonpos)
  | .zero => if o1 != .zero || o2 != .zero then p1 == p2 else true

private def klaAllOk (o : OTable) (s : STable) : Bool :=
  klaPairOk o s 0 1 2 3 4 && klaPairOk o s 0 1 3 2 4 && klaPairOk o s 0 1 4 2 3 &&
  klaPairOk o s 1 0 2 3 4 && klaPairOk o s 1 0 3 2 4 && klaPairOk o s 1 0 4 2 3 &&
  klaPairOk o s 2 0 1 3 4 && klaPairOk o s 2 0 3 1 4 && klaPairOk o s 2 0 4 1 3 &&
  klaPairOk o s 3 0 1 2 4 && klaPairOk o s 3 0 2 1 4 && klaPairOk o s 3 0 4 1 2 &&
  klaPairOk o s 4 0 1 2 3 && klaPairOk o s 4 0 2 1 3 && klaPairOk o s 4 0 3 1 2

private def crossQuadOk (o : OTable) (s : STable) (a b c d : Fin 5) : Bool :=
  if o.get a b c == .pos && o.get b c d == .pos &&
      o.get c d a == .pos && o.get d a b == .pos &&
      (s.get a c).isNonneg && (s.get b d).isNonneg then
    !((s.get a b).isNonpos && (s.get c d).isNonpos) &&
    !((s.get b c).isNonpos && (s.get d a).isNonpos)
  else true

private def crossFourOk (o : OTable) (s : STable) (a b c d : Fin 5) : Bool :=
  crossQuadOk o s a b c d && crossQuadOk o s a b d c && crossQuadOk o s a c b d

private def triCheckOk (o : OTable) (s : STable) (a b c x y : Fin 5) : Bool :=
  if o.get a b c != .pos || !(o.get b c x).isNonneg || !(o.get c a x).isNonneg ||
      !(o.get a b x).isNonneg then true
  else
    !((s.get x a).isNonpos && (s.get a b).isNonneg && (s.get a c).isNonneg) &&
    !((s.get x b).isNonpos && (s.get a b).isNonneg && (s.get b c).isNonneg) &&
    !((s.get x c).isNonpos && (s.get a c).isNonneg && (s.get b c).isNonneg) &&
    !((s.get x a).isNonpos && (s.get x b).isNonpos &&
      (s.get a c).isNonneg && (s.get b c).isNonneg) &&
    !((s.get x b).isNonpos && (s.get x c).isNonpos &&
      (s.get b a).isNonneg && (s.get c a).isNonneg) &&
    !((s.get x c).isNonpos && (s.get x a).isNonpos &&
      (s.get c b).isNonneg && (s.get a b).isNonneg) &&
    (o.get a b x != .zero ||
      (!((s.get x a).isNonpos && (s.get a b).isNonneg) &&
       !((s.get x b).isNonpos && (s.get a b).isNonneg))) &&
    (o.get b c x != .zero ||
      (!((s.get x b).isNonpos && (s.get b c).isNonneg) &&
       !((s.get x c).isNonpos && (s.get b c).isNonneg))) &&
    (o.get c a x != .zero ||
      (!((s.get x c).isNonpos && (s.get c a).isNonneg) &&
       !((s.get x a).isNonpos && (s.get c a).isNonneg))) &&
    !((s.get x a).isNonpos && (s.get x b).isNonpos && (s.get x c).isNonpos &&
      (s.get y a).isNonneg && (s.get y b).isNonneg && (s.get y c).isNonneg)

private def triUnordOk (o : OTable) (s : STable) (a b c x y : Fin 5) : Bool :=
  if o.get a b c == .pos then triCheckOk o s a b c x y
  else if o.get a c b == .pos then triCheckOk o s a c b x y
  else true

private def geomAllOk (o : OTable) (s : STable) : Bool :=
  crossFourOk o s 0 1 2 3 && crossFourOk o s 0 1 2 4 && crossFourOk o s 0 1 3 4 &&
  crossFourOk o s 0 2 3 4 && crossFourOk o s 1 2 3 4 &&
  triUnordOk o s 0 1 2 3 4 && triUnordOk o s 0 1 2 4 3 &&
  triUnordOk o s 0 1 3 2 4 && triUnordOk o s 0 1 3 4 2 &&
  triUnordOk o s 0 1 4 2 3 && triUnordOk o s 0 1 4 3 2 &&
  triUnordOk o s 0 2 3 1 4 && triUnordOk o s 0 2 3 4 1 &&
  triUnordOk o s 0 2 4 1 3 && triUnordOk o s 0 2 4 3 1 &&
  triUnordOk o s 0 3 4 1 2 && triUnordOk o s 0 3 4 2 1 &&
  triUnordOk o s 1 2 3 0 4 && triUnordOk o s 1 2 3 4 0 &&
  triUnordOk o s 1 2 4 0 3 && triUnordOk o s 1 2 4 3 0 &&
  triUnordOk o s 1 3 4 0 2 && triUnordOk o s 1 3 4 2 0 &&
  triUnordOk o s 2 3 4 0 1 && triUnordOk o s 2 3 4 1 0

private def searchS (o : OTable) (ch0 ch1 ch2 ch3 ch4 : Bool) (extra : STable → Bool) : Bool :=
  allSign3 fun s01 ↦ allSign3 fun s02 ↦ allSign3 fun s03 ↦ allSign3 fun s04 ↦
    if !angV4 o 0 1 2 3 4 s01 s02 s03 s04 ch0 then true else
    allSign3 fun s12 ↦ allSign3 fun s13 ↦ allSign3 fun s14 ↦
      if !angV4 o 1 0 2 3 4 s01 s12 s13 s14 ch1 then true else
      allSign3 fun s23 ↦ allSign3 fun s24 ↦
        if !angV4 o 2 0 1 3 4 s02 s12 s23 s24 ch2 then true else
        allSign3 fun s34 ↦
          if !angV4 o 3 0 1 2 4 s03 s13 s23 s34 ch3 then true else
          if !angV4 o 4 0 1 2 3 s04 s14 s24 s34 ch4 then true else
          let s : STable := ⟨s01, s02, s03, s04, s12, s13, s14, s23, s24, s34⟩
          if !klaAllOk o s || !geomAllOk o s then true else extra s

private def case1Table : OTable :=
  ⟨.pos, .pos, .pos, .pos, .pos, .pos, .pos, .pos, .pos, .pos⟩

private theorem case1_elim_bool :
    searchS case1Table true true true true true (fun _ ↦ false) = true := by decide

private def case2Extra (s : STable) : Bool :=
  s.s01 == .neg && s.s12 == .neg && s.s23 == .neg && s.s03 == .neg &&
  s.s14 == .pos && s.s34 == .pos &&
  ((s.s04 == .pos && s.s24 == .pos) || (s.s02 == .pos && s.s13 == .neg))

private def case2AllBool : Bool :=
  allNonneg3 fun o014 ↦ allNonpos3 fun o024 ↦ allNonneg3 fun o134 ↦
    let o : OTable := ⟨.pos, .pos, o014, .pos, o024, .neg, .pos, .pos, o134, .pos⟩
    searchS o true true true true false case2Extra

private theorem case2_reduce_bool : case2AllBool = true := by decide

private def sumTri4Ok (o : OTable) (a b c p : Fin 5) : Bool :=
  let t1 := o.get b c p
  let t2 := o.get c a p
  let t3 := o.get a b p
  match o.get a b c with
  | .pos => t1 == .pos || t2 == .pos || t3 == .pos
  | .neg => t1 == .neg || t2 == .neg || t3 == .neg
  | .zero =>
      !(t1.isNonneg && t2.isNonneg && t3.isNonneg && (t1 == .pos || t2 == .pos || t3 == .pos)) &&
      !(t1.isNonpos && t2.isNonpos && t3.isNonpos && (t1 == .neg || t2 == .neg || t3 == .neg))

private def plucker5Ok (o : OTable) (a b c p q : Fin 5) : Bool :=
  let u := (o.get a b p).mul (o.get b c q)
  let v := (o.get a b q).mul (o.get b c p)
  match (o.get a b c).mul (o.get p q b) with
  | .pos => !(u.isNonpos && v.isNonneg)
  | .neg => !(u.isNonneg && v.isNonpos)
  | .zero => !((u == .pos && v.isNonpos) || (u == .neg && v.isNonneg) ||
      (u == .zero && v != .zero) || (v == .zero && u != .zero))

private def no4Collinear (o : OTable) (a b c d : Fin 5) : Bool :=
  o.get a b c != .zero || o.get a b d != .zero || o.get a c d != .zero || o.get b c d != .zero

private def oTableRealizableOk (o : OTable) : Bool :=
  no4Collinear o 0 1 2 3 && no4Collinear o 0 1 2 4 && no4Collinear o 0 1 3 4 &&
  no4Collinear o 0 2 3 4 && no4Collinear o 1 2 3 4 &&
  sumTri4Ok o 0 1 2 3 && sumTri4Ok o 0 1 2 4 && sumTri4Ok o 0 1 3 4 &&
  sumTri4Ok o 0 2 3 4 && sumTri4Ok o 1 2 3 4 &&
  plucker5Ok o 1 0 2 3 4 && plucker5Ok o 1 0 3 2 4 && plucker5Ok o 1 0 4 2 3 &&
  plucker5Ok o 0 1 2 3 4 && plucker5Ok o 0 1 3 2 4 && plucker5Ok o 0 1 4 2 3 &&
  plucker5Ok o 0 2 1 3 4 && plucker5Ok o 0 2 3 1 4 && plucker5Ok o 0 2 4 1 3 &&
  plucker5Ok o 0 3 1 2 4 && plucker5Ok o 0 3 2 1 4 && plucker5Ok o 0 3 4 1 2 &&
  plucker5Ok o 0 4 1 2 3 && plucker5Ok o 0 4 2 1 3 && plucker5Ok o 0 4 3 1 2

private def case3SubBool (o013 o023 o123 o014 o024 o124 : Sign3) : Bool :=
  allSign3 fun o034 ↦ allSign3 fun o134 ↦ allSign3 fun o234 ↦
    let o : OTable := ⟨.pos, o013, o014, o023, o024, o034, o123, o124, o134, o234⟩
    if !oTableRealizableOk o then true
    else searchS o true true true false false (fun _ ↦ false)

private theorem case3_strict_bool :
    case3SubBool .pos .neg .pos .pos .neg .pos = true := by decide

private theorem case3_edge3_int4_bool :
    case3SubBool .zero .neg .pos .pos .neg .pos = true := by decide

private theorem case3_edge3_02_bool :
    case3SubBool .zero .neg .pos .pos .zero .pos = true := by decide

private theorem case3_edge3_12_bool :
    case3SubBool .zero .neg .pos .pos .neg .zero = true := by decide

private lemma allSign3_eq_true {f : Sign3 → Bool} (h : allSign3 f = true) (x : Sign3) :
    f x = true := by
  simp only [allSign3, Bool.and_eq_true] at h
  cases x <;> tauto

private lemma allNonneg3_eq_true {f : Sign3 → Bool} (h : allNonneg3 f = true)
    {x : Sign3} (hx : x.isNonneg = true) : f x = true := by
  simp only [allNonneg3, Bool.and_eq_true] at h
  cases x <;> simp_all [Sign3.isNonneg]

private lemma allNonpos3_eq_true {f : Sign3 → Bool} (h : allNonpos3 f = true)
    {x : Sign3} (hx : x.isNonpos = true) : f x = true := by
  simp only [allNonpos3, Bool.and_eq_true] at h
  cases x <;> simp_all [Sign3.isNonpos]

private lemma searchS_sound {o : OTable} {ch0 ch1 ch2 ch3 ch4 : Bool} {extra : STable → Bool}
    (hsearch : searchS o ch0 ch1 ch2 ch3 ch4 extra = true) (s : STable)
    (h0 : angV4 o 0 1 2 3 4 s.s01 s.s02 s.s03 s.s04 ch0 = true)
    (h1 : angV4 o 1 0 2 3 4 s.s01 s.s12 s.s13 s.s14 ch1 = true)
    (h2 : angV4 o 2 0 1 3 4 s.s02 s.s12 s.s23 s.s24 ch2 = true)
    (h3 : angV4 o 3 0 1 2 4 s.s03 s.s13 s.s23 s.s34 ch3 = true)
    (h4 : angV4 o 4 0 1 2 3 s.s04 s.s14 s.s24 s.s34 ch4 = true)
    (hkla : klaAllOk o s = true) (hgeom : geomAllOk o s = true) : extra s = true := by
  have hs0 := allSign3_eq_true (allSign3_eq_true (allSign3_eq_true (allSign3_eq_true
    hsearch s.s01) s.s02) s.s03) s.s04
  simp only [h0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hs0
  have hs1 := allSign3_eq_true (allSign3_eq_true (allSign3_eq_true hs0 s.s12) s.s13) s.s14
  simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hs1
  have hs2 := allSign3_eq_true (allSign3_eq_true hs1 s.s23) s.s24
  simp only [h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hs2
  have hs3 := allSign3_eq_true hs2 s.s34
  simpa only [h3, h4, hkla, hgeom, Bool.not_true, Bool.false_or, Bool.false_eq_true,
    ↓reduceIte] using hs3

private noncomputable def sign3OfReal (x : ℝ) : Sign3 :=
  if x < 0 then .neg else if 0 < x then .pos else .zero

private lemma sign3OfReal_eq_neg {x : ℝ} : sign3OfReal x = .neg ↔ x < 0 := by
  unfold sign3OfReal; split_ifs with h1 <;> simp [h1]

private lemma sign3OfReal_eq_pos {x : ℝ} : sign3OfReal x = .pos ↔ 0 < x := by
  unfold sign3OfReal; split_ifs <;> simp <;> linarith

private lemma sign3OfReal_eq_zero {x : ℝ} : sign3OfReal x = .zero ↔ x = 0 := by
  unfold sign3OfReal; split_ifs <;> simp <;> linarith

private lemma sign3OfReal_isNonneg {x : ℝ} : (sign3OfReal x).isNonneg = true ↔ 0 ≤ x := by
  unfold sign3OfReal Sign3.isNonneg; split_ifs <;> simp <;> linarith

private lemma sign3OfReal_isNonpos {x : ℝ} : (sign3OfReal x).isNonpos = true ↔ x ≤ 0 := by
  unfold sign3OfReal Sign3.isNonpos; split_ifs <;> simp <;> linarith

private lemma sign3OfReal_neg (x : ℝ) : sign3OfReal (-x) = (sign3OfReal x).negate := by
  unfold sign3OfReal Sign3.negate; split_ifs <;> first | rfl | linarith

private lemma sign3OfReal_mul (x y : ℝ) :
    sign3OfReal (x * y) = (sign3OfReal x).mul (sign3OfReal y) := by
  have hm0 : ∀ s : Sign3, s.mul .zero = .zero := fun s ↦ by cases s <;> rfl
  have h0m : ∀ s : Sign3, Sign3.zero.mul s = .zero := fun s ↦ by cases s <;> rfl
  rcases lt_trichotomy x 0 with hx | rfl | hx <;> rcases lt_trichotomy y 0 with hy | rfl | hy <;>
    first
      | simp [hm0, h0m, sign3OfReal_eq_zero.mpr rfl]
      | simp [sign3OfReal_eq_pos.mpr (mul_pos_of_neg_of_neg hx hy),
          sign3OfReal_eq_neg.mpr hx, sign3OfReal_eq_neg.mpr hy, Sign3.mul]
      | simp [sign3OfReal_eq_neg.mpr (mul_neg_of_neg_of_pos hx hy),
          sign3OfReal_eq_neg.mpr hx, sign3OfReal_eq_pos.mpr hy, Sign3.mul]
      | simp [sign3OfReal_eq_neg.mpr (mul_neg_of_pos_of_neg hx hy),
          sign3OfReal_eq_pos.mpr hx, sign3OfReal_eq_neg.mpr hy, Sign3.mul]
      | simp [sign3OfReal_eq_pos.mpr (mul_pos hx hy),
          sign3OfReal_eq_pos.mpr hx, sign3OfReal_eq_pos.mpr hy, Sign3.mul]

private noncomputable def oTableOf (p : Fin 5 → EuclideanSpace ℝ (Fin 2)) : OTable :=
  let f := fun i j k ↦ sign3OfReal (orient2D (p i) (p j) (p k))
  ⟨f 0 1 2, f 0 1 3, f 0 1 4, f 0 2 3, f 0 2 4, f 0 3 4, f 1 2 3, f 1 2 4, f 1 3 4, f 2 3 4⟩

private lemma oTableOf_get (p : Fin 5 → EuclideanSpace ℝ (Fin 2)) (i j k : Fin 5) :
    (oTableOf p).get i j k = sign3OfReal (orient2D (p i) (p j) (p k)) := by
  have hs : ∀ {a b c : Fin 5}, a < b → b < c →
      (oTableOf p).getSorted a b c = sign3OfReal (orient2D (p a) (p b) (p c)) :=
    fun {a b c} hab hbc ↦ by
      fin_cases a <;> fin_cases b <;> fin_cases c <;>
        first | rfl | exact absurd hab (by decide) | exact absurd hbc (by decide)
  unfold OTable.get
  split_ifs with heq hij hjk hik hik2 hjk2
  · simp only [Bool.or_eq_true, beq_iff_eq] at heq
    rcases heq with (rfl | rfl) | rfl <;>
      simp [orient2D_self_left, orient2D_self_mid, orient2D_self_right, sign3OfReal_eq_zero.mpr rfl]
  · exact hs hij hjk
  all_goals simp only [Bool.or_eq_true, beq_iff_eq, not_or] at heq
  · rw [hs hik (lt_of_le_of_ne (not_lt.mp hjk) (Ne.symm heq.1.2)), ← sign3OfReal_neg]
    congr 1; simp only [orient2D_def]; ring
  · rw [hs (lt_of_le_of_ne (not_lt.mp hik) (Ne.symm heq.2)) hij]
    congr 1; simp only [orient2D_def]; ring
  · rw [hs (lt_of_le_of_ne (not_lt.mp hij) (Ne.symm heq.1.1)) hik2, ← sign3OfReal_neg]
    congr 1; simp only [orient2D_def]; ring
  · rw [hs hjk2 (lt_of_le_of_ne (not_lt.mp hik2) (Ne.symm heq.2))]
    congr 1; simp only [orient2D_def]; ring
  · rw [hs (lt_of_le_of_ne (not_lt.mp hjk2) (Ne.symm heq.1.2))
      (lt_of_le_of_ne (not_lt.mp hij) (Ne.symm heq.1.1)), ← sign3OfReal_neg]
    congr 1; simp only [orient2D_def]; ring

private noncomputable def sTableOf (S : Fin 5 → Fin 5 → ℝ) : STable :=
  let f := fun i j ↦ sign3OfReal (S i j)
  ⟨f 0 1, f 0 2, f 0 3, f 0 4, f 1 2, f 1 3, f 1 4, f 2 3, f 2 4, f 3 4⟩

private lemma sTableOf_get {S : Fin 5 → Fin 5 → ℝ} (hS : ∀ i j, S i j = S j i)
    {i j : Fin 5} (hij : i ≠ j) : (sTableOf S).get i j = sign3OfReal (S i j) := by
  have hs : ∀ {a b : Fin 5}, a < b →
      (match a, b with
      | 0, 1 => (sTableOf S).s01 | 0, 2 => (sTableOf S).s02 | 0, 3 => (sTableOf S).s03
      | 0, 4 => (sTableOf S).s04 | 1, 2 => (sTableOf S).s12 | 1, 3 => (sTableOf S).s13
      | 1, 4 => (sTableOf S).s14 | 2, 3 => (sTableOf S).s23 | 2, 4 => (sTableOf S).s24
      | 3, 4 => (sTableOf S).s34 | _, _ => .zero) = sign3OfReal (S a b) := fun {a b} hab ↦ by
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)
  unfold STable.get; split_ifs with heq hlt
  · exact absurd (beq_iff_eq.mp heq) hij
  · exact hs hlt
  · rw [hs (lt_of_le_of_ne (not_lt.mp hlt) hij.symm), hS j i]

end DiscreteSignEngine

section PlanarDistancesAndCC

/-- Order-reversing characterization of `1 / r ^ 3 - z ≤ 1 / r' ^ 3 - z` for positive radii. -/
lemma S_le_iff {r1 r2 z : ℝ} (h1 : 0 < r1) (h2 : 0 < r2) :
    1 / r1 ^ 3 - z ≤ 1 / r2 ^ 3 - z ↔ r2 ≤ r1 := by
  have hp1 : 0 < r1 ^ 3 := pow_pos h1 3; have hp2 : 0 < r2 ^ 3 := pow_pos h2 3
  rw [sub_le_sub_iff_right, one_div_le_one_div hp1 hp2]
  exact ⟨fun h ↦ by
    by_contra hlt; push Not at hlt
    exact (pow_lt_pow_left₀ hlt h1.le (by norm_num : 3 ≠ 0)).not_ge h,
    fun h ↦ pow_le_pow_left₀ h2.le h 3⟩

/-- Strict order-reversing characterization of `1 / r ^ 3 - z < 1 / r' ^ 3 - z` for positive
radii. -/
lemma S_lt_iff {r1 r2 z : ℝ} (h1 : 0 < r1) (h2 : 0 < r2) :
    1 / r1 ^ 3 - z < 1 / r2 ^ 3 - z ↔ r2 < r1 := by
  have hp1 : 0 < r1 ^ 3 := pow_pos h1 3; have hp2 : 0 < r2 ^ 3 := pow_pos h2 3
  rw [sub_lt_sub_iff_right, one_div_lt_one_div hp1 hp2]
  exact ⟨fun h ↦ by
    by_contra hle; push Not at hle
    exact (pow_le_pow_left₀ h1.le hle 3).not_gt h,
    fun h ↦ pow_lt_pow_left₀ h h2.le (by norm_num : 3 ≠ 0)⟩

private lemma orient2D_affine_func (a b : EuclideanSpace ℝ (Fin 2)) :
    ∃ (c₀ : ℝ) (φ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ),
      ∀ x : EuclideanSpace ℝ (Fin 2), orient2D a b x = c₀ + φ x := by
  let φ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ (b 0 - a 0) * x 1 - (b 1 - a 1) * x 0
      map_add' := fun x y ↦ by simp only [PiLp.add_apply]; ring
      map_smul' := fun r x ↦ by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  refine ⟨-((b 0 - a 0) * a 1 - (b 1 - a 1) * a 0), φ, fun x ↦ ?_⟩
  simp only [orient2D_def, φ, LinearMap.coe_mk, AddHom.coe_mk]; ring

/-- Any affine function $x \mapsto \mathrm{orient2D}(a, b, x)$ lies in the left kernel of
$Z(m, p, \lambda)$ for a planar central configuration $p$. -/
lemma affine_vecMul_shiftedWintnerConley_eq_zero
    {m : Fin 5 → ℝ} (hm : totalMass m ≠ 0)
    {p : Fin 5 → EuclideanSpace ℝ (Fin 2)} {lam : ℝ}
    (hp : IsCentralConfigWith m p lam) (a b : EuclideanSpace ℝ (Fin 2)) :
    (fun i ↦ orient2D a b (p i)) ᵥ* shiftedWintnerConley m p lam = 0 := by
  obtain ⟨c₀, φ, hφ⟩ := orient2D_affine_func a b
  have hsplit : (fun i ↦ orient2D a b (p i)) =
      c₀ • (fun _ : Fin 5 ↦ (1 : ℝ)) + (fun i ↦ φ (p i)) := by ext i; simp [hφ]
  rw [hsplit, Matrix.add_vecMul, Matrix.smul_vecMul, ones_vecMul_shiftedWintnerConley hm,
    ((isCentralConfigWith_iff_vecMul_shiftedWintnerConley hm).mp hp).2 φ, smul_zero, add_zero]

private lemma canSumZero4_of_pos_comb {c0 c1 c2 c3 t0 t1 t2 t3 : ℝ}
    (hc0 : 0 < c0) (hc1 : 0 < c1) (hc2 : 0 < c2) (hc3 : 0 < c3)
    (hsum : c0 * t0 + c1 * t1 + c2 * t2 + c3 * t3 = 0) :
    canSumZero4 (sign3OfReal t0) (sign3OfReal t1) (sign3OfReal t2) (sign3OfReal t3) = true := by
  unfold canSumZero4
  by_cases h0 : t0 = 0 ∧ t1 = 0 ∧ t2 = 0 ∧ t3 = 0
  · simp [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, sign3OfReal_eq_zero.mpr rfl]
  · have hpos : 0 < t0 ∨ 0 < t1 ∨ 0 < t2 ∨ 0 < t3 := by
      by_contra hle; push Not at hle
      exact h0 ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    have hneg : t0 < 0 ∨ t1 < 0 ∨ t2 < 0 ∨ t3 < 0 := by
      by_contra hge; push Not at hge
      exact h0 ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    have hp : (sign3OfReal t0 == .pos || sign3OfReal t1 == .pos ||
        sign3OfReal t2 == .pos || sign3OfReal t3 == .pos) = true := by
      rcases hpos with h | h | h | h <;> simp [sign3OfReal_eq_pos.mpr h]
    have hn : (sign3OfReal t0 == .neg || sign3OfReal t1 == .neg ||
        sign3OfReal t2 == .neg || sign3OfReal t3 == .neg) = true := by
      rcases hneg with h | h | h | h <;> simp [sign3OfReal_eq_neg.mpr h]
    simp [hp, hn]

private lemma canSumZero3_of_pos_comb {c0 c1 c2 t0 t1 t2 : ℝ}
    (hc0 : 0 < c0) (hc1 : 0 < c1) (hc2 : 0 < c2)
    (hsum : c0 * t0 + c1 * t1 + c2 * t2 = 0) :
    canSumZero3 (sign3OfReal t0) (sign3OfReal t1) (sign3OfReal t2) = true := by
  have h4 := canSumZero4_of_pos_comb hc0 hc1 hc2 zero_lt_one (t0 := t0) (t1 := t1) (t2 := t2)
    (t3 := 0) (by linarith)
  rw [sign3OfReal_eq_zero.mpr rfl] at h4
  revert h4
  cases sign3OfReal t0 <;> cases sign3OfReal t1 <;> cases sign3OfReal t2 <;> decide

private lemma fin5_erase_eq_four {v a b c d : Fin 5}
    (hva : v ≠ a) (hvb : v ≠ b) (hvc : v ≠ c) (hvd : v ≠ d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Finset.univ.erase v = ({a, b, c, d} : Finset (Fin 5)) := by
  refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      exact Finset.mem_erase.mpr
        ⟨by simp [hva.symm, hvb.symm, hvc.symm, hvd.symm], Finset.mem_univ _⟩
  · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]),
      Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton]

private lemma cc_canSumZero3_of_line
    {m : Fin 5 → ℝ} (hm : ∀ k, 0 < m k) {p : Fin 5 → EuclideanSpace ℝ (Fin 2)} {lam : ℝ}
    (hp : IsCentralConfigWith m p lam) {v k a b c : Fin 5}
    (hva : v ≠ a) (hvb : v ≠ b) (hvc : v ≠ c) (hka : k ≠ a) (hkb : k ≠ b) (hkc : k ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hvk : v ≠ k) :
    let S : Fin 5 → Fin 5 → ℝ := fun i j ↦ 1 / ‖p i - p j‖ ^ 3 - lam / totalMass m
    canSumZero3
      ((sign3OfReal (S v a)).mul (sign3OfReal (orient2D (p v) (p k) (p a))))
      ((sign3OfReal (S v b)).mul (sign3OfReal (orient2D (p v) (p k) (p b))))
      ((sign3OfReal (S v c)).mul (sign3OfReal (orient2D (p v) (p k) (p c)))) = true := by
  intro S
  have hM : totalMass m ≠ 0 := totalMass_ne_zero (by decide) hm
  have h0 := congr_fun (affine_vecMul_shiftedWintnerConley_eq_zero hM hp (p v) (p k)) v
  rw [vecMul_shiftedWintnerConley_apply hM, Pi.zero_apply,
    fin5_erase_eq_four hvk hva hvb hvc hka hkb hkc hab hac hbc] at h0
  simp only [Finset.mem_insert, Finset.mem_singleton, hka, hkb, hkc, hab, hac, hbc, or_self,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, orient2D_self_mid,
    orient2D_self_right, mul_zero, zero_sub, mul_neg] at h0
  rw [← sign3OfReal_mul, ← sign3OfReal_mul, ← sign3OfReal_mul]
  exact canSumZero3_of_pos_comb (hm a) (hm b) (hm c) (by linarith)

private lemma cc_canSumZero4_of_hull_vertex
    {m : Fin 5 → ℝ} (hm : ∀ k, 0 < m k) {p : Fin 5 → EuclideanSpace ℝ (Fin 2)} {lam : ℝ}
    (hp : IsCentralConfigWith m p lam) {v a b c d : Fin 5}
    (hva : v ≠ a) (hvb : v ≠ b) (hvc : v ≠ c) (hvd : v ≠ d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {k₁ k₂ : Fin 5}
    (hpos : ∀ j : Fin 5, j ≠ v →
      0 < orient2D (p v) (p k₁) (p j) + orient2D (p k₂) (p v) (p j)) :
    let S : Fin 5 → Fin 5 → ℝ := fun i j ↦ 1 / ‖p i - p j‖ ^ 3 - lam / totalMass m
    canSumZero4 (sign3OfReal (S v a)) (sign3OfReal (S v b))
      (sign3OfReal (S v c)) (sign3OfReal (S v d)) = true := by
  intro S
  let L : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ orient2D (p v) (p k₁) x + orient2D (p k₂) (p v) x
  have hM : totalMass m ≠ 0 := totalMass_ne_zero (by decide) hm
  have hZ1 := congr_fun (affine_vecMul_shiftedWintnerConley_eq_zero hM hp (p v) (p k₁)) v
  have hZ2 := congr_fun (affine_vecMul_shiftedWintnerConley_eq_zero hM hp (p k₂) (p v)) v
  rw [vecMul_shiftedWintnerConley_apply hM, Pi.zero_apply] at hZ1 hZ2
  have hsum_L : ∑ j ∈ Finset.univ.erase v, m j * S v j * L (p j) = 0 := by
    have hsplit : ∑ j ∈ Finset.univ.erase v, m j * S v j * L (p j) =
        -(∑ j ∈ Finset.univ.erase v, m j * S v j *
            (orient2D (p v) (p k₁) (p v) - orient2D (p v) (p k₁) (p j))) -
        (∑ j ∈ Finset.univ.erase v, m j * S v j *
            (orient2D (p k₂) (p v) (p v) - orient2D (p k₂) (p v) (p j))) := by
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [L]; rw [orient2D_self_mid, orient2D_self_right]; ring
    rw [hsplit, hZ1, hZ2]; ring
  rw [fin5_erase_eq_four hva hvb hvc hvd hab hac had hbc hbd hcd] at hsum_L
  simp only [Finset.mem_insert, Finset.mem_singleton, hab, hac, had, hbc, hbd, hcd, or_self,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton] at hsum_L
  exact canSumZero4_of_pos_comb (mul_pos (hm a) (hpos a hva.symm))
    (mul_pos (hm b) (hpos b hvb.symm)) (mul_pos (hm c) (hpos c hvc.symm))
    (mul_pos (hm d) (hpos d hvd.symm)) (by linarith)

private lemma mem_convexHull_triple_coords {a b c x : EuclideanSpace ℝ (Fin 2)}
    (ho : 0 < orient2D a b c)
    (hmem : x ∈ convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ t0 t1 t2 : ℝ, 0 ≤ t0 ∧ 0 ≤ t1 ∧ 0 ≤ t2 ∧ t0 + t1 + t2 = 1 ∧
      t0 = orient2D b c x / orient2D a b c ∧ t1 = orient2D c a x / orient2D a b c ∧
      t2 = orient2D a b x / orient2D a b c ∧ x = t0 • a + t1 • b + t2 • c := by
  have htri := (mem_convexHull_triple_iff_orient2D_nonneg ho).mp hmem
  have hD : orient2D a b c ≠ 0 := ho.ne'
  refine ⟨orient2D b c x / orient2D a b c, orient2D c a x / orient2D a b c,
    orient2D a b x / orient2D a b c, div_nonneg htri.1 ho.le, div_nonneg htri.2.1 ho.le,
    div_nonneg htri.2.2 ho.le, ?_, rfl, rfl, rfl, ?_⟩
  · field_simp [hD]; exact orient2D_sum_triangle a b c x
  · ext k; rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hD]; simp only [orient2D_def]; ring

private lemma e2_ext {a b : EuclideanSpace ℝ (Fin 2)} (h0 : a 0 = b 0) (h1 : a 1 = b 1) :
    a = b := by ext i; fin_cases i <;> assumption

private lemma orient2D_eq_zero_of_norm_add_vec {u v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ≠ 0) (heq : ‖u + v‖ = ‖u‖ + ‖v‖) : u 0 * v 1 - u 1 * v 0 = 0 := by
  have hin : inner ℝ u v = ‖u‖ * ‖v‖ := by
    have h1 := norm_add_sq_real u v; rw [heq] at h1; linarith
  have hcol : ‖‖v‖ • u - ‖u‖ • v‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (norm_nonneg _), inner_smul_left, inner_smul_right, hin]
    simp only [conj_trivial]; ring
  have hlin : ‖v‖ • u = ‖u‖ • v := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hcol))
  have hc0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hlin
  have hc1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hlin
  simp only [PiLp.smul_apply, smul_eq_mul] at hc0 hc1
  have h0 : ‖v‖ * (u 0 * v 1 - u 1 * v 0) = 0 := by linear_combination v 1 * hc0 - v 0 * hc1
  exact (mul_eq_zero.mp h0).resolve_left (norm_ne_zero_iff.mpr hv)

/-- In a strictly convex quadrilateral `(a, b, c, d)`, the sum of the two diagonals exceeds the
sum of either pair of opposite sides. -/
lemma cross_quad_dist_ineq {a b c d : EuclideanSpace ℝ (Fin 2)}
    (ho1 : 0 < orient2D a b c) (ho2 : 0 < orient2D b c d)
    (ho3 : 0 < orient2D c d a) (ho4 : 0 < orient2D d a b) :
    ‖a - b‖ + ‖c - d‖ < ‖a - c‖ + ‖b - d‖ ∧
      ‖b - c‖ + ‖d - a‖ < ‖a - c‖ + ‖b - d‖ := by
  let α : ℝ := orient2D d a b; let β : ℝ := orient2D b c d
  have hαβ : 0 < α + β := add_pos ho4 ho2
  let X : EuclideanSpace ℝ (Fin 2) := (β / (α + β)) • a + (α / (α + β)) • c
  have hX_ac : X ∈ segment ℝ a c := ⟨β / (α + β), α / (α + β), div_nonneg ho2.le hαβ.le,
    div_nonneg ho4.le hαβ.le, by field_simp [hαβ.ne']; ring, rfl⟩
  let u : ℝ := orient2D c d a; let v : ℝ := orient2D a b c
  have huv_eq : u + v = α + β := by simp only [u, v, α, β, orient2D_def]; ring
  have hX_bd : X ∈ segment ℝ b d := by
    refine ⟨u / (u + v), v / (u + v), div_nonneg ho3.le (huv_eq ▸ hαβ).le,
      div_nonneg ho1.le (huv_eq ▸ hαβ).le, by field_simp [(huv_eq ▸ hαβ).ne'], ?_⟩
    rw [huv_eq]; refine e2_ext ?_ ?_ <;>
      · simp only [X, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hαβ.ne']; simp only [u, v, α, β, orient2D_def]; ring
  have hseg_sum : ∀ {x p q : EuclideanSpace ℝ (Fin 2)},
      x ∈ segment ℝ p q → ‖p - x‖ + ‖x - q‖ = ‖p - q‖ := by
    rintro x p q ⟨s, t, hs, ht, hst, rfl⟩
    rw [show p - (s • p + t • q) = t • (p - q) by nth_rw 1 [← one_smul ℝ p]; rw [← hst]; module,
      show (s • p + t • q) - q = s • (p - q) by nth_rw 2 [← one_smul ℝ q]; rw [← hst]; module,
      norm_smul, norm_smul, Real.norm_of_nonneg ht, Real.norm_of_nonneg hs,
      ← add_mul, add_comm t s, hst, one_mul]
  have h_ac := hseg_sum hX_ac; have h_bd := hseg_sum hX_bd
  have htri_strict : ∀ {p q r : EuclideanSpace ℝ (Fin 2)},
      orient2D p q r ≠ 0 → ‖p - q‖ < ‖p - r‖ + ‖r - q‖ := fun {p q r} ho ↦ by
    refine lt_of_le_of_ne (by simpa using norm_add_le (p - r) (r - q)) fun heq ↦ ho ?_
    have hrq : r - q ≠ 0 := sub_ne_zero.mpr fun h ↦ by subst h; simp at ho
    have h0 := orient2D_eq_zero_of_norm_add_vec (u := p - r) (v := r - q) hrq
      (by rw [sub_add_sub_cancel, heq])
    simp only [PiLp.sub_apply] at h0; simp only [orient2D_def]; linarith
  have h_ab := htri_strict (p := a) (q := b) (r := X) <| by
    have h : orient2D a b X = (α / (α + β)) * orient2D a b c := by
      dsimp only [X]
      rw [orient2D_comb2 (by field_simp [hαβ.ne']; ring), orient2D_self_mid, mul_zero, zero_add]
    rw [h]; exact mul_ne_zero (div_pos ho4 hαβ).ne' ho1.ne'
  have h_bc := htri_strict (p := b) (q := c) (r := X) <| by
    have h : orient2D b c X = (β / (α + β)) * orient2D b c a := by
      dsimp only [X]
      rw [orient2D_comb2 (by field_simp [hαβ.ne']; ring), orient2D_self_right, mul_zero, add_zero]
    rw [h, ← orient2D_cyclic a b c]; exact mul_ne_zero (div_pos ho2 hαβ).ne' ho1.ne'
  have h_cd : ‖c - d‖ ≤ ‖c - X‖ + ‖X - d‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (c - X) (X - d)
  have h_da : ‖d - a‖ ≤ ‖d - X‖ + ‖X - a‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (d - X) (X - a)
  rw [norm_sub_rev X b] at h_ab; rw [norm_sub_rev c X] at h_cd
  rw [norm_sub_rev d X, norm_sub_rev X a] at h_da
  exact ⟨by linarith, by linarith⟩

/-- In a strictly convex quadrilateral `(a, b, c, d)`, both diagonals cannot simultaneously have
`S ≥ 0` while a pair of opposite sides has `S ≤ 0` (expressed via `nS = -S`). -/
lemma cross_quad_neg_S {lam M : ℝ} {a b c d : EuclideanSpace ℝ (Fin 2)}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ho1 : 0 < orient2D a b c) (ho2 : 0 < orient2D b c d)
    (ho3 : 0 < orient2D c d a) (ho4 : 0 < orient2D d a b) :
    let nS := fun x y : EuclideanSpace ℝ (Fin 2) ↦ lam / M - 1 / ‖x - y‖ ^ 3
    ¬ (nS a c ≤ nS a b ∧ nS b d ≤ nS c d) ∧ ¬ (nS a c ≤ nS c d ∧ nS b d ≤ nS a b) ∧
      ¬ (nS a c ≤ nS b c ∧ nS b d ≤ nS d a) ∧ ¬ (nS a c ≤ nS d a ∧ nS b d ≤ nS b c) := by
  intro nS
  have hdist := cross_quad_dist_ineq ho1 ho2 ho3 ho4
  have hle : ∀ x y u v : EuclideanSpace ℝ (Fin 2), x ≠ y → u ≠ v →
      nS x y ≤ nS u v → ‖x - y‖ ≤ ‖u - v‖ := fun x y u v hxy huv h ↦ by
    rw [← S_le_iff (z := lam / M) (norm_pos_iff.mpr (sub_ne_zero.mpr huv))
      (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))]; dsimp only [nS] at h; linarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro ⟨h1, h2⟩ <;> first
    | (have := hle a c a b hac hab h1; have := hle b d c d hbd hcd h2; linarith [hdist.1])
    | (have := hle a c c d hac hcd h1; have := hle b d a b hbd hab h2; linarith [hdist.1])
    | (have := hle a c b c hac hbc h1; have := hle b d d a hbd had.symm h2; linarith [hdist.2])
    | (have := hle a c d a hac had.symm h1; have := hle b d b c hbd hbc h2; linarith [hdist.2])

private lemma norm_lt_max_of_mem_convexHull_triple
    {a b c x : EuclideanSpace ℝ (Fin 2)} (ho : 0 < orient2D a b c)
    (hmem : x ∈ convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))))
    (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) : ‖x - a‖ < max ‖b - a‖ ‖c - a‖ := by
  obtain ⟨t0, t1, t2, ht0, ht1, ht2, htsum, _, _, _, hx_eq⟩ := mem_convexHull_triple_coords ho hmem
  have hsub : x - a = t1 • (b - a) + t2 • (c - a) := by
    calc x - a = (t0 • a + t1 • b + t2 • c) - (t0 + t1 + t2) • a := by rw [hx_eq, htsum, one_smul]
      _ = t1 • (b - a) + t2 • (c - a) := by module
  have hle : ‖x - a‖ ≤ (t1 + t2) * max ‖b - a‖ ‖c - a‖ := by
    calc ‖x - a‖ = ‖t1 • (b - a) + t2 • (c - a)‖ := by rw [hsub]
      _ ≤ ‖t1 • (b - a)‖ + ‖t2 • (c - a)‖ := norm_add_le _ _
      _ = t1 * ‖b - a‖ + t2 * ‖c - a‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ht1, Real.norm_of_nonneg ht2]
      _ ≤ (t1 + t2) * max ‖b - a‖ ‖c - a‖ := by
          nlinarith [le_max_left ‖b - a‖ ‖c - a‖, le_max_right ‖b - a‖ ‖c - a‖]
  have hM_pos : 0 < max ‖b - a‖ ‖c - a‖ := lt_of_lt_of_le
    (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by subst h; simp at ho)) (le_max_left _ _)
  rcases eq_or_lt_of_le ht0 with ht0_eq | ht0_pos
  · have ht12 : t1 + t2 = 1 := by linarith
    have ht1_pos : 0 < t1 := lt_of_le_of_ne ht1 fun h1 ↦
      hxc (by rw [hx_eq, ← ht0_eq, ← h1, show t2 = 1 by linarith]; simp)
    have ht2_pos : 0 < t2 := lt_of_le_of_ne ht2 fun h2 ↦
      hxb (by rw [hx_eq, ← ht0_eq, ← h2, show t1 = 1 by linarith]; simp)
    rw [ht12, one_mul] at hle; refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hca : c - a ≠ 0 := sub_ne_zero.mpr fun h ↦ by subst h; simp at ho
    have heq_norm : ‖t1 • (b - a) + t2 • (c - a)‖ = ‖t1 • (b - a)‖ + ‖t2 • (c - a)‖ := by
      rw [← hsub, heq, norm_smul, norm_smul, Real.norm_of_nonneg ht1, Real.norm_of_nonneg ht2]
      have h1 := mul_le_mul_of_nonneg_left (le_max_left ‖b - a‖ ‖c - a‖) ht1
      have h2 := mul_le_mul_of_nonneg_left (le_max_right ‖b - a‖ ‖c - a‖) ht2
      nlinarith [norm_add_le (t1 • (b - a)) (t2 • (c - a)), hsub ▸ heq,
        show ‖t1 • (b - a)‖ = t1 * ‖b - a‖ by rw [norm_smul, Real.norm_of_nonneg ht1],
        show ‖t2 • (c - a)‖ = t2 * ‖c - a‖ by rw [norm_smul, Real.norm_of_nonneg ht2]]
    have h0 := orient2D_eq_zero_of_norm_add_vec (smul_ne_zero ht2_pos.ne' hca) heq_norm
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h0
    have hmul : t1 * t2 * orient2D a b c = 0 := by simp only [orient2D_def]; linear_combination h0
    exact ho.ne' ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero ht1_pos.ne' ht2_pos.ne'))
  · calc ‖x - a‖ ≤ (t1 + t2) * max ‖b - a‖ ‖c - a‖ := hle
      _ < 1 * max ‖b - a‖ ‖c - a‖ := mul_lt_mul_of_pos_right (by linarith) hM_pos
      _ = max ‖b - a‖ ‖c - a‖ := one_mul _

private lemma norm_lt_of_mem_segment {a b x : EuclideanSpace ℝ (Fin 2)}
    (hmem : x ∈ segment ℝ a b) (hxa : x ≠ a) (hxb : x ≠ b) :
    ‖x - a‖ < ‖b - a‖ ∧ ‖x - b‖ < ‖b - a‖ := by
  rcases hmem with ⟨s, t, hs, ht, hst, rfl⟩
  have hs_pos : 0 < s := lt_of_le_of_ne hs fun h ↦
    hxb (by rw [← h, show t = 1 by linarith]; simp)
  have ht_pos : 0 < t := lt_of_le_of_ne ht fun h ↦
    hxa (by rw [← h, show s = 1 by linarith]; simp)
  have hab : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦
    hxa (by rw [h, ← add_smul, hst, one_smul]))
  rw [show (s • a + t • b) - a = t • (b - a) by nth_rw 2 [← one_smul ℝ a]; rw [← hst]; module,
    show (s • a + t • b) - b = s • (a - b) by nth_rw 2 [← one_smul ℝ b]; rw [← hst]; module,
    norm_smul, norm_smul, Real.norm_of_nonneg ht, Real.norm_of_nonneg hs, norm_sub_rev a b]
  exact ⟨by nlinarith, by nlinarith⟩

private lemma not_mem_convexHull_triple_of_le_dist
    {a b c x y : EuclideanSpace ℝ (Fin 2)} (ho : 0 < orient2D a b c) (hxy : x ≠ y)
    (ha : ‖y - a‖ ≤ ‖x - a‖) (hb : ‖y - b‖ ≤ ‖x - b‖) (hc : ‖y - c‖ ≤ ‖x - c‖) :
    x ∉ convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hmem
  obtain ⟨t0, t1, t2, ht0, ht1, ht2, htsum, _, _, _, hx_eq⟩ := mem_convexHull_triple_coords ho hmem
  have hdiff : ∀ v : EuclideanSpace ℝ (Fin 2), ‖y - v‖ ≤ ‖x - v‖ →
      ‖y‖ ^ 2 - ‖x‖ ^ 2 - 2 * inner ℝ (y - x) v ≤ 0 := fun v hv ↦ by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hv 2
    rw [norm_sub_sq_real, norm_sub_sq_real] at hsq; rw [inner_sub_left]; linarith
  have h0 := mul_nonpos_of_nonneg_of_nonpos ht0 (hdiff a ha)
  have h1 := mul_nonpos_of_nonneg_of_nonpos ht1 (hdiff b hb)
  have h2 := mul_nonpos_of_nonneg_of_nonpos ht2 (hdiff c hc)
  have hin : inner ℝ (y - x) x =
      t0 * inner ℝ (y - x) a + t1 * inner ℝ (y - x) b + t2 * inner ℝ (y - x) c := by
    nth_rw 2 [hx_eq]
    rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right]
  have hin_self : inner ℝ (y - x) x = inner ℝ y x - ‖x‖ ^ 2 := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
  have hpos_sq : 0 < ‖y - x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm))
  have hnorm_eq : (t0 + t1 + t2) * (‖y‖ ^ 2 - ‖x‖ ^ 2) = ‖y‖ ^ 2 - ‖x‖ ^ 2 := by rw [htsum, one_mul]
  rw [norm_sub_sq_real] at hpos_sq; linarith

end PlanarDistancesAndCC

section BridgeAndElimination

private lemma not_and2_eq_true {a b : Bool} : (!(a && b)) = true ↔ ¬ (a = true ∧ b = true) := by
  cases a <;> cases b <;> decide

private lemma not_and3_eq_true {a b c : Bool} :
    (!(a && b && c)) = true ↔ ¬ (a = true ∧ b = true ∧ c = true) := by
  cases a <;> cases b <;> cases c <;> decide

private lemma not_and4_eq_true {a b c d : Bool} :
    (!(a && b && c && d)) = true ↔ ¬ (a = true ∧ b = true ∧ c = true ∧ d = true) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private lemma not_and6_eq_true {a b c d e f : Bool} :
    (!(a && b && c && d && e && f)) = true ↔
      ¬ (a = true ∧ b = true ∧ c = true ∧ d = true ∧ e = true ∧ f = true) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

private lemma klaPairOk_of {p : Fin 5 → EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    (hkla : IsKLAPlanarFive p z) (e a b c d : Fin 5)
    (hea : e ≠ a) (heb : e ≠ b) (hec : e ≠ c) (hed : e ≠ d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    klaPairOk (oTableOf p) (sTableOf fun i j ↦ 1 / ‖p i - p j‖ ^ 3 - z) e a b c d = true := by
  let S : Fin 5 → Fin 5 → ℝ := fun i j ↦ 1 / ‖p i - p j‖ ^ 3 - z
  have hS : ∀ i j, S i j = S j i := fun i j ↦ by dsimp [S]; rw [norm_sub_rev]
  obtain ⟨hpos_neg, hzero1, hzero2⟩ := hkla hea heb hec hed hab hac had hbc hbd hcd
  unfold klaPairOk; dsimp only
  rw [oTableOf_get, oTableOf_get, sTableOf_get hS hac, sTableOf_get hS hbd,
    sTableOf_get hS had, sTableOf_get hS hbc, ← sign3OfReal_mul, ← sign3OfReal_mul,
    ← sign3OfReal_mul]
  set o1 := orient2D (p e) (p a) (p b)
  set o2 := orient2D (p e) (p c) (p d)
  set p1 := S a c * S b d
  set p2 := S a d * S b c
  rcases lt_trichotomy (o1 * o2) 0 with ho | ho | ho
  · have hlt := hpos_neg (left_ne_zero_of_mul ho.ne) (right_ne_zero_of_mul ho.ne)
    have hdiff : 0 < p1 - p2 := by by_contra hle; push Not at hle; nlinarith
    rw [sign3OfReal_eq_neg.mpr ho]
    change (!( (sign3OfReal p2).isNonneg && (sign3OfReal p1).isNonpos )) = true
    rw [not_and2_eq_true]; rintro ⟨h1, h2⟩
    have hp2 : 0 ≤ p2 := sign3OfReal_isNonneg.mp h1
    have hp1 : p1 ≤ 0 := sign3OfReal_isNonpos.mp h2
    linarith
  · rw [sign3OfReal_eq_zero.mpr ho]
    by_cases hne : o1 ≠ 0 ∨ o2 ≠ 0
    · have h12 : (sign3OfReal o1 != .zero || sign3OfReal o2 != .zero) = true := by
        rcases hne with h | h <;> simp [sign3OfReal_eq_zero.not.mpr h]
      have heq_p : p1 = p2 := by
        rcases hne with h1 | h2
        · exact sub_eq_zero.mp (hzero1 h1 ((mul_eq_zero.mp ho).resolve_left h1))
        · exact sub_eq_zero.mp (hzero2 ((mul_eq_zero.mp ho).resolve_right h2) h2)
      simp [h12, heq_p]
    · push Not at hne
      simp [hne.1, hne.2, sign3OfReal_eq_zero.mpr rfl]
  · have hlt := hpos_neg (left_ne_zero_of_mul ho.ne') (right_ne_zero_of_mul ho.ne')
    have hdiff : p1 - p2 < 0 := by by_contra hge; push Not at hge; nlinarith
    rw [sign3OfReal_eq_pos.mpr ho]
    change (!( (sign3OfReal p1).isNonneg && (sign3OfReal p2).isNonpos )) = true
    rw [not_and2_eq_true]; rintro ⟨h1, h2⟩
    have hp1 : 0 ≤ p1 := sign3OfReal_isNonneg.mp h1
    have hp2 : p2 ≤ 0 := sign3OfReal_isNonpos.mp h2
    linarith

private lemma klaAllOk_of {p : Fin 5 → EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    (hkla : IsKLAPlanarFive p z) :
    klaAllOk (oTableOf p) (sTableOf fun i j ↦ 1 / ‖p i - p j‖ ^ 3 - z) = true := by
  simp only [klaAllOk, Bool.and_eq_true]; repeat' constructor
  all_goals refine klaPairOk_of hkla _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide

private lemma crossQuadOk_of {p : Fin 5 → EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    (hp_ne : Pairwise (fun i j ↦ p i ≠ p j)) {a b c d : Fin 5}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    crossQuadOk (oTableOf p) (sTableOf fun i j ↦ 1 / ‖p i - p j‖ ^ 3 - z) a b c d = true := by
  let S : Fin 5 → Fin 5 → ℝ := fun i j ↦ 1 / ‖p i - p j‖ ^ 3 - z
  have hS : ∀ i j, S i j = S j i := fun i j ↦ by dsimp [S]; rw [norm_sub_rev]
  unfold crossQuadOk
  rw [oTableOf_get, oTableOf_get, oTableOf_get, oTableOf_get,
    sTableOf_get hS hac, sTableOf_get hS hbd, sTableOf_get hS hab, sTableOf_get hS hcd,
    sTableOf_get hS hbc, sTableOf_get hS had.symm]
  split_ifs with h
  · simp only [Bool.and_eq_true, beq_iff_eq, sign3OfReal_eq_pos, sign3OfReal_isNonneg] at h
    rcases h with ⟨⟨⟨⟨⟨ho1, ho2⟩, ho3⟩, ho4⟩, hac0⟩, hbd0⟩
    have hdist := cross_quad_dist_ineq ho1 ho2 ho3 ho4
    have hle_dist : ∀ {u v w t : Fin 5}, u ≠ v → w ≠ t → 0 ≤ S u v → S w t ≤ 0 →
        ‖p u - p v‖ ≤ ‖p w - p t‖ := fun {u v w t} huv hwt hu hw ↦
      (S_le_iff (z := z) (norm_pos_iff.mpr (sub_ne_zero.mpr (hp_ne hwt)))
        (norm_pos_iff.mpr (sub_ne_zero.mpr (hp_ne huv)))).mp (hw.trans hu)
    rw [Bool.and_eq_true, not_and2_eq_true, not_and2_eq_true]
    refine ⟨?_, ?_⟩ <;> rintro ⟨h1, h2⟩ <;> rw [sign3OfReal_isNonpos] at h1 h2
    · have := hle_dist hac hab hac0 h1; have := hle_dist hbd hcd hbd0 h2; linarith [hdist.1]
    · have := hle_dist hac hbc hac0 h1; have := hle_dist hbd had.symm hbd0 h2; linarith [hdist.2]
  · rfl

private lemma triCheckOk_of {p : Fin 5 → EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    (hp_ne : Pairwise (fun i j ↦ p i ≠ p j)) {a b c x y : Fin 5}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c)
    (hya : y ≠ a) (hyb : y ≠ b) (hyc : y ≠ c) (hxy : x ≠ y) :
    triCheckOk (oTableOf p) (sTableOf fun i j ↦ 1 / ‖p i - p j‖ ^ 3 - z) a b c x y = true := by
  let S : Fin 5 → Fin 5 → ℝ := fun i j ↦ 1 / ‖p i - p j‖ ^ 3 - z
  have hS : ∀ i j, S i j = S j i := fun i j ↦ by dsimp [S]; rw [norm_sub_rev]
  unfold triCheckOk
  rw [oTableOf_get, oTableOf_get, oTableOf_get, oTableOf_get]
  split_ifs with hcond
  · rfl
  · simp only [Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true', not_or] at hcond
    have ho : 0 < orient2D (p a) (p b) (p c) := sign3OfReal_eq_pos.mp (not_not.mp hcond.1.1.1)
    have htri : 0 ≤ orient2D (p b) (p c) (p x) ∧ 0 ≤ orient2D (p c) (p a) (p x) ∧
        0 ≤ orient2D (p a) (p b) (p x) :=
      ⟨sign3OfReal_isNonneg.mp (Bool.eq_true_of_not_eq_false hcond.1.1.2),
        sign3OfReal_isNonneg.mp (Bool.eq_true_of_not_eq_false hcond.1.2),
        sign3OfReal_isNonneg.mp (Bool.eq_true_of_not_eq_false hcond.2)⟩
    have hrot : ∀ {u v w : EuclideanSpace ℝ (Fin 2)},
        ({u, v, w} : Set (EuclideanSpace ℝ (Fin 2))) = {v, w, u} := fun {_ _ _} ↦ by
      ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have hmem := (mem_convexHull_triple_iff_orient2D_nonneg ho).mpr htri
    have hmem2 : p x ∈ convexHull ℝ ({p b, p c, p a} : Set (EuclideanSpace ℝ (Fin 2))) :=
      hrot ▸ hmem
    have hmem3 : p x ∈ convexHull ℝ ({p c, p a, p b} : Set (EuclideanSpace ℝ (Fin 2))) :=
      hrot ▸ hmem2
    rw [sTableOf_get hS hxa, sTableOf_get hS hxb, sTableOf_get hS hxc,
      sTableOf_get hS hab, sTableOf_get hS hac, sTableOf_get hS hbc,
      sTableOf_get hS hbc.symm, sTableOf_get hS hac.symm, sTableOf_get hS hab.symm,
      sTableOf_get hS hya, sTableOf_get hS hyb, sTableOf_get hS hyc]
    have hle_dist : ∀ {u v w t : Fin 5}, u ≠ v → w ≠ t → 0 ≤ S u v → S w t ≤ 0 →
        ‖p u - p v‖ ≤ ‖p w - p t‖ := fun {u v w t} huv hwt hu hw ↦
      (S_le_iff (z := z) (norm_pos_iff.mpr (sub_ne_zero.mpr (hp_ne hwt)))
        (norm_pos_iff.mpr (sub_ne_zero.mpr (hp_ne huv)))).mp (hw.trans hu)
    have hmax_rule : ∀ {u v w : Fin 5}, u ≠ v → u ≠ w → x ≠ u →
        ‖p x - p u‖ < max ‖p v - p u‖ ‖p w - p u‖ →
        (!((sign3OfReal (S x u)).isNonpos && (sign3OfReal (S u v)).isNonneg &&
          (sign3OfReal (S u w)).isNonneg)) = true := fun {u v w} huv huw hxu hlt ↦ by
      rw [not_and3_eq_true]; rintro ⟨h1, h2, h3⟩
      rw [sign3OfReal_isNonpos] at h1; rw [sign3OfReal_isNonneg] at h2 h3
      have hle1 := hle_dist huv hxu h2 h1; have hle2 := hle_dist huw hxu h3 h1
      rw [norm_sub_rev (p u) (p v)] at hle1; rw [norm_sub_rev (p u) (p w)] at hle2
      rcases max_choice ‖p v - p u‖ ‖p w - p u‖ with hm | hm <;> rw [hm] at hlt <;> linarith
    have hsum_rule : ∀ {u v w : Fin 5}, u ≠ w → v ≠ w → x ≠ u → x ≠ v →
        ‖p x - p u‖ + ‖p x - p v‖ < ‖p w - p u‖ + ‖p w - p v‖ →
        (!((sign3OfReal (S x u)).isNonpos && (sign3OfReal (S x v)).isNonpos &&
          (sign3OfReal (S u w)).isNonneg && (sign3OfReal (S v w)).isNonneg)) = true :=
      fun {u v w} huw hvw hxu hxv hlt ↦ by
        rw [not_and4_eq_true]; rintro ⟨h1, h2, h3, h4⟩
        rw [sign3OfReal_isNonpos] at h1 h2; rw [sign3OfReal_isNonneg] at h3 h4
        have := hle_dist huw hxu h3 h1; have := hle_dist hvw hxv h4 h2
        rw [norm_sub_rev (p w) (p u), norm_sub_rev (p w) (p v)] at hlt; linarith
    have hseg_rule : ∀ {u v w : Fin 5}, u ≠ v → x ≠ u → x ≠ v →
        0 < orient2D (p u) (p v) (p w) →
        p x ∈ convexHull ℝ ({p u, p v, p w} : Set (EuclideanSpace ℝ (Fin 2))) →
        (sign3OfReal (orient2D (p u) (p v) (p x)) != .zero ||
          (!((sign3OfReal (S x u)).isNonpos && (sign3OfReal (S u v)).isNonneg) &&
           !((sign3OfReal (S x v)).isNonpos && (sign3OfReal (S u v)).isNonneg))) = true :=
      fun {u v w} huv hxu hxv ho_uvw hmem_uvw ↦ by
        rw [Bool.or_eq_true]
        by_cases hz : orient2D (p u) (p v) (p x) = 0
        · obtain ⟨t0, t1, t2, ht0, ht1, _, htsum, _, _, h2, hx_eq⟩ :=
            mem_convexHull_triple_coords ho_uvw hmem_uvw
          have ht2_0 : t2 = 0 := by rw [h2, hz, zero_div]
          have hmem_seg : p x ∈ segment ℝ (p u) (p v) :=
            ⟨t0, t1, ht0, ht1, by linarith, by rw [hx_eq, ht2_0, zero_smul, add_zero]⟩
          have hlt := norm_lt_of_mem_segment hmem_seg (hp_ne hxu) (hp_ne hxv)
          rw [Bool.and_eq_true, not_and2_eq_true, not_and2_eq_true]
          refine Or.inr ⟨?_, ?_⟩ <;> rintro ⟨h1, h2⟩ <;>
            rw [sign3OfReal_isNonpos] at h1 <;> rw [sign3OfReal_isNonneg] at h2
          · have := hle_dist huv hxu h2 h1
            rw [norm_sub_rev (p v) (p u)] at hlt; linarith [hlt.1]
          · have := hle_dist huv hxv h2 h1
            rw [norm_sub_rev (p v) (p u)] at hlt; linarith [hlt.2]
        · exact Or.inl (bne_iff_ne.mpr (sign3OfReal_eq_zero.not.mpr hz))
    have ho2 : 0 < orient2D (p b) (p c) (p a) := by rw [← orient2D_cyclic]; exact ho
    have ho3 : 0 < orient2D (p c) (p a) (p b) := by rw [← orient2D_cyclic]; exact ho2
    simp only [Bool.and_eq_true]; repeat' constructor
    · exact hmax_rule hab hac hxa
        (norm_lt_max_of_mem_convexHull_triple ho hmem (hp_ne hxa) (hp_ne hxb) (hp_ne hxc))
    · rw [hS a b]
      have hlt := norm_lt_max_of_mem_convexHull_triple ho2 hmem2 (hp_ne hxb) (hp_ne hxc) (hp_ne hxa)
      rw [max_comm] at hlt; exact hmax_rule hab.symm hbc hxb hlt
    · rw [hS a c, hS b c]
      exact hmax_rule hac.symm hbc.symm hxc
        (norm_lt_max_of_mem_convexHull_triple ho3 hmem3 (hp_ne hxc) (hp_ne hxa) (hp_ne hxb))
    · exact hsum_rule hac hbc hxa hxb (sum_dist_lt_of_mem_convexHull_triple hmem3 (hp_ne hxc)
        fun hseg ↦ by linarith [orient2D_segment_eq_zero hseg])
    · exact hsum_rule hab.symm hac.symm hxb hxc (sum_dist_lt_of_mem_convexHull_triple hmem
        (hp_ne hxa) fun hseg ↦ by linarith [orient2D_segment_eq_zero hseg])
    · exact hsum_rule hbc.symm hab hxc hxa (sum_dist_lt_of_mem_convexHull_triple hmem2
        (hp_ne hxb) fun hseg ↦ by linarith [orient2D_segment_eq_zero hseg])
    · exact hseg_rule hab hxa hxb ho hmem
    · exact hseg_rule hbc hxb hxc ho2 hmem2
    · exact hseg_rule hac.symm hxc hxa ho3 hmem3
    · rw [not_and6_eq_true]; rintro ⟨hxa0, hxb0, hxc0, hya0, hyb0, hyc0⟩
      rw [sign3OfReal_isNonpos] at hxa0 hxb0 hxc0
      rw [sign3OfReal_isNonneg] at hya0 hyb0 hyc0
      exact not_mem_convexHull_triple_of_le_dist ho (hp_ne hxy) (hle_dist hya hxa hya0 hxa0)
        (hle_dist hyb hxb hyb0 hxb0) (hle_dist hyc hxc hyc0 hxc0) hmem

private lemma geomAllOk_of {p : Fin 5 → EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    (hp_ne : Pairwise (fun i j ↦ p i ≠ p j)) :
    geomAllOk (oTableOf p) (sTableOf fun i j ↦ 1 / ‖p i - p j‖ ^ 3 - z) = true := by
  have hc := fun {a b c d : Fin 5} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
      (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) ↦
    crossQuadOk_of (z := z) hp_ne hab hac had hbc hbd hcd
  have hcf := fun {a b c d : Fin 5} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
      (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) ↦ show crossFourOk _ _ a b c d = true from by
    simp only [crossFourOk, Bool.and_eq_true]
    exact ⟨⟨hc hab hac had hbc hbd hcd, hc hab had hac hbd hbc hcd.symm⟩,
      hc hac hab had hbc.symm hcd hbd⟩
  have htu := fun {a b c x y : Fin 5} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) (hya : y ≠ a) (hyb : y ≠ b) (hyc : y ≠ c)
      (hxy : x ≠ y) ↦ show triUnordOk _ _ a b c x y = true from by
    unfold triUnordOk; split_ifs
    · exact triCheckOk_of (z := z) hp_ne hab hac hbc hxa hxb hxc hya hyb hyc hxy
    · exact triCheckOk_of (z := z) hp_ne hac hab hbc.symm hxa hxc hxb hya hyc hyb hxy
    · rfl
  simp only [geomAllOk, Bool.and_eq_true]; repeat' constructor
  all_goals first
    | exact hcf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    | exact htu (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)

private lemma oTableRealizableOk_of {p : Fin 5 → EuclideanSpace ℝ (Fin 2)}
    (hnf : NoFourCollinear p) :
    oTableRealizableOk (oTableOf p) = true := by
  have hn4 := fun {a b c d : Fin 5} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
      (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) ↦
      show no4Collinear (oTableOf p) a b c d = true from by
    unfold no4Collinear; simp only [oTableOf_get, Bool.or_eq_true, bne_iff_ne, ne_eq,
      sign3OfReal_eq_zero]
    rcases hnf hab hac had hbc hbd hcd with h | h | h | h <;> simp [h]
  have hsum := fun a b c q : Fin 5 ↦ show sumTri4Ok (oTableOf p) a b c q = true from by
    unfold sumTri4Ok; simp only [oTableOf_get]
    have hid := orient2D_sum_triangle (p a) (p b) (p c) (p q)
    rcases lt_trichotomy (orient2D (p a) (p b) (p c)) 0 with h | h | h
    · rw [sign3OfReal_eq_neg.mpr h]; simp only [Bool.or_eq_true, beq_iff_eq, sign3OfReal_eq_neg]
      by_contra hge; push Not at hge; linarith
    · rw [sign3OfReal_eq_zero.mpr h]; simp only [Bool.and_eq_true, Bool.not_eq_true']
      constructor <;> by_contra hc <;>
        · simp only [Bool.not_eq_false, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
            sign3OfReal_isNonneg, sign3OfReal_isNonpos, sign3OfReal_eq_pos,
            sign3OfReal_eq_neg] at hc
          rcases hc with ⟨⟨⟨_, _⟩, _⟩, (h1 | h1) | h1⟩ <;> linarith
    · rw [sign3OfReal_eq_pos.mpr h]; simp only [Bool.or_eq_true, beq_iff_eq, sign3OfReal_eq_pos]
      by_contra hle; push Not at hle; linarith
  have hpl := fun a b c q r : Fin 5 ↦ show plucker5Ok (oTableOf p) a b c q r = true from by
    unfold plucker5Ok; dsimp only; simp only [oTableOf_get, ← sign3OfReal_mul]
    have hid := orient2D_plucker (p a) (p b) (p c) (p q) (p r)
    set u := orient2D (p a) (p b) (p q) * orient2D (p b) (p c) (p r)
    set v := orient2D (p a) (p b) (p r) * orient2D (p b) (p c) (p q)
    rcases lt_trichotomy (orient2D (p a) (p b) (p c) * orient2D (p q) (p r) (p b)) 0
        with h | h | h
    · rw [sign3OfReal_eq_neg.mpr h, not_and2_eq_true]
      rintro ⟨h1, h2⟩; rw [sign3OfReal_isNonneg] at h1; rw [sign3OfReal_isNonpos] at h2; linarith
    · rw [sign3OfReal_eq_zero.mpr h]; dsimp only
      have huv : u = v := by linarith
      rw [huv]; cases sign3OfReal v <;> rfl
    · rw [sign3OfReal_eq_pos.mpr h, not_and2_eq_true]
      rintro ⟨h1, h2⟩; rw [sign3OfReal_isNonpos] at h1; rw [sign3OfReal_isNonneg] at h2; linarith
  simp only [oTableRealizableOk, Bool.and_eq_true]; repeat' constructor
  all_goals first
    | exact hn4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    | exact hsum _ _ _ _ | exact hpl _ _ _ _ _

private lemma angV4_of_false
    {m : Fin 5 → ℝ} (hm : ∀ k, 0 < m k) {p : Fin 5 → EuclideanSpace ℝ (Fin 2)} {lam : ℝ}
    (hp : IsCentralConfigWith m p lam) (v k0 k1 k2 k3 : Fin 5)
    (hd : v ≠ k0 ∧ v ≠ k1 ∧ v ≠ k2 ∧ v ≠ k3 ∧
      k0 ≠ k1 ∧ k0 ≠ k2 ∧ k0 ≠ k3 ∧ k1 ≠ k2 ∧ k1 ≠ k3 ∧ k2 ≠ k3) :
    angV4 (oTableOf p) v k0 k1 k2 k3
      (sign3OfReal (1 / ‖p v - p k0‖ ^ 3 - lam / totalMass m))
      (sign3OfReal (1 / ‖p v - p k1‖ ^ 3 - lam / totalMass m))
      (sign3OfReal (1 / ‖p v - p k2‖ ^ 3 - lam / totalMass m))
      (sign3OfReal (1 / ‖p v - p k3‖ ^ 3 - lam / totalMass m)) false = true := by
  rcases hd with ⟨hvk0, hvk1, hvk2, hvk3, h01, h02, h03, h12, h13, h23⟩
  have hl := fun {k a b c : Fin 5} (hva : v ≠ a) (hvb : v ≠ b) (hvc : v ≠ c)
      (hka : k ≠ a) (hkb : k ≠ b) (hkc : k ≠ c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      (hvk : v ≠ k) ↦ show angLineOk (oTableOf p) v k
        (sign3OfReal (1 / ‖p v - p a‖ ^ 3 - lam / totalMass m))
        (sign3OfReal (1 / ‖p v - p b‖ ^ 3 - lam / totalMass m))
        (sign3OfReal (1 / ‖p v - p c‖ ^ 3 - lam / totalMass m)) a b c = true from by
    unfold angLineOk; rw [oTableOf_get, oTableOf_get, oTableOf_get]
    exact cc_canSumZero3_of_line hm hp hva hvb hvc hka hkb hkc hab hac hbc hvk
  simp only [angV4, Bool.not_false, Bool.true_or, Bool.and_true, Bool.and_eq_true]
  exact ⟨⟨⟨hl hvk1 hvk2 hvk3 h01 h02 h03 h12 h13 h23 hvk0,
      hl hvk0 hvk2 hvk3 h01.symm h12 h13 h02 h03 h23 hvk1⟩,
      hl hvk0 hvk1 hvk3 h02.symm h12.symm h23 h01 h03 h13 hvk2⟩,
      hl hvk0 hvk1 hvk2 h03.symm h13.symm h23.symm h01 h02 h12 hvk3⟩

private lemma angV4_of_true
    {m : Fin 5 → ℝ} (hm : ∀ k, 0 < m k) {p : Fin 5 → EuclideanSpace ℝ (Fin 2)} {lam : ℝ}
    (hp : IsCentralConfigWith m p lam) (v k0 k1 k2 k3 c1 c2 : Fin 5)
    (hd : v ≠ k0 ∧ v ≠ k1 ∧ v ≠ k2 ∧ v ≠ k3 ∧
      k0 ≠ k1 ∧ k0 ≠ k2 ∧ k0 ≠ k3 ∧ k1 ≠ k2 ∧ k1 ≠ k3 ∧ k2 ≠ k3)
    (hpos : ∀ j : Fin 5, j ≠ v →
      0 < orient2D (p v) (p c1) (p j) + orient2D (p c2) (p v) (p j)) :
    angV4 (oTableOf p) v k0 k1 k2 k3
      (sign3OfReal (1 / ‖p v - p k0‖ ^ 3 - lam / totalMass m))
      (sign3OfReal (1 / ‖p v - p k1‖ ^ 3 - lam / totalMass m))
      (sign3OfReal (1 / ‖p v - p k2‖ ^ 3 - lam / totalMass m))
      (sign3OfReal (1 / ‖p v - p k3‖ ^ 3 - lam / totalMass m)) true = true := by
  have hfalse := angV4_of_false hm hp v k0 k1 k2 k3 hd
  rcases hd with ⟨hvk0, hvk1, hvk2, hvk3, h01, h02, h03, h12, h13, h23⟩
  simp only [angV4, Bool.not_false, Bool.true_or, Bool.and_true, Bool.and_eq_true] at hfalse
  simp only [angV4, Bool.not_true, Bool.false_or, Bool.and_eq_true]
  exact ⟨hfalse, cc_canSumZero4_of_hull_vertex hm hp hvk0 hvk1 hvk2 hvk3
    h01 h02 h03 h12 h13 h23 hpos⟩

/-- Invariance of `IsKLAPlanarFive` under index permutation. -/
lemma isKLAPlanarFive_comp_equiv {p : Fin 5 → EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    (σ : Equiv.Perm (Fin 5)) (hkla : IsKLAPlanarFive p z) : IsKLAPlanarFive (p ∘ σ) z :=
  fun hea heb hec hed hab hac had hbc hbd hcd ↦
    hkla (σ.injective.ne hea) (σ.injective.ne heb) (σ.injective.ne hec) (σ.injective.ne hed)
      (σ.injective.ne hab) (σ.injective.ne hac) (σ.injective.ne had) (σ.injective.ne hbc)
      (σ.injective.ne hbd) (σ.injective.ne hcd)

/-- Invariance of `NoFourCollinear` under index permutation. -/
lemma noFourCollinear_comp_equiv {p : Fin 5 → EuclideanSpace ℝ (Fin 2)}
    (σ : Equiv.Perm (Fin 5)) (hnf : NoFourCollinear p) : NoFourCollinear (p ∘ σ) :=
  fun hab hac had hbc hbd hcd ↦
    hnf (σ.injective.ne hab) (σ.injective.ne hac) (σ.injective.ne had)
      (σ.injective.ne hbc) (σ.injective.ne hbd) (σ.injective.ne hcd)

/-- Elimination of strict convex planar 5-gons (Case 1) under `IsKLAPlanarFive`. -/
theorem elim_planar_five_case1
    {m : Fin 5 → ℝ} (hm : ∀ k, 0 < m k) {p : Fin 5 → EuclideanSpace ℝ (Fin 2)} {lam : ℝ}
    (hp : IsCentralConfigWith m p lam) (hkla : IsKLAPlanarFive p (lam / totalMass m))
    (hconv : ∀ i j k : Fin 5, i < j → j < k → 0 < orient2D (p i) (p j) (p k)) : False := by
  have ho_eq : oTableOf p = case1Table := by
    simp only [oTableOf, case1Table]
    congr 1 <;> exact sign3OfReal_eq_pos.mpr (hconv _ _ _ (by decide) (by decide))
  let S : Fin 5 → Fin 5 → ℝ := fun i j ↦ 1 / ‖p i - p j‖ ^ 3 - lam / totalMass m
  have hc : ∀ {i j k : Fin 5}, i < j → j < k → 0 < orient2D (p i) (p j) (p k) :=
    fun hij hjk ↦ hconv _ _ _ hij hjk
  have h0 := angV4_of_true hm hp 0 1 2 3 4 1 4 (by decide) fun j hj ↦ by
    fin_cases j <;> dsimp <;> first
      | exact absurd rfl hj
      | (rw [orient2D_self_right, zero_add, orient2D_cyclic]; exact hc (by decide) (by decide))
      | (rw [orient2D_self_mid, add_zero]; exact hc (by decide) (by decide))
      | (rw [orient2D_cyclic (p 4)]
         exact add_pos (hc (by decide) (by decide)) (hc (by decide) (by decide)))
  have h1 := angV4_of_true hm hp 1 0 2 3 4 2 0 (by decide) fun j hj ↦ by
    fin_cases j <;> dsimp <;> first
      | exact absurd rfl hj
      | (rw [orient2D_self_mid, add_zero, ← orient2D_cyclic]; exact hc (by decide) (by decide))
      | (rw [orient2D_self_right, zero_add]; exact hc (by decide) (by decide))
      | exact add_pos (hc (by decide) (by decide)) (hc (by decide) (by decide))
  have h2 := angV4_of_true hm hp 2 0 1 3 4 3 1 (by decide) fun j hj ↦ by
    fin_cases j <;> dsimp <;> first
      | exact absurd rfl hj
      | (rw [← orient2D_cyclic (p 0), ← orient2D_cyclic (p 0)]
         exact add_pos (hc (by decide) (by decide)) (hc (by decide) (by decide)))
      | (rw [orient2D_self_mid, add_zero, ← orient2D_cyclic]; exact hc (by decide) (by decide))
      | (rw [orient2D_self_right, zero_add]; exact hc (by decide) (by decide))
      | exact add_pos (hc (by decide) (by decide)) (hc (by decide) (by decide))
  have h3 := angV4_of_true hm hp 3 0 1 2 4 4 2 (by decide) fun j hj ↦ by
    fin_cases j <;> dsimp <;> first
      | exact absurd rfl hj
      | (rw [← orient2D_cyclic (p 0), ← orient2D_cyclic (p 0)]
         exact add_pos (hc (by decide) (by decide)) (hc (by decide) (by decide)))
      | (rw [← orient2D_cyclic (p 1), ← orient2D_cyclic (p 1)]
         exact add_pos (hc (by decide) (by decide)) (hc (by decide) (by decide)))
      | (rw [orient2D_self_mid, add_zero, ← orient2D_cyclic]; exact hc (by decide) (by decide))
      | (rw [orient2D_self_right, zero_add]; exact hc (by decide) (by decide))
  have h4 := angV4_of_true hm hp 4 0 1 2 3 0 3 (by decide) fun j hj ↦ by
    fin_cases j <;> dsimp <;> first
      | exact absurd rfl hj
      | (rw [orient2D_self_right, zero_add, ← orient2D_cyclic]; exact hc (by decide) (by decide))
      | (rw [orient2D_cyclic (p 4), ← orient2D_cyclic (p 1)]
         exact add_pos (hc (by decide) (by decide)) (hc (by decide) (by decide)))
      | (rw [orient2D_cyclic (p 4), ← orient2D_cyclic (p 2)]
         exact add_pos (hc (by decide) (by decide)) (hc (by decide) (by decide)))
      | (rw [orient2D_self_mid, add_zero, orient2D_cyclic (p 4)]; exact hc (by decide) (by decide))
  rw [norm_sub_rev (p 1) (p 0)] at h1
  rw [norm_sub_rev (p 2) (p 0), norm_sub_rev (p 2) (p 1)] at h2
  rw [norm_sub_rev (p 3) (p 0), norm_sub_rev (p 3) (p 1), norm_sub_rev (p 3) (p 2)] at h3
  rw [norm_sub_rev (p 4) (p 0), norm_sub_rev (p 4) (p 1), norm_sub_rev (p 4) (p 2),
    norm_sub_rev (p 4) (p 3)] at h4
  have hsearch := case1_elim_bool
  rw [← ho_eq] at hsearch
  exact Bool.false_ne_true (searchS_sound hsearch (sTableOf S) h0 h1 h2 h3 h4
    (klaAllOk_of hkla) (geomAllOk_of fun _ _ h ↦ hp.isCollisionFree.ne h))

/-- Orientation signs for a `4+1` planar five-point configuration (`Case 2`). -/
lemma case2_orientations {p : Fin 5 → EuclideanSpace ℝ (Fin 2)}
    (hp_ne : Pairwise (fun i j ↦ p i ≠ p j))
    (hq : 0 < orient2D (p 0) (p 1) (p 2) ∧ 0 < orient2D (p 1) (p 2) (p 3) ∧
      0 < orient2D (p 2) (p 3) (p 0) ∧ 0 < orient2D (p 3) (p 0) (p 1))
    (h4a : p 4 ∈ convexHull ℝ ({p 0, p 1, p 2} : Set (EuclideanSpace ℝ (Fin 2))))
    (h4b : p 4 ∈ convexHull ℝ ({p 3, p 0, p 1} : Set (EuclideanSpace ℝ (Fin 2)))) :
    orient2D (p 0) (p 2) (p 4) ≤ 0 ∧ 0 < orient2D (p 1) (p 2) (p 4) ∧
      orient2D (p 0) (p 3) (p 4) < 0 ∧ 0 < orient2D (p 2) (p 3) (p 4) := by
  have ha := (mem_convexHull_triple_iff_orient2D_nonneg hq.1).mp h4a
  have hb := (mem_convexHull_triple_iff_orient2D_nonneg hq.2.2.2).mp h4b
  have ho023 : 0 < orient2D (p 0) (p 2) (p 3) := by rw [orient2D_cyclic]; exact hq.2.2.1
  have ho024 : orient2D (p 0) (p 2) (p 4) ≤ 0 := by rw [orient2D_swap_ab]; linarith [ha.2.1]
  have ho124 : 0 < orient2D (p 1) (p 2) (p 4) := by
    refine lt_of_le_of_ne ha.1 fun heq ↦ ?_
    obtain ⟨t0, t1, t2, _, _, ht2, htsum, h0, _, _, hx⟩ := mem_convexHull_triple_coords hq.1 h4a
    have ht0 : t0 = 0 := by rw [h0, ← heq, zero_div]
    have ht2_pos : 0 < t2 := lt_of_le_of_ne ht2 fun ht2_0 ↦ hp_ne (by decide : (4 : Fin 5) ≠ 1)
      (by rw [hx, ht0, ← ht2_0, show t1 = 1 by linarith]; simp)
    have ho134 : orient2D (p 1) (p 3) (p 4) = t2 * orient2D (p 1) (p 3) (p 2) := by
      rw [hx, ht0, zero_smul, zero_add, orient2D_comb2 (by linarith), orient2D_self_mid,
        mul_zero, zero_add]
    have hneg : orient2D (p 1) (p 3) (p 2) < 0 := by rw [orient2D_swap_bc]; linarith [hq.2.1]
    linarith [hb.2.1, mul_neg_of_pos_of_neg ht2_pos hneg]
  have ho034 : orient2D (p 0) (p 3) (p 4) < 0 := by
    have h304 : 0 < orient2D (p 3) (p 0) (p 4) := by
      refine lt_of_le_of_ne hb.2.2 fun heq ↦ ?_
      obtain ⟨t0, t1, t2, ht0, _, _, htsum, _, _, h2, hx⟩ :=
        mem_convexHull_triple_coords hq.2.2.2 h4b
      have ht2 : t2 = 0 := by rw [h2, ← heq, zero_div]
      have ht0_pos : 0 < t0 := lt_of_le_of_ne ht0 fun ht0_0 ↦ hp_ne (by decide : (4 : Fin 5) ≠ 0)
        (by rw [hx, ← ht0_0, ht2, show t1 = 1 by linarith]; simp)
      have h024_pos : 0 < orient2D (p 0) (p 2) (p 4) := by
        rw [hx, ht2, zero_smul, add_zero, orient2D_comb2 (by linarith),
          orient2D_self_mid, mul_zero, add_zero]; exact mul_pos ht0_pos ho023
      linarith
    rw [orient2D_swap_ab]; linarith
  have ho234 : 0 < orient2D (p 2) (p 3) (p 4) := by
    obtain ⟨t0, t1, t2, _, ht1, ht2, htsum, _, _, _, hx⟩ :=
      mem_convexHull_triple_coords hq.2.2.2 h4b
    rw [hx, orient2D_comb3 htsum, orient2D_self_right, mul_zero, zero_add]
    have h231 : 0 < orient2D (p 2) (p 3) (p 1) := by rw [← orient2D_cyclic]; exact hq.2.1
    rcases lt_or_eq_of_le ht1 with ht1_p | ht1_0
    · nlinarith [mul_pos ht1_p hq.2.2.1, mul_nonneg ht2 h231.le]
    · have ht2_p : 0 < t2 := lt_of_le_of_ne ht2 fun ht2_0 ↦ hp_ne (by decide : (4 : Fin 5) ≠ 3)
        (by rw [hx, ← ht1_0, ← ht2_0, show t0 = 1 by linarith]; simp)
      nlinarith [mul_pos ht2_p h231]
  exact ⟨ho024, ho124, ho034, ho234⟩

/-- Reduction of planar 5-body `4+1` configurations (Case 2) under `IsKLAPlanarFive`: forces
all four quad sides to have `S < 0`, `S 1 4, S 3 4 > 0`, and either `S 0 4, S 2 4 > 0` or
`(S 0 2 > 0 ∧ S 1 3 < 0)`. -/
theorem reduce_planar_five_case2
    {m : Fin 5 → ℝ} (hm : ∀ k, 0 < m k) {p : Fin 5 → EuclideanSpace ℝ (Fin 2)} {lam : ℝ}
    (hp : IsCentralConfigWith m p lam) (hkla : IsKLAPlanarFive p (lam / totalMass m))
    (hq : 0 < orient2D (p 0) (p 1) (p 2) ∧ 0 < orient2D (p 1) (p 2) (p 3) ∧
      0 < orient2D (p 2) (p 3) (p 0) ∧ 0 < orient2D (p 3) (p 0) (p 1))
    (h4a : p 4 ∈ convexHull ℝ ({p 0, p 1, p 2} : Set (EuclideanSpace ℝ (Fin 2))))
    (h4b : p 4 ∈ convexHull ℝ ({p 3, p 0, p 1} : Set (EuclideanSpace ℝ (Fin 2)))) :
    let S : Fin 5 → Fin 5 → ℝ := fun i j ↦ 1 / ‖p i - p j‖ ^ 3 - lam / totalMass m
    S 0 1 < 0 ∧ S 1 2 < 0 ∧ S 2 3 < 0 ∧ S 0 3 < 0 ∧ 0 < S 1 4 ∧ 0 < S 3 4 ∧
      ((0 < S 0 4 ∧ 0 < S 2 4) ∨ (0 < S 0 2 ∧ S 1 3 < 0)) := by
  intro S
  have hp_ne : Pairwise (fun i j ↦ p i ≠ p j) := fun _ _ h ↦ hp.isCollisionFree.ne h
  have hb := (mem_convexHull_triple_iff_orient2D_nonneg hq.2.2.2).mp h4b
  obtain ⟨ho024, ho124, ho034, ho234⟩ := case2_orientations hp_ne hq h4a h4b
  have ho013 : 0 < orient2D (p 0) (p 1) (p 3) := by
    rw [← orient2D_cyclic (p 3) (p 0) (p 1)]; exact hq.2.2.2
  have ho130 : 0 < orient2D (p 1) (p 3) (p 0) := by rw [orient2D_cyclic]; exact hq.2.2.2
  have h0_ang := angV4_of_true hm hp 0 1 2 3 4 1 3 (by decide) fun j hj ↦ by
    fin_cases j <;> dsimp <;> first
      | exact absurd rfl hj
      | (rw [orient2D_self_right, zero_add, ← orient2D_cyclic]; exact ho130)
      | (rw [orient2D_cyclic (p 3) (p 0) (p 2), orient2D_cyclic (p 0) (p 2) (p 3)]
         exact add_pos hq.1 hq.2.2.1)
      | (rw [orient2D_self_mid, add_zero]; exact ho013)
      | (have : 0 < orient2D (p 3) (p 0) (p 4) := by rw [orient2D_swap_ab]; linarith
         linarith [hb.1])
  have h1_ang := angV4_of_true hm hp 1 0 2 3 4 2 0 (by decide) fun j hj ↦ by
    fin_cases j <;> dsimp <;> first
      | (rw [orient2D_self_mid, add_zero, ← orient2D_cyclic]; exact hq.1)
      | exact absurd rfl hj
      | (rw [orient2D_self_right, zero_add]; exact hq.1)
      | (rw [orient2D_cyclic (p 0)]; linarith [hq.2.1, ho130])
      | linarith [hb.1]
  have h2_ang := angV4_of_true hm hp 2 0 1 3 4 3 1 (by decide) fun j hj ↦ by
    fin_cases j <;> dsimp <;> first
      | (rw [orient2D_cyclic (p 1), orient2D_cyclic (p 2) (p 0)]; linarith [hq.2.2.1, hq.1])
      | (rw [orient2D_self_mid, add_zero, ← orient2D_cyclic]; exact hq.2.1)
      | exact absurd rfl hj
      | (rw [orient2D_self_right, zero_add]; exact hq.2.1)
      | linarith
  have h3_ang := angV4_of_true hm hp 3 0 1 2 4 0 2 (by decide) fun j hj ↦ by
    fin_cases j <;> dsimp <;> first
      | (rw [orient2D_self_right, zero_add]; exact hq.2.2.1)
      | linarith [hq.2.1, ho130, orient2D_cyclic (p 1) (p 2) (p 3)]
      | (rw [orient2D_self_mid, add_zero, ← orient2D_cyclic]; exact hq.2.2.1)
      | exact absurd rfl hj
  have h4_ang := angV4_of_false hm hp 4 0 1 2 3 (by decide)
  rw [norm_sub_rev (p 1) (p 0)] at h1_ang
  rw [norm_sub_rev (p 2) (p 0), norm_sub_rev (p 2) (p 1)] at h2_ang
  rw [norm_sub_rev (p 3) (p 0), norm_sub_rev (p 3) (p 1), norm_sub_rev (p 3) (p 2)] at h3_ang
  rw [norm_sub_rev (p 4) (p 0), norm_sub_rev (p 4) (p 1), norm_sub_rev (p 4) (p 2),
    norm_sub_rev (p 4) (p 3)] at h4_ang
  have h2b := allNonneg3_eq_true (allNonpos3_eq_true (allNonneg3_eq_true case2_reduce_bool
    (sign3OfReal_isNonneg.mpr hb.1)) (sign3OfReal_isNonpos.mpr ho024))
    (sign3OfReal_isNonneg.mpr hb.2.1)
  have ho023 : 0 < orient2D (p 0) (p 2) (p 3) := by rw [orient2D_cyclic]; exact hq.2.2.1
  have ho_eq : oTableOf p = ⟨.pos, .pos, sign3OfReal (orient2D (p 0) (p 1) (p 4)), .pos,
      sign3OfReal (orient2D (p 0) (p 2) (p 4)), .neg, .pos, .pos,
      sign3OfReal (orient2D (p 1) (p 3) (p 4)), .pos⟩ := by
    simp only [oTableOf, sign3OfReal_eq_pos.mpr hq.1, sign3OfReal_eq_pos.mpr ho013,
      sign3OfReal_eq_pos.mpr ho023, sign3OfReal_eq_neg.mpr ho034,
      sign3OfReal_eq_pos.mpr hq.2.1, sign3OfReal_eq_pos.mpr ho124,
      sign3OfReal_eq_pos.mpr ho234]
  rw [← ho_eq] at h2b
  have hextra := searchS_sound h2b (sTableOf S) h0_ang h1_ang h2_ang h3_ang h4_ang
    (klaAllOk_of hkla) (geomAllOk_of hp_ne)
  simp only [case2Extra, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, sTableOf,
    sign3OfReal_eq_neg, sign3OfReal_eq_pos] at hextra
  tauto

private lemma tri_hull_sum_pos {v a b x : EuclideanSpace ℝ (Fin 2)} (hvx : v ≠ x)
    (hov : 0 < orient2D v a b)
    (hmem : x ∈ convexHull ℝ ({v, a, b} : Set (EuclideanSpace ℝ (Fin 2)))) :
    0 < orient2D v a x + orient2D b v x := by
  obtain ⟨t0, t1, t2, _, _, _, htsum, _, _, _, hx⟩ := mem_convexHull_triple_coords hov hmem
  have ht0_lt : t0 < 1 := by
    by_contra hge; push Not at hge
    exact hvx.symm (by rw [hx, show t0 = 1 by linarith, show t1 = 0 by linarith,
      show t2 = 0 by linarith]; simp)
  have hsum_ab : orient2D v a x + orient2D b v x = (1 - t0) * orient2D v a b := by
    have hid := orient2D_sum_triangle v a b x
    have ht0_eq : orient2D a b x = t0 * orient2D v a b := by
      rw [hx, orient2D_comb3 htsum, orient2D_self_mid, orient2D_self_right,
        orient2D_cyclic v a b]; ring
    linarith
  rw [hsum_ab]; exact mul_pos (by linarith) hov

private lemma case3_ordered_elim
    {m : Fin 5 → ℝ} (hm : ∀ k, 0 < m k) {p : Fin 5 → EuclideanSpace ℝ (Fin 2)} {lam : ℝ}
    (hp : IsCentralConfigWith m p lam) (hnf : NoFourCollinear p)
    (hkla : IsKLAPlanarFive p (lam / totalMass m))
    (ho012 : 0 < orient2D (p 0) (p 1) (p 2))
    (h3 : p 3 ∈ convexHull ℝ ({p 0, p 1, p 2} : Set (EuclideanSpace ℝ (Fin 2))))
    (h4 : p 4 ∈ convexHull ℝ ({p 0, p 1, p 2} : Set (EuclideanSpace ℝ (Fin 2))))
    (hsearch : case3SubBool (sign3OfReal (orient2D (p 0) (p 1) (p 3)))
      (sign3OfReal (orient2D (p 0) (p 2) (p 3))) (sign3OfReal (orient2D (p 1) (p 2) (p 3)))
      (sign3OfReal (orient2D (p 0) (p 1) (p 4))) (sign3OfReal (orient2D (p 0) (p 2) (p 4)))
      (sign3OfReal (orient2D (p 1) (p 2) (p 4))) = true) : False := by
  let S : Fin 5 → Fin 5 → ℝ := fun i j ↦ 1 / ‖p i - p j‖ ^ 3 - lam / totalMass m
  have hp_ne : Pairwise (fun i j ↦ p i ≠ p j) := fun _ _ h ↦ hp.isCollisionFree.ne h
  have hrot : ∀ {u v w : EuclideanSpace ℝ (Fin 2)},
      ({u, v, w} : Set (EuclideanSpace ℝ (Fin 2))) = {v, w, u} := fun {_ _ _} ↦ by
    ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have h0_ang := angV4_of_true hm hp 0 1 2 3 4 1 2 (by decide) fun j hj ↦ by
    fin_cases j <;> dsimp <;> first
      | exact absurd rfl hj
      | (rw [orient2D_self_right, zero_add, orient2D_cyclic]; exact ho012)
      | (rw [orient2D_self_mid, add_zero]; exact ho012)
      | exact tri_hull_sum_pos (hp_ne (by decide)) ho012 h3
      | exact tri_hull_sum_pos (hp_ne (by decide)) ho012 h4
  have ho120 : 0 < orient2D (p 1) (p 2) (p 0) := by rw [← orient2D_cyclic]; exact ho012
  have hm31 : p 3 ∈ convexHull ℝ ({p 1, p 2, p 0} : Set (EuclideanSpace ℝ (Fin 2))) := hrot ▸ h3
  have hm41 : p 4 ∈ convexHull ℝ ({p 1, p 2, p 0} : Set (EuclideanSpace ℝ (Fin 2))) := hrot ▸ h4
  have h1_ang := angV4_of_true hm hp 1 0 2 3 4 2 0 (by decide) fun j hj ↦ by
    fin_cases j <;> dsimp <;> first
      | (rw [orient2D_self_mid, add_zero]; exact ho120)
      | exact absurd rfl hj
      | (rw [orient2D_self_right, zero_add, orient2D_cyclic]; exact ho120)
      | exact tri_hull_sum_pos (hp_ne (by decide)) ho120 hm31
      | exact tri_hull_sum_pos (hp_ne (by decide)) ho120 hm41
  have ho201 : 0 < orient2D (p 2) (p 0) (p 1) := by rw [← orient2D_cyclic]; exact ho120
  have hm32 : p 3 ∈ convexHull ℝ ({p 2, p 0, p 1} : Set (EuclideanSpace ℝ (Fin 2))) := hrot ▸ hm31
  have hm42 : p 4 ∈ convexHull ℝ ({p 2, p 0, p 1} : Set (EuclideanSpace ℝ (Fin 2))) := hrot ▸ hm41
  have h2_ang := angV4_of_true hm hp 2 0 1 3 4 0 1 (by decide) fun j hj ↦ by
    fin_cases j <;> dsimp <;> first
      | (rw [orient2D_self_right, zero_add, orient2D_cyclic]; exact ho201)
      | (rw [orient2D_self_mid, add_zero]; exact ho201)
      | exact absurd rfl hj
      | exact tri_hull_sum_pos (hp_ne (by decide)) ho201 hm32
      | exact tri_hull_sum_pos (hp_ne (by decide)) ho201 hm42
  have h3_ang := angV4_of_false hm hp 3 0 1 2 4 (by decide)
  have h4_ang := angV4_of_false hm hp 4 0 1 2 3 (by decide)
  rw [norm_sub_rev (p 1) (p 0)] at h1_ang
  rw [norm_sub_rev (p 2) (p 0), norm_sub_rev (p 2) (p 1)] at h2_ang
  rw [norm_sub_rev (p 3) (p 0), norm_sub_rev (p 3) (p 1), norm_sub_rev (p 3) (p 2)] at h3_ang
  rw [norm_sub_rev (p 4) (p 0), norm_sub_rev (p 4) (p 1), norm_sub_rev (p 4) (p 2),
    norm_sub_rev (p 4) (p 3)] at h4_ang
  have hs3 := allSign3_eq_true (allSign3_eq_true (allSign3_eq_true hsearch
    (sign3OfReal (orient2D (p 0) (p 3) (p 4)))) (sign3OfReal (orient2D (p 1) (p 3) (p 4))))
    (sign3OfReal (orient2D (p 2) (p 3) (p 4)))
  have ho_eq : oTableOf p = ⟨.pos, sign3OfReal (orient2D (p 0) (p 1) (p 3)),
      sign3OfReal (orient2D (p 0) (p 1) (p 4)), sign3OfReal (orient2D (p 0) (p 2) (p 3)),
      sign3OfReal (orient2D (p 0) (p 2) (p 4)), sign3OfReal (orient2D (p 0) (p 3) (p 4)),
      sign3OfReal (orient2D (p 1) (p 2) (p 3)), sign3OfReal (orient2D (p 1) (p 2) (p 4)),
      sign3OfReal (orient2D (p 1) (p 3) (p 4)), sign3OfReal (orient2D (p 2) (p 3) (p 4))⟩ := by
    simp only [oTableOf, sign3OfReal_eq_pos.mpr ho012]
  dsimp only at hs3
  rw [← ho_eq, oTableRealizableOk_of hnf] at hs3
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hs3
  exact Bool.false_ne_true (searchS_sound hs3 (sTableOf S) h0_ang h1_ang h2_ang h3_ang h4_ang
    (klaAllOk_of hkla) (geomAllOk_of hp_ne))

private lemma case3_point_signs {q : Fin 5 → EuclideanSpace ℝ (Fin 2)}
    (hq_ne : Pairwise (fun i j ↦ q i ≠ q j)) (ho : 0 < orient2D (q 0) (q 1) (q 2))
    {x : Fin 5} (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hx2 : x ≠ 2)
    (hmem : q x ∈ convexHull ℝ ({q 0, q 1, q 2} : Set (EuclideanSpace ℝ (Fin 2)))) :
    (0 < orient2D (q 0) (q 1) (q x) ∧ orient2D (q 0) (q 2) (q x) < 0 ∧
        0 < orient2D (q 1) (q 2) (q x)) ∨
      (orient2D (q 0) (q 1) (q x) = 0 ∧ orient2D (q 0) (q 2) (q x) < 0 ∧
        0 < orient2D (q 1) (q 2) (q x)) ∨
      (0 < orient2D (q 0) (q 1) (q x) ∧ orient2D (q 0) (q 2) (q x) = 0 ∧
        0 < orient2D (q 1) (q 2) (q x)) ∨
      (0 < orient2D (q 0) (q 1) (q x) ∧ orient2D (q 0) (q 2) (q x) < 0 ∧
        orient2D (q 1) (q 2) (q x) = 0) := by
  obtain ⟨t0, t1, t2, _, _, _, htsum, h0, h1, h2, hx⟩ := mem_convexHull_triple_coords ho hmem
  have ho12 := (mem_convexHull_triple_iff_orient2D_nonneg ho).mp hmem
  have hnot01 : ¬ (orient2D (q 0) (q 1) (q x) = 0 ∧ orient2D (q 0) (q 2) (q x) = 0) := by
    rintro ⟨ha, hb⟩; have ht2 : t2 = 0 := by rw [h2, ha, zero_div]
    have ht1 : t1 = 0 := by rw [h1, orient2D_swap_ab, hb, neg_zero, zero_div]
    exact hq_ne hx0 (by rw [hx, ht1, ht2, show t0 = 1 by linarith]; simp)
  have hnot02 : ¬ (orient2D (q 0) (q 1) (q x) = 0 ∧ orient2D (q 1) (q 2) (q x) = 0) := by
    rintro ⟨ha, hb⟩; have ht2 : t2 = 0 := by rw [h2, ha, zero_div]
    have ht0 : t0 = 0 := by rw [h0, hb, zero_div]
    exact hq_ne hx1 (by rw [hx, ht0, ht2, show t1 = 1 by linarith]; simp)
  have hnot12 : ¬ (orient2D (q 0) (q 2) (q x) = 0 ∧ orient2D (q 1) (q 2) (q x) = 0) := by
    rintro ⟨ha, hb⟩; have ht1 : t1 = 0 := by rw [h1, orient2D_swap_ab, ha, neg_zero, zero_div]
    have ht0 : t0 = 0 := by rw [h0, hb, zero_div]
    exact hq_ne hx2 (by rw [hx, ht0, ht1, show t2 = 1 by linarith]; simp)
  rcases eq_or_lt_of_le ho12.2.2 with h01 | h01 <;>
    rcases eq_or_lt_of_le ho12.2.1 with h20 | h20 <;>
    rcases eq_or_lt_of_le ho12.1 with h12 | h12
  · exact absurd ⟨h01.symm, by rw [orient2D_swap_ab]; linarith⟩ hnot01
  · exact absurd ⟨h01.symm, by rw [orient2D_swap_ab]; linarith⟩ hnot01
  · exact absurd ⟨h01.symm, h12.symm⟩ hnot02
  · exact Or.inr (Or.inl ⟨h01.symm, by rw [orient2D_swap_ab]; linarith, h12⟩)
  · exact absurd ⟨by rw [orient2D_swap_ab]; linarith, h12.symm⟩ hnot12
  · exact Or.inr (Or.inr (Or.inl ⟨h01, by rw [orient2D_swap_ab]; linarith, h12⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h01, by rw [orient2D_swap_ab]; linarith, h12.symm⟩))
  · exact Or.inl ⟨h01, by rw [orient2D_swap_ab]; linarith, h12⟩

private lemma case3_collinear_edge01 {q : Fin 5 → EuclideanSpace ℝ (Fin 2)}
    (hqnf : NoFourCollinear q) (ho012 : 0 < orient2D (q 0) (q 1) (q 2))
    (h03 : orient2D (q 0) (q 1) (q 3) = 0) (h04 : orient2D (q 0) (q 1) (q 4) = 0) : False := by
  have hpl := orient2D_plucker (q 0) (q 1) (q 2) (q 3) (q 4)
  rw [h03, h04, zero_mul, zero_mul, sub_self] at hpl
  have h341 : orient2D (q 3) (q 4) (q 1) = 0 := (mul_eq_zero.mp hpl).resolve_left ho012.ne'
  have h134 : orient2D (q 1) (q 3) (q 4) = 0 := by rw [orient2D_cyclic]; exact h341
  have hsum := orient2D_sum_triangle (q 0) (q 3) (q 4) (q 1)
  have h401 : orient2D (q 4) (q 0) (q 1) = 0 := by rw [orient2D_cyclic]; exact h04
  have h031 : orient2D (q 0) (q 3) (q 1) = 0 := by
    rw [orient2D_swap_bc]; exact neg_eq_zero.mpr h03
  rcases hqnf (by decide : (0 : Fin 5) ≠ 1) (by decide : (0 : Fin 5) ≠ 3)
      (by decide : (0 : Fin 5) ≠ 4) (by decide : (1 : Fin 5) ≠ 3)
      (by decide : (1 : Fin 5) ≠ 4) (by decide : (3 : Fin 5) ≠ 4) with h | h | h | h
  · exact h h03
  · exact h h04
  · exact h (by linarith)
  · exact h h134

private lemma case3_elim_edge01
    {m : Fin 5 → ℝ} (hm : ∀ k, 0 < m k) {p : Fin 5 → EuclideanSpace ℝ (Fin 2)} {lam : ℝ}
    (hp : IsCentralConfigWith m p lam) (hnf : NoFourCollinear p)
    (hkla : IsKLAPlanarFive p (lam / totalMass m)) (ho012 : 0 < orient2D (p 0) (p 1) (p 2))
    (h3 : p 3 ∈ convexHull ℝ ({p 0, p 1, p 2} : Set (EuclideanSpace ℝ (Fin 2))))
    (h4 : p 4 ∈ convexHull ℝ ({p 0, p 1, p 2} : Set (EuclideanSpace ℝ (Fin 2))))
    (ha1 : orient2D (p 0) (p 1) (p 3) = 0) (ha2 : orient2D (p 0) (p 2) (p 3) < 0)
    (ha3 : 0 < orient2D (p 1) (p 2) (p 3)) : False := by
  have hp_ne : Pairwise (fun i j ↦ p i ≠ p j) := fun _ _ h ↦ hp.isCollisionFree.ne h
  rcases case3_point_signs hp_ne ho012 (by decide) (by decide) (by decide) h4 with
      ⟨b1, b2, b3⟩ | ⟨b1, _, _⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩
  · refine case3_ordered_elim hm hp hnf hkla ho012 h3 h4 ?_
    rw [sign3OfReal_eq_zero.mpr ha1, sign3OfReal_eq_neg.mpr ha2, sign3OfReal_eq_pos.mpr ha3,
      sign3OfReal_eq_pos.mpr b1, sign3OfReal_eq_neg.mpr b2, sign3OfReal_eq_pos.mpr b3]
    exact case3_edge3_int4_bool
  · exact case3_collinear_edge01 hnf ho012 ha1 b1
  · refine case3_ordered_elim hm hp hnf hkla ho012 h3 h4 ?_
    rw [sign3OfReal_eq_zero.mpr ha1, sign3OfReal_eq_neg.mpr ha2, sign3OfReal_eq_pos.mpr ha3,
      sign3OfReal_eq_pos.mpr b1, sign3OfReal_eq_zero.mpr b2, sign3OfReal_eq_pos.mpr b3]
    exact case3_edge3_02_bool
  · refine case3_ordered_elim hm hp hnf hkla ho012 h3 h4 ?_
    rw [sign3OfReal_eq_zero.mpr ha1, sign3OfReal_eq_neg.mpr ha2, sign3OfReal_eq_pos.mpr ha3,
      sign3OfReal_eq_pos.mpr b1, sign3OfReal_eq_neg.mpr b2, sign3OfReal_eq_zero.mpr b3]
    exact case3_edge3_12_bool

private lemma case3_elim_any_edge
    {m : Fin 5 → ℝ} (hm : ∀ k, 0 < m k) {p : Fin 5 → EuclideanSpace ℝ (Fin 2)} {lam : ℝ}
    (hp : IsCentralConfigWith m p lam) (hnf : NoFourCollinear p)
    (hkla : IsKLAPlanarFive p (lam / totalMass m)) (ho012 : 0 < orient2D (p 0) (p 1) (p 2))
    (h3 : p 3 ∈ convexHull ℝ ({p 0, p 1, p 2} : Set (EuclideanSpace ℝ (Fin 2))))
    (h4 : p 4 ∈ convexHull ℝ ({p 0, p 1, p 2} : Set (EuclideanSpace ℝ (Fin 2))))
    (hed : (orient2D (p 0) (p 1) (p 3) = 0 ∧ orient2D (p 0) (p 2) (p 3) < 0 ∧
        0 < orient2D (p 1) (p 2) (p 3)) ∨
      (orient2D (p 0) (p 1) (p 3) > 0 ∧ orient2D (p 0) (p 2) (p 3) = 0 ∧
        0 < orient2D (p 1) (p 2) (p 3)) ∨
      (0 < orient2D (p 0) (p 1) (p 3) ∧ orient2D (p 0) (p 2) (p 3) < 0 ∧
        orient2D (p 1) (p 2) (p 3) = 0)) : False := by
  let rot : Equiv.Perm (Fin 5) := ⟨![1, 2, 0, 3, 4], ![2, 0, 1, 3, 4],
    fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
  have hrot_set : ∀ {u v w : EuclideanSpace ℝ (Fin 2)},
      ({u, v, w} : Set (EuclideanSpace ℝ (Fin 2))) = {v, w, u} := fun {_ _ _} ↦ by
    ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hperm := fun (σ : Equiv.Perm (Fin 5)) ↦
    (⟨fun k ↦ hm (σ k), (isCentralConfigWith_comp_equiv_iff σ).mpr hp,
      noFourCollinear_comp_equiv σ hnf,
      by rw [totalMass_comp_equiv]; exact isKLAPlanarFive_comp_equiv σ hkla⟩ :
      (∀ k, 0 < (m ∘ σ) k) ∧ IsCentralConfigWith (m ∘ σ) (p ∘ σ) lam ∧
      NoFourCollinear (p ∘ σ) ∧ IsKLAPlanarFive (p ∘ σ) (lam / totalMass (m ∘ σ)))
  have hrot1 : 0 < orient2D ((p ∘ rot) 0) ((p ∘ rot) 1) ((p ∘ rot) 2) ∧
      (p ∘ rot) 3 ∈ convexHull ℝ ({(p ∘ rot) 0, (p ∘ rot) 1, (p ∘ rot) 2} : Set _) ∧
      (p ∘ rot) 4 ∈ convexHull ℝ ({(p ∘ rot) 0, (p ∘ rot) 1, (p ∘ rot) 2} : Set _) :=
    ⟨by change 0 < orient2D (p 1) (p 2) (p 0); rw [← orient2D_cyclic]; exact ho012,
      by change p 3 ∈ convexHull ℝ ({p 1, p 2, p 0} : Set _); exact hrot_set ▸ h3,
      by change p 4 ∈ convexHull ℝ ({p 1, p 2, p 0} : Set _); exact hrot_set ▸ h4⟩
  rcases hed with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
  · exact case3_elim_edge01 hm hp hnf hkla ho012 h3 h4 a1 a2 a3
  · obtain ⟨hm', hp', hnf', hkla'⟩ := hperm (rot.trans rot)
    exact case3_elim_edge01 hm' hp' hnf' hkla'
      (by change 0 < orient2D (p 2) (p 0) (p 1); rw [← orient2D_cyclic]; exact hrot1.1)
      (by change p 3 ∈ convexHull ℝ ({p 2, p 0, p 1} : Set _); exact hrot_set ▸ hrot1.2.1)
      (by change p 4 ∈ convexHull ℝ ({p 2, p 0, p 1} : Set _); exact hrot_set ▸ hrot1.2.2)
      (by change orient2D (p 2) (p 0) (p 3) = 0; rw [orient2D_swap_ab, a2, neg_zero])
      (by change orient2D (p 2) (p 1) (p 3) < 0; rw [orient2D_swap_ab]; linarith)
      (by change 0 < orient2D (p 0) (p 1) (p 3); exact a1)
  · obtain ⟨hm', hp', hnf', hkla'⟩ := hperm rot
    exact case3_elim_edge01 hm' hp' hnf' hkla' hrot1.1 hrot1.2.1 hrot1.2.2
      (by change orient2D (p 1) (p 2) (p 3) = 0; exact a3)
      (by change orient2D (p 1) (p 0) (p 3) < 0; rw [orient2D_swap_ab]; linarith)
      (by change 0 < orient2D (p 2) (p 0) (p 3); rw [orient2D_swap_ab]; linarith)

/-- Elimination of planar 5-body `3+2` configurations (Case 3) under `IsKLAPlanarFive`. -/
theorem elim_planar_five_case3
    {m : Fin 5 → ℝ} (hm : ∀ k, 0 < m k) {p : Fin 5 → EuclideanSpace ℝ (Fin 2)} {lam : ℝ}
    (hp : IsCentralConfigWith m p lam) (hnf : NoFourCollinear p)
    (hkla : IsKLAPlanarFive p (lam / totalMass m))
    (ho012 : 0 < orient2D (p 0) (p 1) (p 2))
    (h3 : p 3 ∈ convexHull ℝ ({p 0, p 1, p 2} : Set (EuclideanSpace ℝ (Fin 2))))
    (h4 : p 4 ∈ convexHull ℝ ({p 0, p 1, p 2} : Set (EuclideanSpace ℝ (Fin 2)))) : False := by
  have hp_ne : Pairwise (fun i j ↦ p i ≠ p j) := fun _ _ h ↦ hp.isCollisionFree.ne h
  rcases case3_point_signs hp_ne ho012 (by decide) (by decide) (by decide) h3 with
      ⟨a1, a2, a3⟩ | h3e
  · rcases case3_point_signs hp_ne ho012 (by decide) (by decide) (by decide) h4 with
        ⟨b1, b2, b3⟩ | h4e
    · refine case3_ordered_elim hm hp hnf hkla ho012 h3 h4 ?_
      rw [sign3OfReal_eq_pos.mpr a1, sign3OfReal_eq_neg.mpr a2, sign3OfReal_eq_pos.mpr a3,
        sign3OfReal_eq_pos.mpr b1, sign3OfReal_eq_neg.mpr b2, sign3OfReal_eq_pos.mpr b3]
      exact case3_strict_bool
    · let sw : Equiv.Perm (Fin 5) := Equiv.swap 3 4
      exact @case3_elim_any_edge (m ∘ sw) (fun k ↦ hm (sw k)) (p ∘ sw) lam
        ((isCentralConfigWith_comp_equiv_iff sw).mpr hp) (noFourCollinear_comp_equiv sw hnf)
        (by rw [totalMass_comp_equiv]; exact isKLAPlanarFive_comp_equiv sw hkla)
        ho012 h4 h3 h4e
  · exact case3_elim_any_edge hm hp hnf hkla ho012 h3 h4 h3e

end BridgeAndElimination
end Dynamics
end Papers.«arxiv_2308_12901»
