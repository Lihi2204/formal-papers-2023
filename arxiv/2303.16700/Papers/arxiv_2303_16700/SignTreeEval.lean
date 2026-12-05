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

public import Papers.arxiv_2303_16700.RadialSort

/-!
# Pure `List`-Based `PlanarSignTree` Evaluator and Radial Reflection

This module defines radial reflection `radialReflect` (`0 ↦ 0` and `i ↦ n - i` for `1 ≤ i < n`) and
the pure `List`-based boolean evaluator `evalPlanarSignTree` for `PlanarSignTree` certificates.
Universal soundness of `evalPlanarSignTree` is proved in `SignTreeSoundness`.

## Main declarations

- **Radial reflection**:
  - `radialReflectPerm`, `radialReflectPerm_symm`, `radialReflectPerm_zero`,
    `radialReflectPerm_val_of_pos`, `radialReflectPerm_pos_iff`, `radialReflectPerm_lt_iff`,
    `radialReflect`, `radialReflect_def`, `radialReflect_apply`, `radialReflect_zero`,
    `orientDet_radialReflect_zero_neg`, `neg_mul_orientDet_radialReflect`.
- **Pure `List`-based `PlanarSignTree` evaluator**:
  - `allIndexPairs`, `allIndexPairs_def`, `mem_allIndexPairs_iff`, `nodup_allIndexPairs`.
  - `lookupCtxSign`, `lookupSortedSign`, `lookupSortedSign_def`, `lookupTripleSign`,
    `lookupTripleSign_def`, `sameSomeBool`, `pairDisjointCert`, `pairDisjointCert_def`, `nodupNat`,
    `nodupNat_eq_true_iff`, `checkCycleCert`, `evalPlanarSignTree`.

## Source correspondence

- Section 2.3 (`Hamiltonicity.tex`, lines 434–450): radial reflection symmetry and
  orientation-sign decision-tree evaluation (`radialReflect`, `evalPlanarSignTree`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_16700

/-! ### 1. Radial Reflection Symmetry -/

section RadialReflection

/-- Radial reflection permutation on `Fin n`, fixing `0` and sending `i ↦ n - i` for `1 ≤ i < n`.
-/
@[expose]
def radialReflectPerm (n : ℕ) : Fin n ≃ Fin n where
  toFun i := if h : i.val = 0 then i else ⟨n - i.val, by omega⟩
  invFun i := if h : i.val = 0 then i else ⟨n - i.val, by omega⟩
  left_inv i := by
    dsimp only
    by_cases h0 : i.val = 0
    · rw [dite_eq_left h0, dite_eq_left h0]
    · rw [dite_eq_right h0]
      have h1 : (⟨n - i.val, by omega⟩ : Fin n).val ≠ 0 := by dsimp only; omega
      rw [dite_eq_right h1]
      exact Fin.ext (by dsimp only; omega)
  right_inv i := by
    dsimp only
    by_cases h0 : i.val = 0
    · rw [dite_eq_left h0, dite_eq_left h0]
    · rw [dite_eq_right h0]
      have h1 : (⟨n - i.val, by omega⟩ : Fin n).val ≠ 0 := by dsimp only; omega
      rw [dite_eq_right h1]
      exact Fin.ext (by dsimp only; omega)

@[simp]
theorem radialReflectPerm_symm (n : ℕ) :
    (radialReflectPerm n).symm = radialReflectPerm n := rfl

private lemma radialReflectPerm_apply_def (n : ℕ) (i : Fin n) :
    radialReflectPerm n i = if _ : i.val = 0 then i else ⟨n - i.val, by omega⟩ := rfl

@[simp, grind =]
theorem radialReflectPerm_zero {n : ℕ} [NeZero n] :
    radialReflectPerm n 0 = 0 := by
  rw [radialReflectPerm_apply_def]
  exact dite_eq_left (Fin.val_zero n)

/-- For positive index `0 < i.val`, `radialReflectPerm n i` has value `n - i.val`. -/
theorem radialReflectPerm_val_of_pos {n : ℕ} {i : Fin n} (hi : 0 < i.val) :
    (radialReflectPerm n i).val = n - i.val :=
  congrArg Fin.val (dite_eq_right (by omega) : radialReflectPerm n i = ⟨n - i.val, by omega⟩)

/-- `radialReflectPerm n i` is positive if and only if `i` is positive. -/
theorem radialReflectPerm_pos_iff {n : ℕ} {i : Fin n} :
    0 < (radialReflectPerm n i).val ↔ 0 < i.val := by
  by_cases hi : i.val = 0
  · rw [show radialReflectPerm n i = i from dite_eq_left hi]
  · rw [radialReflectPerm_val_of_pos (Nat.pos_of_ne_zero hi)]
    omega

/-- `radialReflectPerm n` reverses the strict order on positive indices. -/
theorem radialReflectPerm_lt_iff {n : ℕ} {i j : Fin n} (hi : 0 < i.val) (hj : 0 < j.val) :
    radialReflectPerm n j < radialReflectPerm n i ↔ i < j := by
  rw [Fin.lt_def, Fin.lt_def, radialReflectPerm_val_of_pos hi, radialReflectPerm_val_of_pos hj]
  omega

/-- Re-indexes a vertex enumeration `p : Fin n ≃ α` by radial reflection (`0 ↦ 0` and
`i ↦ n - i` for `1 ≤ i < n`). -/
@[expose]
def radialReflect {α : Type*} {n : ℕ} (p : Fin n ≃ α) : Fin n ≃ α :=
  (radialReflectPerm n).trans p

/-- Definitional unfolding of `radialReflect`. -/
theorem radialReflect_def {α : Type*} {n : ℕ} (p : Fin n ≃ α) :
    radialReflect p = (radialReflectPerm n).trans p := rfl

@[simp, grind =]
theorem radialReflect_apply {α : Type*} {n : ℕ} (p : Fin n ≃ α) (i : Fin n) :
    radialReflect p i = p (radialReflectPerm n i) := rfl

/-- `radialReflect` fixes index `0`. -/
theorem radialReflect_zero {α : Type*} {n : ℕ} [NeZero n] (p : Fin n ≃ α) :
    radialReflect p 0 = p 0 := by simp

/-- Under `radialReflect`, positive radial orientation around index `0` becomes negative radial
orientation around index `0`. -/
theorem orientDet_radialReflect_zero_neg {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {n : ℕ} [NeZero n] {p : Fin n ≃ ↥P}
    (h0 : ∀ ⦃i j : Fin n⦄, 0 < i → i < j → 0 < orientDet (p 0) (p i) (p j))
    ⦃i j : Fin n⦄ (hi : 0 < i) (hij : i < j) :
    orientDet (radialReflect p 0) (radialReflect p i) (radialReflect p j) < 0 := by
  have hi_val : 0 < i.val := by rwa [Fin.lt_def, Fin.val_zero] at hi
  have hj_val : 0 < j.val := lt_trans hi_val (Fin.lt_def.mp hij)
  have hji' : radialReflectPerm n j < radialReflectPerm n i :=
    (radialReflectPerm_lt_iff hi_val hj_val).mpr hij
  have hj'_pos : (0 : Fin n) < radialReflectPerm n j := by
    rw [Fin.lt_def, Fin.val_zero]
    exact radialReflectPerm_pos_iff.mpr hj_val
  rw [radialReflect_zero, radialReflect_apply, radialReflect_apply,
    orientDet_swap_right (p 0).1 (p (radialReflectPerm n j)).1 (p (radialReflectPerm n i)).1]
  linarith [h0 hj'_pos hji']

/-- Reversing the radial order on `1, ..., n - 1` negates `orientDet` in a way that cancels
`sgn = -1`, mapping `(a, b, c)` (`0 < a < b < c`) to `(n - c, n - b, n - a)`. -/
theorem neg_mul_orientDet_radialReflect {n : ℕ}
    (p : Fin n → EuclideanSpace ℝ (Fin 2)) (a b c : Fin n) :
    (-1 : ℝ) *
        orientDet (p (radialReflectPerm n a))
          (p (radialReflectPerm n b)) (p (radialReflectPerm n c)) =
      orientDet (p (radialReflectPerm n c))
        (p (radialReflectPerm n b)) (p (radialReflectPerm n a)) := by
  simp only [orientDet_eq]
  ring

end RadialReflection

/-! ### 2. Pure `List`-Based `PlanarSignTree` Evaluator -/

section SignTreeEvaluator

/-- Lexicographically ordered list of all pairs `(i, j)` with `0 ≤ i < j < n`. -/
@[expose]
def allIndexPairs (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun i ↦
    (List.range n).filterMap fun j ↦ if i < j then some (i, j) else none

/-- Definitional unfolding of `allIndexPairs`. -/
theorem allIndexPairs_def (n : ℕ) :
    allIndexPairs n =
      (List.range n).flatMap fun i ↦
        (List.range n).filterMap fun j ↦ if i < j then some (i, j) else none := rfl

@[simp, grind =]
theorem mem_allIndexPairs_iff {n : ℕ} {p : ℕ × ℕ} :
    p ∈ allIndexPairs n ↔ p.1 < p.2 ∧ p.2 < n := by
  rcases p with ⟨a, b⟩
  simp only [allIndexPairs_def, List.mem_flatMap, List.mem_range, List.mem_filterMap]
  constructor
  · rintro ⟨i, _, j, hj, hif⟩
    split_ifs at hif with hij
    simp only [Option.some.injEq, Prod.mk.injEq] at hif
    rcases hif with ⟨rfl, rfl⟩
    exact ⟨hij, hj⟩
  · rintro ⟨hab, hbn⟩
    exact ⟨a, Nat.lt_trans hab hbn, b, hbn, by rw [ite_eq_left hab]⟩

/-- The pair list `allIndexPairs n` contains no duplicate entries. -/
theorem nodup_allIndexPairs (n : ℕ) : (allIndexPairs n).Nodup := by
  rw [allIndexPairs_def, List.nodup_flatMap]
  refine ⟨fun i _ ↦ ?_, ?_⟩
  · refine List.Nodup.filterMap (fun j₁ j₂ u h₁ h₂ ↦ ?_) List.nodup_range
    rw [Option.mem_def] at h₁ h₂
    by_cases hij₁ : i < j₁ <;> by_cases hij₂ : i < j₂
    · rw [ite_eq_left hij₁] at h₁; rw [ite_eq_left hij₂] at h₂
      simp only [Option.some.injEq] at h₁ h₂
      exact congrArg Prod.snd (h₁.trans h₂.symm)
    · rw [ite_eq_right hij₂] at h₂; cases h₂
    · rw [ite_eq_right hij₁] at h₁; cases h₁
    · rw [ite_eq_right hij₁] at h₁; cases h₁
  · refine List.Pairwise.imp_of_mem ?_ List.nodup_range
    intro i₁ i₂ _ _ hne p hp₁ hp₂
    simp only [List.mem_filterMap, List.mem_range] at hp₁ hp₂
    rcases hp₁ with ⟨j₁, _, h₁⟩
    rcases hp₂ with ⟨j₂, _, h₂⟩
    split_ifs at h₁
    split_ifs at h₂
    simp only [Option.some.injEq] at h₁ h₂
    exact hne (congrArg Prod.fst (h₁.trans h₂.symm))

/-- Searches an orientation-sign context `ctx` for a recorded sign on `(a, b, c)`. -/
@[expose]
def lookupCtxSign : List (ℕ × ℕ × ℕ × Bool) → ℕ → ℕ → ℕ → Option Bool
  | [], _, _, _ => none
  | (x, y, z, s) :: rest, a, b, c =>
    if x == a && y == b && z == c then some s else lookupCtxSign rest a b c

@[simp, grind =]
theorem lookupCtxSign_nil (a b c : ℕ) :
    lookupCtxSign [] a b c = none := rfl

@[simp, grind =]
theorem lookupCtxSign_cons (x y z : ℕ) (s : Bool) (rest : List (ℕ × ℕ × ℕ × Bool))
    (a b c : ℕ) :
    lookupCtxSign ((x, y, z, s) :: rest) a b c =
      if x == a && y == b && z == c then some s else lookupCtxSign rest a b c := rfl

/-- Looks up the sign of a strictly increasing triple `a < b < c` in `ctx`, returning `some true`
immediately when `a == 0` (by radial sorting around index `0`). -/
@[expose]
def lookupSortedSign (ctx : List (ℕ × ℕ × ℕ × Bool)) (a b c : ℕ) : Option Bool :=
  if a == 0 then some true else lookupCtxSign ctx a b c

/-- Definitional unfolding of `lookupSortedSign`. -/
theorem lookupSortedSign_def (ctx : List (ℕ × ℕ × ℕ × Bool)) (a b c : ℕ) :
    lookupSortedSign ctx a b c = if a == 0 then some true else lookupCtxSign ctx a b c := rfl

/-- Looks up the orientation sign of an arbitrary triple `(a, b, c)` by sorting `(a, b, c)` via
three swaps while tracking permutation parity, returning `none` if two indices coincide. -/
@[expose]
def lookupTripleSign (ctx : List (ℕ × ℕ × ℕ × Bool)) (a b c : ℕ) : Option Bool :=
  let (a1, b1, f1) := if b < a then (b, a, true) else (a, b, false)
  let (b2, c2, f2) := if c < b1 then (c, b1, !f1) else (b1, c, f1)
  let (x, y, flip) := if b2 < a1 then (b2, a1, !f2) else (a1, b2, f2)
  if x == y || y == c2 then none
  else
    match lookupSortedSign ctx x y c2 with
    | none => none
    | some s => some (if flip then !s else s)

/-- Definitional unfolding of `lookupTripleSign`. -/
theorem lookupTripleSign_def (ctx : List (ℕ × ℕ × ℕ × Bool)) (a b c : ℕ) :
    lookupTripleSign ctx a b c =
      (let (a1, b1, f1) := if b < a then (b, a, true) else (a, b, false)
       let (b2, c2, f2) := if c < b1 then (c, b1, !f1) else (b1, c, f1)
       let (x, y, flip) := if b2 < a1 then (b2, a1, !f2) else (a1, b2, f2)
       if x == y || y == c2 then none
       else
         match lookupSortedSign ctx x y c2 with
         | none => none
         | some s => some (if flip then !s else s)) := rfl

/-- Boolean equality test confirming that two `Option Bool` values are both `some` and equal. -/
@[expose]
def sameSomeBool : Option Bool → Option Bool → Bool
  | some s1, some s2 => s1 == s2
  | _, _ => false

@[simp, grind =]
theorem sameSomeBool_none_left (o : Option Bool) :
    sameSomeBool none o = false := rfl

@[simp, grind =]
theorem sameSomeBool_none_right (o : Option Bool) :
    sameSomeBool o none = false := by cases o <;> rfl

@[simp, grind =]
theorem sameSomeBool_some_some (s1 s2 : Bool) :
    sameSomeBool (some s1) (some s2) = (s1 == s2) := rfl

/-- Certifies from `ctx` that two endpoint-index pairs `p1 = (a, b)` and `p2 = (c, d)` have four
pairwise distinct endpoints and a strict separating line (`O(abc), O(abd)` share the same sign, or
`O(cda), O(cdb)` share the same sign). -/
@[expose]
def pairDisjointCert (ctx : List (ℕ × ℕ × ℕ × Bool)) (p1 p2 : ℕ × ℕ) : Bool :=
  let (a, b) := p1
  let (c, d) := p2
  a != b && c != d && a != c && a != d && b != c && b != d &&
    (sameSomeBool (lookupTripleSign ctx a b c) (lookupTripleSign ctx a b d) ||
      sameSomeBool (lookupTripleSign ctx c d a) (lookupTripleSign ctx c d b))

/-- Definitional unfolding of `pairDisjointCert`. -/
theorem pairDisjointCert_def (ctx : List (ℕ × ℕ × ℕ × Bool)) (p1 p2 : ℕ × ℕ) :
    pairDisjointCert ctx p1 p2 =
      (let (a, b) := p1
       let (c, d) := p2
       a != b && c != d && a != c && a != d && b != c && b != d &&
         (sameSomeBool (lookupTripleSign ctx a b c) (lookupTripleSign ctx a b d) ||
           sameSomeBool (lookupTripleSign ctx c d a) (lookupTripleSign ctx c d b))) := rfl

/-- Pure boolean duplicate-freeness test on `List ℕ`. -/
@[expose]
def nodupNat : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupNat xs

@[simp, grind =]
theorem nodupNat_nil : nodupNat [] = true := rfl

@[simp, grind =]
theorem nodupNat_cons (x : ℕ) (xs : List ℕ) :
    nodupNat (x :: xs) = (!(xs.contains x) && nodupNat xs) := rfl

/-- `nodupNat l` evaluates to `true` if and only if `l.Nodup` holds. -/
theorem nodupNat_eq_true_iff {l : List ℕ} : nodupNat l = true ↔ l.Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [nodupNat_cons, List.nodup_cons, ih]

/-- Verifies via `List.getD` that consecutive segment indices in `prev :: rest` (together with the
closing edge back to `first`) are pairwise certified disjoint under `ctx`. -/
@[expose]
def checkCycleCert (ctx : List (ℕ × ℕ × ℕ × Bool)) (es : List (ℕ × ℕ))
    (first prev : ℕ) : List ℕ → Bool
  | [] => pairDisjointCert ctx (es.getD prev (0, 0)) (es.getD first (0, 0))
  | cur :: rest =>
    cur < es.length &&
      pairDisjointCert ctx (es.getD prev (0, 0)) (es.getD cur (0, 0)) &&
      checkCycleCert ctx es first cur rest

@[simp, grind =]
theorem checkCycleCert_nil (ctx : List (ℕ × ℕ × ℕ × Bool)) (es : List (ℕ × ℕ))
    (first prev : ℕ) :
    checkCycleCert ctx es first prev [] =
      pairDisjointCert ctx (es.getD prev (0, 0)) (es.getD first (0, 0)) := rfl

@[simp, grind =]
theorem checkCycleCert_cons (ctx : List (ℕ × ℕ × ℕ × Bool)) (es : List (ℕ × ℕ))
    (first prev cur : ℕ) (rest : List ℕ) :
    checkCycleCert ctx es first prev (cur :: rest) =
      (cur < es.length &&
        pairDisjointCert ctx (es.getD prev (0, 0)) (es.getD cur (0, 0)) &&
        checkCycleCert ctx es first cur rest) := rfl

/-- Pure `List`-based boolean evaluator for `PlanarSignTree` certificates over `n` radially ordered
points and segment-pair list `es`. -/
@[expose]
def evalPlanarSignTree (n : ℕ) (es : List (ℕ × ℕ)) (ctx : List (ℕ × ℕ × ℕ × Bool)) :
    PlanarSignTree → Bool
  | .branch a b c pos neg =>
    a < b && b < c && c < n &&
      evalPlanarSignTree n es ((a, b, c, true) :: ctx) pos &&
      evalPlanarSignTree n es ((a, b, c, false) :: ctx) neg
  | .plucker q a b c d =>
    q < n && a < b && b < c && c < d && d < n &&
      q != a && q != b && q != c && q != d &&
      match lookupTripleSign ctx q a b, lookupTripleSign ctx q c d,
          lookupTripleSign ctx q a c, lookupTripleSign ctx q b d,
          lookupTripleSign ctx q a d, lookupTripleSign ctx q b c with
      | some s1, some s2, some s3, some s4, some s5, some s6 =>
        let p1 := s1 == s2
        let p2 := !(s3 == s4)
        let p3 := s5 == s6
        p1 == p2 && p2 == p3
      | _, _, _, _, _, _ => false
  | .cycle verts =>
    verts.length == es.length && 3 <= es.length && nodupNat verts &&
      match verts with
      | [] => false
      | fst :: rest => fst < es.length && checkCycleCert ctx es fst fst rest

@[simp, grind =]
theorem evalPlanarSignTree_branch (n : ℕ) (es : List (ℕ × ℕ))
    (ctx : List (ℕ × ℕ × ℕ × Bool)) (a b c : ℕ) (pos neg : PlanarSignTree) :
    evalPlanarSignTree n es ctx (.branch a b c pos neg) =
      (a < b && b < c && c < n &&
        evalPlanarSignTree n es ((a, b, c, true) :: ctx) pos &&
        evalPlanarSignTree n es ((a, b, c, false) :: ctx) neg) := rfl

@[simp, grind =]
theorem evalPlanarSignTree_plucker (n : ℕ) (es : List (ℕ × ℕ))
    (ctx : List (ℕ × ℕ × ℕ × Bool)) (q a b c d : ℕ) :
    evalPlanarSignTree n es ctx (.plucker q a b c d) =
      (q < n && a < b && b < c && c < d && d < n &&
        q != a && q != b && q != c && q != d &&
        match lookupTripleSign ctx q a b, lookupTripleSign ctx q c d,
            lookupTripleSign ctx q a c, lookupTripleSign ctx q b d,
            lookupTripleSign ctx q a d, lookupTripleSign ctx q b c with
        | some s1, some s2, some s3, some s4, some s5, some s6 =>
          let p1 := s1 == s2
          let p2 := !(s3 == s4)
          let p3 := s5 == s6
          p1 == p2 && p2 == p3
        | _, _, _, _, _, _ => false) := rfl

@[simp, grind =]
theorem evalPlanarSignTree_cycle (n : ℕ) (es : List (ℕ × ℕ))
    (ctx : List (ℕ × ℕ × ℕ × Bool)) (verts : List ℕ) :
    evalPlanarSignTree n es ctx (.cycle verts) =
      (verts.length == es.length && 3 <= es.length && nodupNat verts &&
        match verts with
        | [] => false
        | fst :: rest => fst < es.length && checkCycleCert ctx es fst fst rest) := rfl

end SignTreeEvaluator

end Papers.arxiv_2303_16700
