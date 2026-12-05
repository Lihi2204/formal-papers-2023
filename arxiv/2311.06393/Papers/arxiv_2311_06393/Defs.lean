module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagar Saha and K. V. Krishna,
   "A Branch Group in a Class of Non-Contracting Weakly Regular Branch Groups",
   arXiv:2311.06393 (v1), https://arxiv.org/abs/2311.06393v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.GroupAction.BranchGroup.Stabilizers
public import PaperLib.GroupTheory.GroupAction.RootedTree.SelfSimilar
public import Mathlib.GroupTheory.Finiteness

/-!
# Cyclic Shift Symmetry, Mealy Automaton, and Generators of $G_d$

This module constructs the cyclic shift permutation `cycShiftEquiv`, alphabet-relabelling
symmetry `treeAutPermCongr`, the defining Mealy automaton `sahaAutomaton d`, generators
`sahaGen d i`, and the finitely generated self-similar subgroup `sahaGroup d` of `TreeAut (Fin d)`.

## Main declarations

- `cycSucc`, `cycPred`, `cycShiftEquiv`, `treeAutPermCongr`
- `sahaAutomaton`, `sahaGen`, `sahaGenSet`, `sahaGenFinset`, `sahaGroup`,
  `isSelfSimilar_sahaGroup`, `instFGSahaGroup`, `commute_sahaGen`,
  `treeAutPermCongr_cycShiftEquiv_sahaGen`

## Source correspondence

- `main.tex` (`arXiv:2311.06393v1`), Section 3:
  defining recursion of $G_d = \langle a_1, \dots, a_d \rangle$, self-similarity, finite
  generation, disjoint-pair commutation, and cyclic generator symmetry.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_06393

open TreeAut

section CyclicShiftAndSymmetry

/-- Cyclic successor $i \mapsto (i + 1) \bmod d$ on `Fin d`. -/
def cycSucc {d : ℕ} (i : Fin d) : Fin d :=
  ⟨(i.1 + 1) % d, Nat.mod_lt _ i.pos⟩

/-- Definitional unfolding of `cycSucc`. -/
theorem cycSucc_def {d : ℕ} (i : Fin d) :
    cycSucc i = ⟨(i.1 + 1) % d, Nat.mod_lt _ i.pos⟩ := rfl

@[simp, grind =]
theorem val_cycSucc {d : ℕ} (i : Fin d) : (cycSucc i).1 = (i.1 + 1) % d := rfl

/-- Cyclic predecessor $i \mapsto (i + d - 1) \bmod d$ on `Fin d`. -/
def cycPred {d : ℕ} (i : Fin d) : Fin d :=
  ⟨(i.1 + d - 1) % d, Nat.mod_lt _ i.pos⟩

/-- Definitional unfolding of `cycPred`. -/
theorem cycPred_def {d : ℕ} (i : Fin d) :
    cycPred i = ⟨(i.1 + d - 1) % d, Nat.mod_lt _ i.pos⟩ := rfl

@[simp, grind =]
theorem val_cycPred {d : ℕ} (i : Fin d) : (cycPred i).1 = (i.1 + d - 1) % d := rfl

@[simp, grind =]
theorem cycPred_cycSucc {d : ℕ} (i : Fin d) : cycPred (cycSucc i) = i := by
  have hi : i.1 + 1 ≤ d := i.2
  ext
  simp only [val_cycPred, val_cycSucc]
  rcases Nat.lt_or_eq_of_le hi with hlt | heq
  · rw [Nat.mod_eq_of_lt hlt, show i.1 + 1 + d - 1 = i.1 + d by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt i.2]
  · rw [heq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    omega

@[simp, grind =]
theorem cycSucc_cycPred {d : ℕ} (i : Fin d) : cycSucc (cycPred i) = i := by
  have hd_pos : 0 < d := i.pos
  ext
  rw [val_cycSucc, val_cycPred, Nat.mod_add_mod, show i.1 + d - 1 + 1 = i.1 + d by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

/-- Cyclic shift permutation $i \mapsto (i + 1) \bmod d$ of `Fin d`. -/
def cycShiftEquiv (d : ℕ) : Equiv.Perm (Fin d) where
  toFun := cycSucc
  invFun := cycPred
  left_inv := cycPred_cycSucc
  right_inv := cycSucc_cycPred

@[simp, grind =]
theorem cycShiftEquiv_apply {d : ℕ} (i : Fin d) : cycShiftEquiv d i = cycSucc i := rfl

@[simp, grind =]
theorem cycShiftEquiv_symm_apply {d : ℕ} (i : Fin d) : (cycShiftEquiv d).symm i = cycPred i := rfl

@[simp, grind =]
theorem cycShiftEquiv_inv_apply {d : ℕ} (i : Fin d) : (cycShiftEquiv d)⁻¹ i = cycPred i := rfl

/-- Underlying value of the $k$-fold cyclic shift `(cycShiftEquiv d ^ k) i` is `(i + k) % d`. -/
theorem val_cycShiftEquiv_pow {d : ℕ} (k : ℕ) (i : Fin d) :
    ((cycShiftEquiv d ^ k) i).1 = (i.1 + k) % d := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.2]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, cycShiftEquiv_apply, val_cycSucc, ih, Nat.mod_add_mod,
      Nat.add_assoc]

/-- `cycSucc` is injective on `Fin d`. -/
theorem cycSucc_injective {d : ℕ} : Function.Injective (cycSucc (d := d)) :=
  (cycShiftEquiv d).injective

/-- `cycPred` is injective on `Fin d`. -/
theorem cycPred_injective {d : ℕ} : Function.Injective (cycPred (d := d)) :=
  (cycShiftEquiv d).symm.injective

/-- `cycSucc i = j` holds if and only if `i = cycPred j`. -/
theorem cycSucc_eq_iff_eq_cycPred {d : ℕ} {i j : Fin d} :
    cycSucc i = j ↔ i = cycPred j :=
  (cycShiftEquiv d).eq_symm_apply.symm

/-- For $d \ge 2$, the cyclic successor has no fixed points on `Fin d`. -/
theorem cycSucc_ne_self {d : ℕ} (hd : 2 ≤ d) (i : Fin d) : cycSucc i ≠ i := by
  have hi : i.1 + 1 ≤ d := i.2
  intro h
  have hval := congrArg Fin.val h
  simp only [val_cycSucc] at hval
  rcases Nat.lt_or_eq_of_le hi with hlt | heq
  · rw [Nat.mod_eq_of_lt hlt] at hval
    omega
  · rw [heq, Nat.mod_self] at hval
    omega

/-- For $d \ge 2$, the cyclic predecessor has no fixed points on `Fin d`. -/
theorem cycPred_ne_self {d : ℕ} (hd : 2 ≤ d) (i : Fin d) : cycPred i ≠ i := by
  intro h
  exact cycSucc_ne_self hd (cycPred i) (by rw [cycSucc_cycPred, h])

/-- For $d \ge 3$, applying `cycSucc` twice never fixes an element of `Fin d`. -/
theorem cycSucc_cycSucc_ne_self {d : ℕ} (hd : 3 ≤ d) (i : Fin d) :
    cycSucc (cycSucc i) ≠ i := by
  intro h
  have hval : ((cycShiftEquiv d ^ 2) i).1 = i.1 := congrArg Fin.val h
  rw [val_cycShiftEquiv_pow] at hval
  by_cases hlt : i.1 + 2 < d
  · rw [Nat.mod_eq_of_lt hlt] at hval
    omega
  · have hsub : i.1 + 2 - d < d := by omega
    rw [show (i.1 + 2) % d = (i.1 + 2 - d + d) % d by congr 1; omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hsub] at hval
    omega

/-- For $d \ge 3$, `cycPred i` and `cycSucc i` are distinct for every `i : Fin d`. -/
theorem cycPred_ne_cycSucc {d : ℕ} (hd : 3 ≤ d) (i : Fin d) : cycPred i ≠ cycSucc i := by
  intro h
  have h2 := congrArg cycSucc h
  rw [cycSucc_cycPred] at h2
  exact cycSucc_cycSucc_ne_self hd i h2.symm

/-- Permutation of `List X` induced letterwise by `σ : Equiv.Perm X`. -/
def listMapPerm {X : Type*} (σ : Equiv.Perm X) : Equiv.Perm (List X) where
  toFun := List.map σ
  invFun := List.map σ.symm
  left_inv v := by rw [List.map_map, σ.symm_comp_self, List.map_id]
  right_inv v := by rw [List.map_map, σ.self_comp_symm, List.map_id]

/-- Letterwise relabelling `listMapPerm σ` preserves word lengths and prefixes on `List X`. -/
theorem isTreeAutPerm_listMapPerm {X : Type*} (σ : Equiv.Perm X) :
    IsTreeAutPerm (listMapPerm σ) := by
  rw [isTreeAutPerm_iff]
  refine ⟨fun v ↦ by simp [listMapPerm], fun v w hvw ↦ ?_⟩
  rcases hvw with ⟨u, rfl⟩
  exact ⟨u.map σ, (List.map_append (f := σ)).symm⟩

/-- Rooted tree automorphism induced by uniform letterwise relabelling via `σ : Equiv.Perm X`. -/
def listMapTreeAut {X : Type*} (σ : Equiv.Perm X) : TreeAut X :=
  ⟨listMapPerm σ, isTreeAutPerm_listMapPerm σ⟩

@[simp, grind =]
theorem listMapTreeAut_apply {X : Type*} (σ : Equiv.Perm X) (v : List X) :
    listMapTreeAut σ v = v.map σ := rfl

@[simp, grind =]
theorem listMapTreeAut_inv {X : Type*} (σ : Equiv.Perm X) :
    (listMapTreeAut σ)⁻¹ = listMapTreeAut σ.symm := by
  ext1 v
  apply (listMapTreeAut σ).injective
  rw [apply_inv_self, listMapTreeAut_apply, listMapTreeAut_apply, List.map_map, σ.self_comp_symm,
    List.map_id]

/-- Automorphism of `TreeAut X` induced by conjugating rooted tree automorphisms by a permutation
`σ : Equiv.Perm X` of the alphabet $X$. -/
def treeAutPermCongr {X : Type*} (σ : Equiv.Perm X) : MulAut (TreeAut X) :=
  MulAut.conj (listMapTreeAut σ)

@[simp, grind =]
theorem treeAutPermCongr_apply {X : Type*} (σ : Equiv.Perm X) (g : TreeAut X) (v : List X) :
    treeAutPermCongr σ g v = (g (v.map σ.symm)).map σ := by
  change (listMapTreeAut σ * g * (listMapTreeAut σ)⁻¹) v = (g (v.map σ.symm)).map σ
  rw [mul_apply, mul_apply, listMapTreeAut_inv, listMapTreeAut_apply, listMapTreeAut_apply]

@[simp, grind =]
theorem treeAutPermCongr_symm {X : Type*} (σ : Equiv.Perm X) :
    (treeAutPermCongr σ).symm = treeAutPermCongr σ.symm := by
  ext1 g
  ext1 v
  change ((listMapTreeAut σ)⁻¹ * g * listMapTreeAut σ) v = treeAutPermCongr σ.symm g v
  rw [listMapTreeAut_inv, mul_apply, mul_apply, listMapTreeAut_apply, listMapTreeAut_apply,
    treeAutPermCongr_apply, Equiv.symm_symm]

@[simp, grind =]
theorem firstLevelPerm_treeAutPermCongr {X : Type*} (σ : Equiv.Perm X) (g : TreeAut X) :
    (treeAutPermCongr σ g).firstLevelPerm = σ.permCongr g.firstLevelPerm := by
  ext x
  have h := apply_singleton (treeAutPermCongr σ g) x
  rw [treeAutPermCongr_apply, List.map_singleton, apply_singleton, List.map_singleton,
    List.singleton_inj] at h
  exact h.symm

@[simp, grind =]
theorem restrictLetter_treeAutPermCongr {X : Type*} (σ : Equiv.Perm X) (g : TreeAut X) (x : X) :
    (treeAutPermCongr σ g).restrictLetter x = treeAutPermCongr σ (g.restrictLetter (σ.symm x)) := by
  ext1 w
  have h := apply_cons (treeAutPermCongr σ g) x w
  rw [treeAutPermCongr_apply, List.map_cons, apply_cons, List.map_cons, List.cons.injEq] at h
  rw [treeAutPermCongr_apply]
  exact h.2.symm

end CyclicShiftAndSymmetry

/-! ### 2. Defining Mealy Automaton, Generators $a_i$, and Group $G_d$ -/

section SahaGroupDefs

/-- Invertible Mealy automaton with state set `Option (Fin d)` defining the identity state `none`
and the $d$ generators `some i` ($i \in \mathrm{Fin}\,d$) of Saha and Krishna's group $G_d$. -/
def sahaAutomaton (d : ℕ) : MealyAutomaton (Option (Fin d)) (Fin d) where
  output
    | none => 1
    | some i => Equiv.swap i (cycSucc i)
  step
    | none, _ => none
    | some i, x =>
      if x = i then some i else if x = cycSucc i then some (cycSucc i) else none

@[simp, grind =]
theorem sahaAutomaton_output_none (d : ℕ) : (sahaAutomaton d).output none = 1 := rfl

@[simp, grind =]
theorem sahaAutomaton_output_some (d : ℕ) (i : Fin d) :
    (sahaAutomaton d).output (some i) = Equiv.swap i (cycSucc i) := rfl

@[simp, grind =]
theorem sahaAutomaton_step_none (d : ℕ) (x : Fin d) : (sahaAutomaton d).step none x = none := rfl

theorem sahaAutomaton_step_some (d : ℕ) (i x : Fin d) :
    (sahaAutomaton d).step (some i) x =
      if x = i then some i else if x = cycSucc i then some (cycSucc i) else none := rfl

@[simp, grind =]
theorem toTreeAut_sahaAutomaton_none (d : ℕ) : (sahaAutomaton d).toTreeAut none = 1 := by
  ext1 w
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [MealyAutomaton.toTreeAut_cons, sahaAutomaton_output_none, sahaAutomaton_step_none, ih]
    rfl

/-- Defining generator $a_i \in \mathrm{Aut}(\mathrm{Fin}(d)^*)$ of $G_d$, acting on the first
level as the transposition `(i  cycSucc i)` with sections $a_i|_i = a_i$,
$a_i|_{\mathrm{cycSucc}(i)} = a_{\mathrm{cycSucc}(i)}$, and $a_i|_x = 1$ otherwise. -/
def sahaGen (d : ℕ) (i : Fin d) : TreeAut (Fin d) :=
  (sahaAutomaton d).toTreeAut (some i)

/-- Definitional unfolding of `sahaGen d i` via `sahaAutomaton d`. -/
theorem sahaGen_def (d : ℕ) (i : Fin d) :
    sahaGen d i = (sahaAutomaton d).toTreeAut (some i) := rfl

@[simp, grind =]
theorem firstLevelPerm_sahaGen (d : ℕ) (i : Fin d) :
    (sahaGen d i).firstLevelPerm = Equiv.swap i (cycSucc i) := by
  rw [sahaGen_def, MealyAutomaton.firstLevelPerm_toTreeAut, sahaAutomaton_output_some]

/-- Single-letter section decomposition of `sahaGen d i` at an arbitrary letter `x : Fin d`. -/
theorem restrictLetter_sahaGen (d : ℕ) (i x : Fin d) :
    (sahaGen d i).restrictLetter x =
      if x = i then sahaGen d i else if x = cycSucc i then sahaGen d (cycSucc i) else 1 := by
  rw [sahaGen_def, MealyAutomaton.restrictLetter_toTreeAut, sahaAutomaton_step_some]
  split_ifs <;> simp [sahaGen_def]

@[simp, grind =]
theorem restrictLetter_sahaGen_self (d : ℕ) (i : Fin d) :
    (sahaGen d i).restrictLetter i = sahaGen d i := by
  rw [restrictLetter_sahaGen]
  simp

@[simp, grind =]
theorem restrictLetter_sahaGen_cycSucc (d : ℕ) (i : Fin d) :
    (sahaGen d i).restrictLetter (cycSucc i) = sahaGen d (cycSucc i) := by
  rw [restrictLetter_sahaGen]
  by_cases h : cycSucc i = i <;> simp [h]

/-- Single-letter section of `sahaGen d i` outside `{i, cycSucc i}` is trivial. -/
theorem restrictLetter_sahaGen_of_ne {d : ℕ} {i x : Fin d} (hxi : x ≠ i) (hx1 : x ≠ cycSucc i) :
    (sahaGen d i).restrictLetter x = 1 := by
  rw [restrictLetter_sahaGen]
  simp [hxi, hx1]

@[grind =]
theorem firstLevelPerm_sahaGen_inv (d : ℕ) (i : Fin d) :
    (sahaGen d i)⁻¹.firstLevelPerm = Equiv.swap i (cycSucc i) := by
  rw [firstLevelPerm_inv, firstLevelPerm_sahaGen, Equiv.swap_inv]

/-- Single-letter section decomposition of `(sahaGen d i)⁻¹` at an arbitrary letter `x : Fin d`. -/
theorem restrictLetter_sahaGen_inv (d : ℕ) (i x : Fin d) :
    (sahaGen d i)⁻¹.restrictLetter x =
      if x = i then (sahaGen d (cycSucc i))⁻¹
      else if x = cycSucc i then (sahaGen d i)⁻¹ else 1 := by
  rw [restrictLetter_inv, firstLevelPerm_sahaGen_inv]
  by_cases hxi : x = i
  · subst hxi
    simp
  · by_cases hx1 : x = cycSucc i
    · subst hx1
      simp [hxi]
    · simp [hxi, hx1, Equiv.swap_apply_of_ne_of_ne hxi hx1, restrictLetter_sahaGen_of_ne hxi hx1]

@[grind =]
theorem restrictLetter_sahaGen_inv_self (d : ℕ) (i : Fin d) :
    (sahaGen d i)⁻¹.restrictLetter i = (sahaGen d (cycSucc i))⁻¹ := by
  rw [restrictLetter_sahaGen_inv]
  simp

@[grind =]
theorem restrictLetter_sahaGen_inv_cycSucc (d : ℕ) (i : Fin d) :
    (sahaGen d i)⁻¹.restrictLetter (cycSucc i) = (sahaGen d i)⁻¹ := by
  rw [restrictLetter_sahaGen_inv]
  by_cases h : cycSucc i = i <;> simp [h]

/-- Single-letter section of `(sahaGen d i)⁻¹` outside `{i, cycSucc i}` is trivial. -/
theorem restrictLetter_sahaGen_inv_of_ne {d : ℕ} {i x : Fin d}
    (hxi : x ≠ i) (hx1 : x ≠ cycSucc i) :
    (sahaGen d i)⁻¹.restrictLetter x = 1 := by
  rw [restrictLetter_sahaGen_inv]
  simp [hxi, hx1]

/-- For $d \ge 2$, every defining generator `sahaGen d i` is non-identity. -/
theorem sahaGen_ne_one {d : ℕ} (hd : 2 ≤ d) (i : Fin d) : sahaGen d i ≠ 1 := by
  intro h
  have hperm := congrArg (fun g : TreeAut (Fin d) ↦ g.firstLevelPerm i) h
  simp only [firstLevelPerm_sahaGen, Equiv.swap_apply_left, firstLevelPerm_one,
    Equiv.Perm.one_apply] at hperm
  exact cycSucc_ne_self hd i hperm

/-- Non-adjacent defining generators $a_i$ and $a_j$ (satisfying
$\{i, \mathrm{cycSucc}(i)\} \cap \{j, \mathrm{cycSucc}(j)\} = \emptyset$) commute in
`TreeAut (Fin d)`. -/
theorem commute_sahaGen {d : ℕ} {i j : Fin d}
    (hij : j ≠ i) (hi1 : j ≠ cycSucc i) (hj1 : cycSucc j ≠ i) :
    Commute (sahaGen d i) (sahaGen d j) := by
  have hj1' : cycSucc j ≠ cycSucc i := fun h ↦ hij (cycSucc_injective h)
  rw [commute_iff_eq, ← wreathMk_firstLevelPerm_restrictLetter (sahaGen d i * sahaGen d j),
    ← wreathMk_firstLevelPerm_restrictLetter (sahaGen d j * sahaGen d i)]
  congr 1
  · ext x
    simp only [firstLevelPerm_mul, firstLevelPerm_sahaGen, Equiv.Perm.mul_apply]
    by_cases hxi : x = i
    · subst hxi
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hij.symm hj1.symm,
        Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hi1.symm hj1'.symm]
    · by_cases hx1 : x = cycSucc i
      · subst hx1
        rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hi1.symm hj1'.symm,
          Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hij.symm hj1.symm]
      · rw [Equiv.swap_apply_of_ne_of_ne hxi hx1]
        by_cases hxj : x = j
        · subst hxj
          rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hj1 hj1']
        · by_cases hxj1 : x = cycSucc j
          · subst hxj1
            rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hij hi1]
          · rw [Equiv.swap_apply_of_ne_of_ne hxj hxj1, Equiv.swap_apply_of_ne_of_ne hxi hx1]
  · funext x
    simp only [restrictLetter_mul, firstLevelPerm_sahaGen]
    by_cases hxi : x = i
    · subst hxi
      rw [Equiv.swap_apply_of_ne_of_ne hij.symm hj1.symm,
        restrictLetter_sahaGen_of_ne hij.symm hj1.symm, restrictLetter_sahaGen_self, mul_one,
        Equiv.swap_apply_left, restrictLetter_sahaGen_of_ne hi1.symm hj1'.symm, one_mul]
    · by_cases hx1 : x = cycSucc i
      · subst hx1
        rw [Equiv.swap_apply_of_ne_of_ne hi1.symm hj1'.symm,
          restrictLetter_sahaGen_of_ne hi1.symm hj1'.symm, restrictLetter_sahaGen_cycSucc, mul_one,
          Equiv.swap_apply_right, restrictLetter_sahaGen_of_ne hij.symm hj1.symm, one_mul]
      · by_cases hxj : x = j
        · subst hxj
          rw [Equiv.swap_apply_left, restrictLetter_sahaGen_self,
            restrictLetter_sahaGen_of_ne hj1 hj1', one_mul,
            Equiv.swap_apply_of_ne_of_ne hij hi1, restrictLetter_sahaGen_self,
            restrictLetter_sahaGen_of_ne hij hi1, mul_one]
        · by_cases hxj1 : x = cycSucc j
          · subst hxj1
            rw [Equiv.swap_apply_right, restrictLetter_sahaGen_cycSucc,
              restrictLetter_sahaGen_of_ne hij hi1, one_mul,
              Equiv.swap_apply_of_ne_of_ne hj1 hj1', restrictLetter_sahaGen_cycSucc,
              restrictLetter_sahaGen_of_ne hj1 hj1', mul_one]
          · rw [Equiv.swap_apply_of_ne_of_ne hxj hxj1, Equiv.swap_apply_of_ne_of_ne hxi hx1,
              restrictLetter_sahaGen_of_ne hxi hx1, restrictLetter_sahaGen_of_ne hxj hxj1, mul_one]

/-- Cyclic alphabet shift conjugates `sahaGen d i` to `sahaGen d (cycSucc i)`. -/
@[simp, grind =]
theorem treeAutPermCongr_cycShiftEquiv_sahaGen (d : ℕ) (i : Fin d) :
    treeAutPermCongr (cycShiftEquiv d) (sahaGen d i) = sahaGen d (cycSucc i) := by
  suffices ∀ (w : List (Fin d)) (q : Option (Fin d)),
      treeAutPermCongr (cycShiftEquiv d) ((sahaAutomaton d).toTreeAut q) w =
        (sahaAutomaton d).toTreeAut (q.map cycSucc) w from
    ext fun w ↦ this w (some i)
  intro w
  induction w with
  | nil => intro q; simp
  | cons x w ih =>
    intro q
    cases q with
    | none => simp
    | some j =>
      rw [apply_cons, firstLevelPerm_treeAutPermCongr, restrictLetter_treeAutPermCongr,
        MealyAutomaton.firstLevelPerm_toTreeAut, MealyAutomaton.restrictLetter_toTreeAut,
        Option.map_some, MealyAutomaton.toTreeAut_cons, ih]
      congr 1
      · simp only [sahaAutomaton_output_some, Equiv.permCongr_apply, cycShiftEquiv_apply,
          cycShiftEquiv_symm_apply]
        by_cases h1 : x = cycSucc j
        · subst h1; rw [cycPred_cycSucc, Equiv.swap_apply_left, Equiv.swap_apply_left]
        · by_cases h2 : x = cycSucc (cycSucc j)
          · subst h2; rw [cycPred_cycSucc, Equiv.swap_apply_right, Equiv.swap_apply_right]
          · have hp1 : cycPred x ≠ j := fun h ↦ h1 (cycSucc_eq_iff_eq_cycPred.mpr h.symm).symm
            have hp2 : cycPred x ≠ cycSucc j :=
              fun h ↦ h2 (cycSucc_eq_iff_eq_cycPred.mpr h.symm).symm
            rw [Equiv.swap_apply_of_ne_of_ne hp1 hp2, Equiv.swap_apply_of_ne_of_ne h1 h2,
              cycSucc_cycPred]
      · congr 1
        simp only [sahaAutomaton_step_some, cycShiftEquiv_symm_apply]
        by_cases h1 : x = cycSucc j
        · subst h1; simp
        · have hp1 : cycPred x ≠ j := fun h ↦ h1 (cycSucc_eq_iff_eq_cycPred.mpr h.symm).symm
          by_cases h2 : x = cycSucc (cycSucc j)
          · subst h2
            have hj : cycSucc j ≠ j := fun h ↦ h1 (congrArg cycSucc h)
            simp [h1, hj]
          · have hp2 : cycPred x ≠ cycSucc j :=
              fun h ↦ h2 (cycSucc_eq_iff_eq_cycPred.mpr h.symm).symm
            simp [h1, h2, hp1, hp2]

/-- Iterating the cyclic alphabet shift $k$ times sends `sahaGen d i` to
`sahaGen d ((cycShiftEquiv d ^ k) i)`. -/
theorem treeAutPermCongr_cycShiftEquiv_pow_sahaGen (d k : ℕ) (i : Fin d) :
    ((treeAutPermCongr (cycShiftEquiv d)) ^ k) (sahaGen d i) =
      sahaGen d ((cycShiftEquiv d ^ k) i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', MulAut.mul_apply, ih, treeAutPermCongr_cycShiftEquiv_sahaGen,
      Equiv.Perm.mul_apply, cycShiftEquiv_apply]

/-- Defining generating set $A = \{a_i \mid i \in \mathrm{Fin}\,d\} \subseteq
\mathrm{Aut}(\mathrm{Fin}(d)^*)$ of $G_d$. -/
def sahaGenSet (d : ℕ) : Set (TreeAut (Fin d)) :=
  Set.range (sahaGen d)

/-- Definitional unfolding of `sahaGenSet d`. -/
theorem sahaGenSet_def (d : ℕ) : sahaGenSet d = Set.range (sahaGen d) := rfl

@[simp, grind =]
theorem mem_sahaGenSet_iff {d : ℕ} {g : TreeAut (Fin d)} :
    g ∈ sahaGenSet d ↔ ∃ i : Fin d, sahaGen d i = g := Iff.rfl

/-- Finite generating set `Finset` of defining generators of $G_d$. -/
noncomputable def sahaGenFinset (d : ℕ) : Finset (TreeAut (Fin d)) := by
  classical exact Finset.univ.image (sahaGen d)

@[simp, grind =]
theorem coe_sahaGenFinset (d : ℕ) :
    (sahaGenFinset d : Set (TreeAut (Fin d))) = sahaGenSet d := by
  classical
  simp [sahaGenFinset, sahaGenSet_def]

@[simp, grind =]
theorem mem_sahaGenFinset_iff {d : ℕ} {g : TreeAut (Fin d)} :
    g ∈ sahaGenFinset d ↔ ∃ i : Fin d, sahaGen d i = g := by
  rw [← Finset.mem_coe, coe_sahaGenFinset, mem_sahaGenSet_iff]

/-- Saha and Krishna's self-similar group $G_d = \langle a_0, \dots, a_{d-1} \rangle \le
\mathrm{Aut}(\mathrm{Fin}(d)^*)$. -/
def sahaGroup (d : ℕ) : Subgroup (TreeAut (Fin d)) :=
  Subgroup.closure (sahaGenSet d)

/-- Definitional unfolding of `sahaGroup d`. -/
theorem sahaGroup_def (d : ℕ) : sahaGroup d = Subgroup.closure (sahaGenSet d) := rfl

/-- Every defining generator `sahaGen d i` belongs to `sahaGroup d`. -/
theorem sahaGen_mem_sahaGroup (d : ℕ) (i : Fin d) : sahaGen d i ∈ sahaGroup d :=
  Subgroup.subset_closure ⟨i, rfl⟩

/-- `sahaGroup d` coincides with the automaton group generated by `sahaAutomaton d`. -/
theorem sahaGroup_eq_automatonGroup (d : ℕ) :
    sahaGroup d = (sahaAutomaton d).automatonGroup := by
  rw [sahaGroup_def, MealyAutomaton.automatonGroup_def]
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact Subgroup.subset_closure ⟨some i, rfl⟩
  · rw [Subgroup.closure_le]
    rintro _ ⟨q, rfl⟩
    cases q with
    | none =>
      rw [toTreeAut_sahaAutomaton_none]
      exact Subgroup.one_mem _
    | some i =>
      exact Subgroup.subset_closure ⟨i, rfl⟩

/-- The group $G_d$ (`sahaGroup d`) is a self-similar subgroup of `TreeAut (Fin d)`. -/
theorem isSelfSimilar_sahaGroup (d : ℕ) : IsSelfSimilar (sahaGroup d) := by
  rw [sahaGroup_eq_automatonGroup]
  exact (sahaAutomaton d).isSelfSimilar_automatonGroup

/-- The subgroup `sahaGroup d` is finitely generated. -/
theorem fg_sahaGroup (d : ℕ) : (sahaGroup d).FG := by
  rw [Subgroup.fg_iff]
  exact ⟨sahaGenSet d, rfl, Set.finite_range (sahaGen d)⟩

/-- Finite generation instance for `sahaGroup d` as a group. -/
instance instFGSahaGroup (d : ℕ) : Group.FG (sahaGroup d) := by
  rw [sahaGroup_def, sahaGenSet_def]
  infer_instance

/-- `sahaGroup d` is invariant under the cyclic alphabet shift `treeAutPermCongr (cycShiftEquiv d)`.
-/
theorem map_treeAutPermCongr_cycShiftEquiv_sahaGroup (d : ℕ) :
    (sahaGroup d).map (treeAutPermCongr (cycShiftEquiv d)).toMonoidHom = sahaGroup d := by
  rw [sahaGroup_def, MonoidHom.map_closure]
  congr 1
  ext g
  simp only [Set.mem_image, mem_sahaGenSet_iff, MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨cycSucc i, (treeAutPermCongr_cycShiftEquiv_sahaGen d i).symm⟩
  · rintro ⟨i, rfl⟩
    refine ⟨sahaGen d (cycPred i), ⟨cycPred i, rfl⟩, ?_⟩
    rw [treeAutPermCongr_cycShiftEquiv_sahaGen, cycSucc_cycPred]

end SahaGroupDefs

end Papers.arxiv_2311_06393
