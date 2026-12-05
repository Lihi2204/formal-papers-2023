module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Raymond, "Shifts of finite type on
   locally finite groups", arXiv:2304.07582v2, https://arxiv.org/abs/2304.07582v2, DOI:
   https://doi.org/10.1017/etds.2024.14. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.CoprodI
public import Papers.arxiv_2304_07582.EvenShift

/-!
# Three-Involution Free Product and Forcing Patterns in the Even Group Shift

This module constructs the three-fold free product `ThreeInvGroup` $= (\mathbb{Z}/2\mathbb{Z})^{*3}$
under standard Lean axioms together with its three involutive generators `threeInvGenSet`, whose
Cayley graph is the infinite $3$-regular tree, and establishes an arbitrary-radius forcing-pattern
family `exists_evenShift_forcing_pattern` in `evenShift ThreeInvGroup threeInvGenSet`. For every
$R \in \mathbb{N}$, there exist a finite support $F_u$ at Cayley distance at least $R + 2$ from
`threeInvGen 0` and an admissible configuration $x_u \in \mathrm{evenShift}$ such that every
admissible configuration agreeing with $x_u$ on $F_u$ takes value `true` at `threeInvGen 0`.

## Main declarations

* `Papers.«arxiv-2304.07582».ThreeInvGroup`: the free product of three copies of
  $\mathbb{Z}/2\mathbb{Z}$.
* `Papers.«arxiv-2304.07582».threeInvGen` and `Papers.«arxiv-2304.07582».threeInvGenSet`: the three
  canonical involutive generators and the corresponding $3$-element generating `Finset`.
* `Papers.«arxiv-2304.07582».threeInvGenSet_symm`,
  `Papers.«arxiv-2304.07582».one_notMem_threeInvGenSet`,
  `Papers.«arxiv-2304.07582».closure_threeInvGenSet`, and
  `Papers.«arxiv-2304.07582».infinite_threeInvGroup`: symmetry, exclusion of the identity, group
  generation, and infiniteness of `(ThreeInvGroup, threeInvGenSet)`.
* `Papers.«arxiv-2304.07582».exists_evenShift_forcing_pattern`: arbitrary-radius forcing patterns in
  `evenShift ThreeInvGroup threeInvGenSet`.

## Source correspondence

* `main.tex` (`arXiv:2304.07582`):
  - Section 4.1.2, line 867 (strong-irreducibility analysis of `S_{\mathrm{even}}`):
    `ThreeInvGroup`, `threeInvGen`, `threeInvGenSet`, `threeInvGenSet_symm`,
    `one_notMem_threeInvGenSet`, `closure_threeInvGenSet`, `infinite_threeInvGroup`,
    `exists_evenShift_forcing_pattern`.

## Formalization notes

At line 867 of `main.tex` (`arXiv:2304.07582v2`), it is stated that for
every infinite finitely generated group $H$ with finite symmetric generating set $S \not\ni e$, the
even shift $S_{\mathrm{even}}$ is strongly irreducible with separation set $K = (S \cup \{e\})^2$.
On `ThreeInvGroup` $= (\mathbb{Z}/2\mathbb{Z})^{*3}$ with `threeInvGenSet` (whose Cayley graph is
the infinite $3$-regular tree), `exists_evenShift_forcing_pattern` shows that for every
$R \in \mathbb{N}$ there exist a finite support $F_u$ at Cayley distance at least $R + 2$ from
`threeInvGen 0` and an admissible configuration $x_u \in S_{\mathrm{even}}$ forcing
$x(\mathrm{threeInvGen}\;0) = \mathrm{true}$ for every $x \in S_{\mathrm{even}}$ agreeing with $x_u$
on $F_u$, which is incompatible with strong irreducibility against `fun _ ↦ false`.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_07582

open Set SymbolicDynamics SymbolicDynamics.FullShift

/-! ### 1. Free product of three involutions and reduced-word tree structure -/

/-- The free product of three copies of `ℤ / 2ℤ`, whose Cayley graph with respect to the three
canonical involutions is the infinite `3`-regular tree. -/
abbrev ThreeInvGroup := Monoid.CoprodI (fun _ : Fin 3 ↦ Multiplicative (ZMod 2))

private abbrev ThreeFam : Fin 3 → Type := fun _ ↦ Multiplicative (ZMod 2)
private abbrev z2One : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
private lemma z2One_ne_one : z2One ≠ (1 : Multiplicative (ZMod 2)) := by decide
private lemma z2One_mul_self : z2One * z2One = (1 : Multiplicative (ZMod 2)) := by decide

private lemma eq_one_or_z2One (m : Multiplicative (ZMod 2)) : m = 1 ∨ m = z2One := by
  have hz : ∀ a : ZMod 2, a = 0 ∨ a = 1 := fun a ↦ by
    have hlt : a.val < 2 := a.val_lt
    rcases (by omega : a.val = 0 ∨ a.val = 1) with h0 | h1
    · exact Or.inl (ZMod.val_injective 2 (by simp [h0]))
    · exact Or.inr (ZMod.val_injective 2 (by simp [h1, ZMod.val_one]))
  exact (hz (Multiplicative.toAdd m)).imp
    (fun h ↦ Multiplicative.toAdd.injective (by simpa using h))
    (fun h ↦ Multiplicative.toAdd.injective (by simpa using h))

/-- The `i`-th involutive generator of `ThreeInvGroup`. -/
def threeInvGen (i : Fin 3) : ThreeInvGroup :=
  Monoid.CoprodI.of (M := fun _ : Fin 3 ↦ Multiplicative (ZMod 2)) (i := i)
    (Multiplicative.ofAdd 1)

/-- Definitional expansion of `threeInvGen`. -/
theorem threeInvGen_def (i : Fin 3) : threeInvGen i =
    Monoid.CoprodI.of (M := fun _ : Fin 3 ↦ Multiplicative (ZMod 2)) (i := i)
      (Multiplicative.ofAdd 1) := by rfl

/-- The canonical `3`-element generating set of `ThreeInvGroup`. -/
def threeInvGenSet : Finset ThreeInvGroup := Finset.univ.image threeInvGen

/-- Definitional expansion of `threeInvGenSet`. -/
theorem threeInvGenSet_def : threeInvGenSet = Finset.univ.image threeInvGen := by rfl

/-- Membership characterization of `threeInvGenSet`. -/
@[simp, grind =] theorem mem_threeInvGenSet_iff {g : ThreeInvGroup} :
    g ∈ threeInvGenSet ↔ ∃ i : Fin 3, threeInvGen i = g := by simp [threeInvGenSet]

/-- Each generator `threeInvGen i` is an involution. -/
theorem threeInvGen_mul_self (i : Fin 3) : threeInvGen i * threeInvGen i = 1 := by
  rw [threeInvGen_def, ← map_mul, z2One_mul_self, map_one]

/-- The inverse of `threeInvGen i` is `threeInvGen i`. -/
@[simp] theorem threeInvGen_inv (i : Fin 3) : (threeInvGen i)⁻¹ = threeInvGen i :=
  inv_eq_of_mul_eq_one_right (threeInvGen_mul_self i)

/-- Every generator `threeInvGen i` is distinct from `1`. -/
theorem threeInvGen_ne_one (i : Fin 3) : threeInvGen i ≠ 1 := fun h ↦ by
  rw [threeInvGen_def, ← map_one (Monoid.CoprodI.of (M := ThreeFam) (i := i))] at h
  exact z2One_ne_one (Monoid.CoprodI.of_injective (M := ThreeFam) i h)

/-- The generating set `threeInvGenSet` is closed under inversion. -/
theorem threeInvGenSet_symm : ∀ s ∈ threeInvGenSet, s⁻¹ ∈ threeInvGenSet := fun s hs ↦ by
  obtain ⟨i, rfl⟩ := mem_threeInvGenSet_iff.mp hs
  rw [threeInvGen_inv]; exact mem_threeInvGenSet_iff.mpr ⟨i, rfl⟩

/-- The identity element `1` does not belong to `threeInvGenSet`. -/
theorem one_notMem_threeInvGenSet : (1 : ThreeInvGroup) ∉ threeInvGenSet := fun h ↦ by
  obtain ⟨i, hi⟩ := mem_threeInvGenSet_iff.mp h; exact threeInvGen_ne_one i hi

/-- The three involutive generators generate `ThreeInvGroup`. -/
theorem closure_threeInvGenSet : Subgroup.closure (threeInvGenSet : Set ThreeInvGroup) = ⊤ := by
  rw [eq_top_iff]; intro g _
  induction g using Monoid.CoprodI.induction_on with
  | one => exact Subgroup.one_mem _
  | of i m =>
    rcases eq_one_or_z2One m with rfl | rfl
    · rw [map_one]; exact Subgroup.one_mem _
    · exact Subgroup.subset_closure (Finset.mem_coe.mpr (mem_threeInvGenSet_iff.mpr ⟨i, rfl⟩))
  | mul x y hx hy => exact Subgroup.mul_mem _ (hx (Subgroup.mem_top x)) (hy (Subgroup.mem_top y))

private def revWord (g : ThreeInvGroup) : Monoid.CoprodI.Word ThreeFam :=
  Monoid.CoprodI.Word.equiv g⁻¹

private lemma revWord_injective : Function.Injective revWord :=
  Monoid.CoprodI.Word.equiv.injective.comp inv_injective

private lemma revWord_one : revWord 1 = Monoid.CoprodI.Word.empty := by
  simp [revWord, Monoid.CoprodI.Word.equiv]

private lemma revWord_mul_gen (g : ThreeInvGroup) (i : Fin 3) :
    revWord (g * threeInvGen i) = threeInvGen i • revWord g := by
  simp only [revWord, mul_inv_rev, threeInvGen_inv, Monoid.CoprodI.Word.equiv,
    Equiv.coe_fn_mk, mul_smul]

private lemma revWord_mul_gen_of_fstIdx_ne {g : ThreeInvGroup} {i : Fin 3}
    (h : (revWord g).fstIdx ≠ some i) :
    revWord (g * threeInvGen i) =
      Monoid.CoprodI.Word.cons (M := ThreeFam) (i := i) z2One (revWord g) h z2One_ne_one := by
  rw [revWord_mul_gen, threeInvGen_def, ← Monoid.CoprodI.Word.cons_eq_smul]

private lemma revWord_mul_gen_of_fstIdx_eq {g : ThreeInvGroup} {i : Fin 3}
    (h : (revWord g).fstIdx = some i) :
    (revWord g).toList = ⟨i, z2One⟩ :: (revWord (g * threeInvGen i)).toList := by
  set p : Monoid.CoprodI.Word.Pair ThreeFam i := Monoid.CoprodI.Word.equivPair i (revWord g)
  have heq : Monoid.CoprodI.Word.rcons p = revWord g :=
    (Monoid.CoprodI.Word.equivPair i).symm_apply_apply (revWord g)
  have hhead_ne : p.head ≠ 1 := fun h1 ↦ by
    rw [Monoid.CoprodI.Word.rcons, dite_eq_left h1] at heq
    exact p.fstIdx_ne ((congrArg Monoid.CoprodI.Word.fstIdx heq).trans h)
  have hhead : p.head = z2One := (eq_one_or_z2One p.head).resolve_left hhead_ne
  have hsmul : revWord (g * threeInvGen i) = p.tail := by
    rw [revWord_mul_gen, threeInvGen_def, Monoid.CoprodI.Word.of_smul_def]
    change Monoid.CoprodI.Word.rcons (M := ThreeFam) (i := i)
      ⟨z2One * p.head, p.tail, p.fstIdx_ne⟩ = p.tail
    rw [hhead, z2One_mul_self, Monoid.CoprodI.Word.rcons, dite_eq_left rfl]
  rw [Monoid.CoprodI.Word.rcons, dite_eq_right hhead_ne] at heq
  rw [← heq, hsmul]; simp [Monoid.CoprodI.Word.cons, hhead]

private def wordLen (g : ThreeInvGroup) : ℕ := (revWord g).toList.length
private lemma wordLen_one : wordLen 1 = 0 := by simp [wordLen, revWord_one]
private lemma wordLen_eq_zero_iff {g : ThreeInvGroup} : wordLen g = 0 ↔ g = 1 :=
  ⟨fun h ↦ revWord_injective (Monoid.CoprodI.Word.ext (by
      simpa [wordLen, revWord_one] using List.eq_nil_of_length_eq_zero h)),
    fun h ↦ h ▸ wordLen_one⟩

private lemma wordLen_mul_gen_of_fstIdx_ne {g : ThreeInvGroup} {i : Fin 3}
    (h : (revWord g).fstIdx ≠ some i) : wordLen (g * threeInvGen i) = wordLen g + 1 := by
  simp [wordLen, revWord_mul_gen_of_fstIdx_ne h, Monoid.CoprodI.Word.cons]

private lemma wordLen_mul_gen_le (g : ThreeInvGroup) (i : Fin 3) :
    wordLen (g * threeInvGen i) ≤ wordLen g + 1 := by
  by_cases h : (revWord g).fstIdx = some i
  · have hlen : wordLen g = wordLen (g * threeInvGen i) + 1 := by
      simpa [wordLen] using congrArg List.length (revWord_mul_gen_of_fstIdx_eq h)
    omega
  · rw [wordLen_mul_gen_of_fstIdx_ne h]

private def lastGen (g : ThreeInvGroup) : Fin 3 := (revWord g).fstIdx.getD 0
private def parentOf (g : ThreeInvGroup) : ThreeInvGroup := g * threeInvGen (lastGen g)
private def childL (g : ThreeInvGroup) : ThreeInvGroup := g * threeInvGen (lastGen g + 1)
private def childR (g : ThreeInvGroup) : ThreeInvGroup := g * threeInvGen (lastGen g + 2)

private lemma fstIdx_ne_add (g : ThreeInvGroup) (k : Fin 3) (hk : k ≠ 0) :
    (revWord g).fstIdx ≠ some (lastGen g + k) := by
  cases h : (revWord g).fstIdx with
  | none => simp
  | some i =>
    simp only [lastGen, h, Option.getD_some, ne_eq, Option.some.injEq]
    fin_cases i <;> fin_cases k <;> simp_all

private lemma fstIdx_ne_add_one (g : ThreeInvGroup) : (revWord g).fstIdx ≠ some (lastGen g + 1) :=
  fstIdx_ne_add g 1 (by decide)
private lemma fstIdx_ne_add_two (g : ThreeInvGroup) : (revWord g).fstIdx ≠ some (lastGen g + 2) :=
  fstIdx_ne_add g 2 (by decide)

private lemma parentOf_one : parentOf 1 = threeInvGen 0 := by
  simp [parentOf, lastGen, revWord_one, Monoid.CoprodI.Word.fstIdx]

private lemma parentOf_mul_add (g : ThreeInvGroup) (k : Fin 3) (hk : k ≠ 0) :
    parentOf (g * threeInvGen (lastGen g + k)) = g := by
  have hlg : lastGen (g * threeInvGen (lastGen g + k)) = lastGen g + k := by
    rw [lastGen, revWord_mul_gen_of_fstIdx_ne (fstIdx_ne_add g k hk),
      Monoid.CoprodI.Word.fstIdx_cons, Option.getD_some]
  rw [parentOf, hlg, mul_assoc, threeInvGen_mul_self, mul_one]

private lemma parentOf_childL (g : ThreeInvGroup) : parentOf (childL g) = g :=
  parentOf_mul_add g 1 (by decide)
private lemma parentOf_childR (g : ThreeInvGroup) : parentOf (childR g) = g :=
  parentOf_mul_add g 2 (by decide)
private lemma wordLen_childL (g : ThreeInvGroup) : wordLen (childL g) = wordLen g + 1 :=
  wordLen_mul_gen_of_fstIdx_ne (fstIdx_ne_add_one g)
private lemma wordLen_childR (g : ThreeInvGroup) : wordLen (childR g) = wordLen g + 1 :=
  wordLen_mul_gen_of_fstIdx_ne (fstIdx_ne_add_two g)

/-- `ThreeInvGroup` is infinite. -/
theorem infinite_threeInvGroup : Infinite ThreeInvGroup := by
  have hlen : ∀ n : ℕ, wordLen (childL^[n] 1) = n := fun n ↦ by
    induction n with
    | zero => exact wordLen_one
    | succ n ih => rw [Function.iterate_succ_apply', wordLen_childL, ih]
  exact Infinite.of_injective (fun n ↦ childL^[n] 1) fun m n h ↦ by
    have hm := congrArg wordLen h; rwa [hlen m, hlen n] at hm

/-! ### 2. Binary subtrees and arbitrary-radius forcing patterns -/

private lemma adj_three_cases {g w : ThreeInvGroup}
    (hadj : (SimpleGraph.mulCayley (threeInvGenSet : Set ThreeInvGroup)).Adj g w) :
    w = parentOf g ∨ w = childL g ∨ w = childR g := by
  obtain ⟨s, hs⟩ := (mulCayley_adj_iff_exists_mem threeInvGenSet_symm
    one_notMem_threeInvGenSet).mp hadj
  obtain ⟨i, hi⟩ := mem_threeInvGenSet_iff.mp s.2
  have hw : w = g * threeInvGen i := by rw [← hs, hi]
  have h3 : i = lastGen g ∨ i = lastGen g + 1 ∨ i = lastGen g + 2 := by
    generalize lastGen g = j; fin_cases i <;> fin_cases j <;> decide
  rcases h3 with rfl | rfl | rfl
  · exact Or.inl hw
  · exact Or.inr (Or.inl hw)
  · exact Or.inr (Or.inr hw)

private def avoidZero (g : ThreeInvGroup) : Prop :=
  (revWord g).toList.getLast?.map Sigma.fst ≠ some 0
private lemma avoidZero_one : avoidZero 1 := by simp [avoidZero, revWord_one]
private lemma not_avoidZero_gen0 : ¬ avoidZero (threeInvGen 0) := by
  have hne : (revWord 1).fstIdx ≠ some 0 := by simp [revWord_one, Monoid.CoprodI.Word.fstIdx]
  have hr : revWord (threeInvGen 0) =
      Monoid.CoprodI.Word.cons (M := ThreeFam) (i := 0) z2One (revWord 1) hne z2One_ne_one := by
    simpa only [one_mul] using revWord_mul_gen_of_fstIdx_ne hne
  simp [avoidZero, hr, revWord_one, Monoid.CoprodI.Word.cons]

private lemma avoidZero_mul_gen_of_ne_one {g : ThreeInvGroup} (hg : avoidZero g) (hg1 : g ≠ 1)
    (i : Fin 3) : avoidZero (g * threeInvGen i) := by
  have hnil : (revWord g).toList ≠ [] := fun h ↦ hg1 (wordLen_eq_zero_iff.mp (by simp [wordLen, h]))
  by_cases hfst : (revWord g).fstIdx = some i
  · have hlist := revWord_mul_gen_of_fstIdx_eq hfst
    cases htail : (revWord (g * threeInvGen i)).toList with
    | nil => simp [avoidZero, htail]
    | cons a l =>
      have hlast : (revWord g).toList.getLast? = (revWord (g * threeInvGen i)).toList.getLast? := by
        rw [hlist, htail, List.getLast?_cons_cons]
      simpa [avoidZero, hlast] using hg
  · have hlast : (revWord (g * threeInvGen i)).toList.getLast? = (revWord g).toList.getLast? := by
      rw [revWord_mul_gen_of_fstIdx_ne hfst, Monoid.CoprodI.Word.cons_toList]
      cases hgl : (revWord g).toList with
      | nil => exact (hnil hgl).elim
      | cons a l => simp
    simpa [avoidZero, hlast] using hg

private lemma avoidZero_mul_add {g : ThreeInvGroup} (hg : avoidZero g) (k : Fin 3) (hk : k ≠ 0) :
    avoidZero (g * threeInvGen (lastGen g + k)) := by
  by_cases hg1 : g = 1
  · subst hg1
    have hr := revWord_mul_gen_of_fstIdx_ne (fstIdx_ne_add 1 k hk)
    have hlg : lastGen 1 = 0 := by simp [lastGen, revWord_one, Monoid.CoprodI.Word.fstIdx]
    change (revWord (1 * threeInvGen (lastGen 1 + k))).toList.getLast?.map Sigma.fst ≠ some 0
    rw [hr, Monoid.CoprodI.Word.cons_toList, revWord_one, Monoid.CoprodI.Word.empty_toList]
    simp [hlg, hk]
  · exact avoidZero_mul_gen_of_ne_one hg hg1 _

private lemma avoidZero_childL {g : ThreeInvGroup} (hg : avoidZero g) : avoidZero (childL g) :=
  avoidZero_mul_add hg 1 (by decide)
private lemma avoidZero_childR {g : ThreeInvGroup} (hg : avoidZero g) : avoidZero (childR g) :=
  avoidZero_mul_add hg 2 (by decide)

private lemma wordLen_le_add_walk_length {u v : ThreeInvGroup}
    (p : (SimpleGraph.mulCayley (threeInvGenSet : Set ThreeInvGroup)).Walk u v) :
    wordLen v ≤ wordLen u + p.length := by
  induction p with
  | nil => simp
  | @cons a b c hadj q ih =>
    obtain ⟨s, hs⟩ := (mulCayley_adj_iff_exists_mem threeInvGenSet_symm
      one_notMem_threeInvGenSet).mp hadj
    obtain ⟨i, hi⟩ := mem_threeInvGenSet_iff.mp s.2
    have hstep : wordLen b ≤ wordLen a + 1 := by rw [← hs, ← hi]; exact wordLen_mul_gen_le a i
    simp only [SimpleGraph.Walk.length_cons]; omega

private lemma wordLen_add_one_le_walk_length {u v : ThreeInvGroup}
    (p : (SimpleGraph.mulCayley (threeInvGenSet : Set ThreeInvGroup)).Walk u v)
    (hu : ¬ avoidZero u) (hv : avoidZero v) : wordLen v + 1 ≤ p.length := by
  induction p with
  | nil => exact (hu hv).elim
  | @cons a b c hadj q ih =>
    simp only [SimpleGraph.Walk.length_cons]
    by_cases hb : avoidZero b
    · have hb1 : b = 1 := by
        by_contra hne
        obtain ⟨s, hs⟩ := (mulCayley_adj_iff_exists_mem threeInvGenSet_symm
          one_notMem_threeInvGenSet).mp hadj.symm
        obtain ⟨i, hi⟩ := mem_threeInvGenSet_iff.mp s.2
        exact hu (by rw [← hs, ← hi]; exact avoidZero_mul_gen_of_ne_one hb hne i)
      have hle := wordLen_le_add_walk_length q
      have hwb : wordLen b = 0 := hb1 ▸ wordLen_one
      omega
    · have := ih hb hv; omega

private def subtree (g : ThreeInvGroup) : ℕ → Finset ThreeInvGroup
  | 0 => {g}
  | d + 1 => insert g (subtree (childL g) d ∪ subtree (childR g) d)

private lemma self_mem_subtree (g : ThreeInvGroup) (d : ℕ) : g ∈ subtree g d := by
  cases d <;> simp [subtree]

private lemma subtree_mono (g : ThreeInvGroup) (d : ℕ) : subtree g d ⊆ subtree g (d + 1) := by
  induction d generalizing g with
  | zero => intro v hv; rw [Finset.mem_singleton.mp hv]; exact self_mem_subtree g 1
  | succ d ih =>
    intro v hv
    rw [subtree, Finset.mem_insert, Finset.mem_union] at hv
    rw [subtree, Finset.mem_insert, Finset.mem_union]
    rcases hv with rfl | hL | hR
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (ih (childL g) hL))
    · exact Or.inr (Or.inr (ih (childR g) hR))

private lemma subtree_props {g v : ThreeInvGroup} {d : ℕ} (hv : v ∈ subtree g d) :
    (revWord g).toList <:+ (revWord v).toList ∧ wordLen v ≤ wordLen g + d := by
  induction d generalizing g with
  | zero => rw [Finset.mem_singleton.mp hv]; exact ⟨List.suffix_refl _, le_rfl⟩
  | succ d ih =>
    simp only [subtree, Finset.mem_insert, Finset.mem_union] at hv
    rcases hv with rfl | hL | hR
    · exact ⟨List.suffix_refl _, by omega⟩
    · obtain ⟨hsuf, hlen⟩ := ih hL
      rw [childL, revWord_mul_gen_of_fstIdx_ne (fstIdx_ne_add_one g),
        Monoid.CoprodI.Word.cons_toList] at hsuf
      rw [wordLen_childL] at hlen; exact ⟨(List.suffix_cons _ _).trans hsuf, by omega⟩
    · obtain ⟨hsuf, hlen⟩ := ih hR
      rw [childR, revWord_mul_gen_of_fstIdx_ne (fstIdx_ne_add_two g),
        Monoid.CoprodI.Word.cons_toList] at hsuf
      rw [wordLen_childR] at hlen; exact ⟨(List.suffix_cons _ _).trans hsuf, by omega⟩

private lemma subtree_avoidZero {g v : ThreeInvGroup} {d : ℕ} (hg : avoidZero g)
    (hv : v ∈ subtree g d) : avoidZero v := by
  induction d generalizing g with
  | zero => rw [Finset.mem_singleton.mp hv]; exact hg
  | succ d ih =>
    simp only [subtree, Finset.mem_insert, Finset.mem_union] at hv
    rcases hv with rfl | hL | hR
    · exact hg
    · exact ih (avoidZero_childL hg) hL
    · exact ih (avoidZero_childR hg) hR

private lemma notMem_subtree_of_wordLen_lt {g c : ThreeInvGroup} (d : ℕ)
    (h : wordLen g < wordLen c) : g ∉ subtree c d := fun hm ↦ by
  have hle := (subtree_props hm).1.length_le
  change wordLen c ≤ wordLen g at hle; omega

private lemma subtree_card (g : ThreeInvGroup) (d : ℕ) : (subtree g d).card = 2 ^ (d + 1) - 1 := by
  induction d generalizing g with
  | zero => simp [subtree]
  | succ d ih =>
    have hgL : g ∉ subtree (childL g) d :=
      notMem_subtree_of_wordLen_lt d (by rw [wordLen_childL]; omega)
    have hgR : g ∉ subtree (childR g) d :=
      notMem_subtree_of_wordLen_lt d (by rw [wordLen_childR]; omega)
    have hdisj : Disjoint (subtree (childL g) d) (subtree (childR g) d) := by
      rw [Finset.disjoint_left]; intro v hvL hvR
      have hsL := (subtree_props hvL).1; have hsR := (subtree_props hvR).1
      rw [childL, revWord_mul_gen_of_fstIdx_ne (fstIdx_ne_add_one g),
        Monoid.CoprodI.Word.cons_toList] at hsL
      rw [childR, revWord_mul_gen_of_fstIdx_ne (fstIdx_ne_add_two g),
        Monoid.CoprodI.Word.cons_toList] at hsR
      obtain ⟨l₁, hl₁⟩ := hsL; obtain ⟨l₂, hl₂⟩ := hsR
      have hlen_eq : l₁.length = l₂.length := by
        have c1 := congrArg List.length hl₁; have c2 := congrArg List.length hl₂
        simp only [List.length_append, List.length_cons] at c1 c2; omega
      have heq := (List.append_inj (hl₁.trans hl₂.symm) hlen_eq).2
      simp only [List.cons.injEq, Sigma.mk.injEq, heq_eq_eq] at heq
      have hne : lastGen g + 1 ≠ lastGen g + 2 := by
        generalize lastGen g = j; fin_cases j <;> decide
      exact hne heq.1.1
    rw [subtree, Finset.card_insert_of_notMem (by simp [hgL, hgR]),
      Finset.card_union_of_disjoint hdisj, ih (childL g), ih (childR g)]
    have hpos : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow _ _ (by decide)
    have hpow : 2 ^ (d + 2) = 2 * 2 ^ (d + 1) := by ring
    omega

private lemma subtree_boundary (g : ThreeInvGroup) (d : ℕ) {v w : ThreeInvGroup}
    (hv : v ∈ subtree g d)
    (hadj : (SimpleGraph.mulCayley (threeInvGenSet : Set ThreeInvGroup)).Adj v w) :
    w ∈ subtree g d ∨ w = parentOf g ∨ (w ∈ subtree g (d + 1) ∧ wordLen w = wordLen g + d + 1) := by
  induction d generalizing g v with
  | zero =>
    rw [Finset.mem_singleton.mp hv] at hadj
    rcases adj_three_cases hadj with rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨by simp [subtree], by rw [wordLen_childL]⟩)
    · exact Or.inr (Or.inr ⟨by simp [subtree], by rw [wordLen_childR]⟩)
  | succ d ih =>
    rw [subtree, Finset.mem_insert, Finset.mem_union] at hv
    rcases hv with rfl | hL | hR
    · rcases adj_three_cases hadj with rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_union_left _ (self_mem_subtree _ d)))
      · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_union_right _ (self_mem_subtree _ d)))
    · rcases ih (childL g) hL hadj with hw | hw | ⟨hw_sub, hw_len⟩
      · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_union_left _ hw))
      · exact Or.inl ((parentOf_childL g ▸ hw) ▸ self_mem_subtree g (d + 1))
      · exact Or.inr (Or.inr ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ hw_sub), by
          rw [wordLen_childL] at hw_len; omega⟩)
    · rcases ih (childR g) hR hadj with hw | hw | ⟨hw_sub, hw_len⟩
      · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_union_right _ hw))
      · exact Or.inl ((parentOf_childR g ▸ hw) ▸ self_mem_subtree g (d + 1))
      · exact Or.inr (Or.inr ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _ hw_sub), by
          rw [wordLen_childR] at hw_len; omega⟩)

private lemma subtree_reachable (g : ThreeInvGroup) (d : ℕ)
    {x : ThreeInvGroup → Bool} (hx : ∀ v ∈ subtree g d, x v = true) {v : ThreeInvGroup}
    (hv : v ∈ subtree g d) :
    ((SimpleGraph.mulCayley (threeInvGenSet : Set ThreeInvGroup)).induce
      {h : ThreeInvGroup | x h = true}).Reachable
      ⟨g, hx g (self_mem_subtree g d)⟩ ⟨v, hx v hv⟩ := by
  induction d generalizing g with
  | zero =>
    have hv' : v = g := Finset.mem_singleton.mp hv; subst hv'; exact SimpleGraph.Reachable.rfl
  | succ d ih =>
    have step : ∀ (k : Fin 3) (hsub : ∀ u ∈ subtree (g * threeInvGen (lastGen g + k)) d,
        u ∈ subtree g (d + 1)) (hv' : v ∈ subtree (g * threeInvGen (lastGen g + k)) d),
        ((SimpleGraph.mulCayley (threeInvGenSet : Set ThreeInvGroup)).induce
          {h : ThreeInvGroup | x h = true}).Reachable
          ⟨g, hx g (self_mem_subtree g (d + 1))⟩ ⟨v, hx v hv⟩ := fun k hsub hv' ↦ by
      have hadj : ((SimpleGraph.mulCayley (threeInvGenSet : Set ThreeInvGroup)).induce
          {h : ThreeInvGroup | x h = true}).Adj ⟨g, hx g (self_mem_subtree g (d + 1))⟩
          ⟨g * threeInvGen (lastGen g + k), hx _ (hsub _ (self_mem_subtree _ d))⟩ :=
        (mulCayley_adj_iff_exists_mem threeInvGenSet_symm one_notMem_threeInvGenSet).mpr
          ⟨⟨threeInvGen (lastGen g + k), mem_threeInvGenSet_iff.mpr ⟨_, rfl⟩⟩, rfl⟩
      exact hadj.reachable.trans (ih _ (fun u hu ↦ hx u (hsub u hu)) hv')
    simp only [subtree, Finset.mem_insert, Finset.mem_union] at hv
    rcases hv with rfl | hL | hR
    · exact SimpleGraph.Reachable.rfl
    · exact step 1 (fun _ hu ↦ Finset.mem_insert_of_mem (Finset.mem_union_left _ hu)) hL
    · exact step 2 (fun _ hu ↦ Finset.mem_insert_of_mem (Finset.mem_union_right _ hu)) hR

/-- For every radius `R : ℕ`, there exist a finite support `F_u : Finset ThreeInvGroup` at Cayley
distance at least `R + 2` from `threeInvGen 0` and a configuration `x_u ∈ evenShift ThreeInvGroup
threeInvGenSet` such that every configuration in `evenShift ThreeInvGroup threeInvGenSet` agreeing
with `x_u` on `F_u` takes value `true` at `threeInvGen 0`. -/
theorem exists_evenShift_forcing_pattern (R : ℕ) :
    ∃ (F_u : Finset ThreeInvGroup) (x_u : ThreeInvGroup → Bool),
      x_u ∈ evenShift ThreeInvGroup threeInvGenSet ∧
      (∀ g ∈ F_u, R + 2 ≤
        (SimpleGraph.mulCayley (threeInvGenSet : Set ThreeInvGroup)).dist (threeInvGen 0) g) ∧
      (∀ x ∈ evenShift ThreeInvGroup threeInvGenSet,
        (∀ g ∈ F_u, x g = x_u g) → x (threeInvGen 0) = true) := by
  classical
  set Γ := SimpleGraph.mulCayley (threeInvGenSet : Set ThreeInvGroup)
  have hconn : Γ.Connected := mulCayley_connected_of_closure_eq_top closure_threeInvGenSet
  let T : Finset ThreeInvGroup := subtree 1 (R + 1)
  let S_u : Finset ThreeInvGroup := insert (threeInvGen 0) T
  let F_u : Finset ThreeInvGroup := (subtree 1 (R + 2)).filter fun g ↦ R + 1 ≤ wordLen g
  let x_u : ThreeInvGroup → Bool := fun g ↦ decide (g ∈ S_u)
  have h0_not_T : threeInvGen 0 ∉ T := fun h ↦
    not_avoidZero_gen0 (subtree_avoidZero avoidZero_one h)
  have hS_u_card : S_u.card = 2 ^ (R + 2) := by
    rw [Finset.card_insert_of_notMem h0_not_T, subtree_card 1 (R + 1)]
    have hpos : 1 ≤ 2 ^ (R + 2) := Nat.one_le_pow _ _ (by decide)
    have heq : R + 1 + 1 = R + 2 := by omega
    rw [heq]; omega
  have hxu_mem : x_u ∈ evenShift ThreeInvGroup threeInvGenSet := by
    rw [mem_evenShift_iff]; intro C _
    have hpre : (Γ.induce {h : ThreeInvGroup | x_u h = true}).Preconnected := by
      have h1S : (1 : ThreeInvGroup) ∈ S_u := Finset.mem_insert_of_mem (self_mem_subtree 1 (R + 1))
      have hreach1 : ∀ u : {h : ThreeInvGroup | x_u h = true},
          (Γ.induce {h : ThreeInvGroup | x_u h = true}).Reachable ⟨1, by simp [x_u, h1S]⟩ u :=
        fun u ↦ by
          rcases Finset.mem_insert.mp (of_decide_eq_true u.2) with hu0 | huT
          · have hadj : (Γ.induce {h : ThreeInvGroup | x_u h = true}).Adj
                ⟨1, by simp [x_u, h1S]⟩ u :=
              (mulCayley_adj_iff_exists_mem threeInvGenSet_symm one_notMem_threeInvGenSet).mpr
                ⟨⟨threeInvGen 0, mem_threeInvGenSet_iff.mpr ⟨0, rfl⟩⟩, by simpa using hu0.symm⟩
            exact hadj.reachable
          · exact subtree_reachable 1 (R + 1) (fun v hv ↦ by
              simp only [x_u, S_u, decide_eq_true_eq]; exact Finset.mem_insert_of_mem hv) huT
      exact fun u w ↦ (hreach1 u).symm.trans (hreach1 w)
    have hsupp : C.supp = Set.univ := by
      ext u; simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, mem_univ, iff_true]
      obtain ⟨w, rfl⟩ := C.exists_rep; exact SimpleGraph.ConnectedComponent.sound (hpre u w)
    have hset : {h : ThreeInvGroup | x_u h = true} = (S_u : Set ThreeInvGroup) := by
      ext h; simp [x_u]
    rw [hsupp, Set.ncard_univ, Nat.card_coe_set_eq, hset, Set.ncard_coe_finset, hS_u_card]
    exact ⟨2 ^ (R + 1), by ring⟩
  have hdist : ∀ g ∈ F_u, R + 2 ≤ Γ.dist (threeInvGen 0) g := fun g hg ↦ by
    obtain ⟨hg_sub, hlen⟩ := Finset.mem_filter.mp hg
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist (threeInvGen 0) g
    have hbound := wordLen_add_one_le_walk_length p not_avoidZero_gen0
      (subtree_avoidZero avoidZero_one hg_sub)
    omega
  have hforce : ∀ x ∈ evenShift ThreeInvGroup threeInvGenSet,
      (∀ g ∈ F_u, x g = x_u g) → x (threeInvGen 0) = true := by
    intro x hx hagree
    have hlevel1 : ∀ g ∈ T, wordLen g = R + 1 → x g = true := fun g hgT hlen ↦ by
      have hgF : g ∈ F_u := Finset.mem_filter.mpr ⟨subtree_mono 1 (R + 1) hgT, by omega⟩
      rw [hagree g hgF]; simp [x_u, S_u, hgT]
    have hlevel2 : ∀ g ∈ subtree 1 (R + 2), wordLen g = R + 2 → x g = false := fun g hg2 hlen ↦ by
      have hgF : g ∈ F_u := Finset.mem_filter.mpr ⟨hg2, by omega⟩
      have hgnotS : g ∉ S_u := by
        simp only [S_u, Finset.mem_insert, not_or]
        refine ⟨fun h0 ↦ not_avoidZero_gen0 (h0 ▸ subtree_avoidZero avoidZero_one hg2),
          fun hgT ↦ ?_⟩
        have := (subtree_props hgT).2; rw [wordLen_one] at this; omega
      rw [hagree g hgF]; simp [x_u, hgnotS]
    have hparent_of_sub : ∀ (d : ℕ) (g : ThreeInvGroup),
        subtree g (d + 1) ⊆ subtree 1 (R + 2) → wordLen g + d = R + 1 →
        (∀ v ∈ subtree g d, x v = true) → x (parentOf g) = true := by
      intro d g hsub_top hgd hsub; by_contra hpf
      have hpf' : x (parentOf g) = false := Bool.eq_false_iff.mpr hpf
      let C := (Γ.induce {h : ThreeInvGroup | x h = true}).connectedComponentMk
        ⟨g, hsub g (self_mem_subtree g d)⟩
      have himg : Subtype.val '' C.supp = (subtree g d : Set ThreeInvGroup) := by
        ext v; refine ⟨?_, fun hv ↦ ?_⟩
        · rintro ⟨u, hu, rfl⟩
          obtain ⟨p⟩ := C.reachable_of_mem_supp
            SimpleGraph.ConnectedComponent.connectedComponentMk_mem hu
          have hstay : ∀ {a b : {h : ThreeInvGroup | x h = true}},
              (Γ.induce {h : ThreeInvGroup | x h = true}).Walk a b →
              a.1 ∈ subtree g d → b.1 ∈ subtree g d := by
            intro a b q; induction q with
            | nil => exact id
            | @cons a₁ a₂ a₃ hadj q' ih =>
              intro ha₁
              have hadj' : Γ.Adj a₁.1 a₂.1 := hadj
              rcases subtree_boundary g d ha₁ hadj' with ha₂ | ha₂ | ⟨ha₂_sub, ha₂_len⟩
              · exact ih ha₂
              · exact (Bool.false_ne_true ((ha₂ ▸ hpf').symm.trans a₂.2)).elim
              · exact (Bool.false_ne_true
                  ((hlevel2 a₂.1 (hsub_top ha₂_sub) (by omega)).symm.trans a₂.2)).elim
          exact hstay p (self_mem_subtree g d)
        · exact ⟨⟨v, hsub v hv⟩, (SimpleGraph.ConnectedComponent.mem_supp_iff C _).mpr
            (SimpleGraph.ConnectedComponent.sound (subtree_reachable g d hsub hv).symm), rfl⟩
      have hfinC : C.supp.Finite :=
        (himg ▸ (subtree g d).finite_toSet).of_finite_image Subtype.val_injective.injOn
      have hcardC : C.supp.ncard = 2 ^ (d + 1) - 1 := by
        rw [← Set.ncard_image_of_injective C.supp Subtype.val_injective, himg,
          Set.ncard_coe_finset, subtree_card g d]
      have hoddC : Odd (2 ^ (d + 1) - 1) := by
        refine ⟨2 ^ d - 1, ?_⟩
        have hpos : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
        have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
        omega
      exact (Nat.not_even_iff_odd.mpr hoddC) (hcardC ▸ mem_evenShift_iff.mp hx C hfinC)
    have hind : ∀ (d : ℕ) (g : ThreeInvGroup),
        subtree g (d + 1) ⊆ subtree 1 (R + 2) → subtree g d ⊆ T → wordLen g + d = R + 1 →
        (∀ v ∈ subtree g d, x v = true) ∧ x (parentOf g) = true := by
      intro d; induction d with
      | zero =>
        intro g hsub2 hsubT hgd
        have hsub : ∀ v ∈ subtree g 0, x v = true := fun v hv ↦ by
          rw [Finset.mem_singleton.mp hv]; exact hlevel1 g (hsubT (self_mem_subtree g 0)) (by omega)
        exact ⟨hsub, hparent_of_sub 0 g hsub2 hgd hsub⟩
      | succ d ih =>
        intro g hsub2 hsubT hgd
        have ihL := ih (childL g) (fun u hu ↦ hsub2 (Finset.mem_insert_of_mem
          (Finset.mem_union_left _ hu))) (fun u hu ↦ hsubT (Finset.mem_insert_of_mem
          (Finset.mem_union_left _ hu))) (by rw [wordLen_childL]; omega)
        have ihR := ih (childR g) (fun u hu ↦ hsub2 (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ hu))) (fun u hu ↦ hsubT (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ hu))) (by rw [wordLen_childR]; omega)
        have hsub : ∀ v ∈ subtree g (d + 1), x v = true := fun v hv ↦ by
          simp only [subtree, Finset.mem_insert, Finset.mem_union] at hv
          rcases hv with rfl | hL | hR
          · simpa [parentOf_childL] using ihL.2
          · exact ihL.1 v hL
          · exact ihR.1 v hR
        exact ⟨hsub, hparent_of_sub (d + 1) g hsub2 hgd hsub⟩
    have hfinal := (hind (R + 1) 1 Subset.rfl Subset.rfl (by simp [wordLen_one])).2
    rwa [parentOf_one] at hfinal
  exact ⟨F_u, x_u, hxu_mem, hdist, hforce⟩

end Papers.arxiv_2304_07582
