module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
R. M. Khakimov, M. T. Makhammadaliev, and F. H. Haydarov, "New class of Gibbs measures for two
state Hard-Core model on a Cayley tree", arXiv:2306.03429 (v1), https://arxiv.org/abs/2306.03429.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.List.Chain

import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Cayley Tree Group $G_k$ and Rooted Half-Tree $\mathrm{HalfTree}(k)$

This module formalizes the Cayley tree group $G_k$ (the free product of $k + 1$ cyclic groups of
order $2$), its Cayley tree graph, and the rooted $k$-ary half-tree $\mathrm{HalfTree}(k)$ with
spheres $W_n$, balls $V_n$, direct successors $S(x)$, and the canonical half-tree embedding into
$G_k$.

## Main declarations

* `CayleyGroup`: the free product $G_k = \ast_{i=1}^{k+1} \mathbb{Z}/2\mathbb{Z}$ realized as
  reduced alternating words over `Fin (k + 1)`, with its `Group` instance, generators `gen`, and
  universal property `CayleyGroup.lift`.
* `cayleyTreeGraph`, `cayleyTreeGraph_isTree`: the Cayley graph of $G_k$, proved to be a tree,
  with `directSucc`, `parent`, and `genCount`.
* `HalfTree`, `halfTreeGraph`, `halfTreeGraph_isTree`: the rooted $k$-ary half-tree, its spheres
  `halfSphere`, balls `halfBall`, successor sets `halfSucc`, geometric identity
  `mul_card_halfBall`, and graph embedding `halfTreeToCayley`.

## Source correspondence

Formalizes the Cayley tree and half-tree preliminaries of `arXiv:2306.03429v1`
(`HC-2-AGM.tex`, Section 1, lines 62–74 and 179–189, and Section 2, line 207).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_03429

/-! ### Acyclicity Criterion via Depth and Unique Parent -/

private lemma isAcyclic_of_unique_parent {V : Type*} {G : SimpleGraph V} (d : V → ℕ)
    (hstep : ∀ ⦃u v : V⦄, G.Adj u v → d v = d u + 1 ∨ d u = d v + 1)
    (hparent : ∀ ⦃u v w : V⦄, G.Adj u v → G.Adj u w →
      d v + 1 = d u → d w + 1 = d u → v = w) :
    G.IsAcyclic := by
  classical
  intro v₀ c hc
  have hne : c.support.toFinset.Nonempty :=
    ⟨v₀, List.mem_toFinset.2 c.start_mem_support⟩
  obtain ⟨u, hu_fin, hu_max⟩ := Finset.exists_max_image c.support.toFinset d hne
  have hu : u ∈ c.support := List.mem_toFinset.1 hu_fin
  let c' := c.rotate u hu
  have hc' : c'.IsCycle := hc.rotate hu
  have hnotnil : ¬ c'.Nil := hc'.not_nil
  have h_snd_adj : G.Adj u c'.snd := c'.adj_snd hnotnil
  have h_pen_adj : G.Adj u c'.penultimate := (c'.adj_penultimate hnotnil).symm
  have h_snd_mem : c'.snd ∈ c.support :=
    (c.mem_support_rotate_iff u hu).1 (c'.getVert_mem_support 1)
  have h_pen_mem : c'.penultimate ∈ c.support :=
    (c.mem_support_rotate_iff u hu).1 (c'.getVert_mem_support (c'.length - 1))
  have h_snd_le : d c'.snd ≤ d u := hu_max _ (List.mem_toFinset.2 h_snd_mem)
  have h_pen_le : d c'.penultimate ≤ d u := hu_max _ (List.mem_toFinset.2 h_pen_mem)
  have h_snd_eq : d c'.snd + 1 = d u := by
    rcases hstep h_snd_adj with h | h <;> omega
  have h_pen_eq : d c'.penultimate + 1 = d u := by
    rcases hstep h_pen_adj with h | h <;> omega
  exact hc'.snd_ne_penultimate (hparent h_snd_adj h_pen_adj h_snd_eq h_pen_eq)

/-! ### Section 1: Cayley Tree Group $G_k$ -/

/-- The Cayley tree group $G_k$, the free product of $k + 1$ cyclic groups of order $2$,
represented as reduced words over `Fin (k + 1)` with no adjacent equal letters. -/
def CayleyGroup (k : ℕ) : Type :=
  { l : List (Fin (k + 1)) // l.IsChain (· ≠ ·) }

/-- Extensionality for `CayleyGroup k` by equality of underlying reduced words. -/
@[ext]
theorem CayleyGroup.ext {k : ℕ} {x y : CayleyGroup k} (h : x.1 = y.1) : x = y :=
  Subtype.ext h

/-- Decidable equality on `CayleyGroup k`, inherited from lists of `Fin (k + 1)`. -/
instance CayleyGroup.instDecidableEq (k : ℕ) : DecidableEq (CayleyGroup k) :=
  inferInstanceAs (DecidableEq { l : List (Fin (k + 1)) // l.IsChain (· ≠ ·) })

/-- Left action of generator `a` on a reduced list over `Fin (k + 1)`. -/
def actGenList {k : ℕ} (a : Fin (k + 1)) : List (Fin (k + 1)) → List (Fin (k + 1))
  | [] => [a]
  | b :: l => if a = b then l else a :: b :: l

lemma actGenList_isChain {k : ℕ} (a : Fin (k + 1)) {l : List (Fin (k + 1))}
    (hl : l.IsChain (· ≠ ·)) : (actGenList a l).IsChain (· ≠ ·) := by
  cases l with
  | nil => exact List.isChain_singleton a
  | cons b t =>
    dsimp [actGenList]
    split_ifs with h
    · exact hl.tail
    · exact List.isChain_cons_cons.2 ⟨h, hl⟩

lemma actGenList_invol {k : ℕ} (a : Fin (k + 1)) {l : List (Fin (k + 1))}
    (hl : l.IsChain (· ≠ ·)) : actGenList a (actGenList a l) = l := by
  cases l with
  | nil => simp [actGenList]
  | cons b t =>
    dsimp [actGenList]
    split_ifs with h
    · subst h
      cases t with
      | nil => rfl
      | cons c t' =>
        have hbc : a ≠ c := (List.isChain_cons_cons.1 hl).1
        simp [hbc]
    · simp

/-- Left action of generator `a` on `CayleyGroup k`. -/
def actGen {k : ℕ} (a : Fin (k + 1)) (x : CayleyGroup k) : CayleyGroup k :=
  ⟨actGenList a x.1, actGenList_isChain a x.2⟩

lemma actGen_invol {k : ℕ} (a : Fin (k + 1)) (x : CayleyGroup k) :
    actGen a (actGen a x) = x :=
  CayleyGroup.ext (actGenList_invol a x.2)

/-- Left action of a word `l` over `Fin (k + 1)` on `CayleyGroup k`. -/
def actWord {k : ℕ} : List (Fin (k + 1)) → CayleyGroup k → CayleyGroup k
  | [], y => y
  | a :: l, y => actGen a (actWord l y)

lemma actWord_append {k : ℕ} (l₁ l₂ : List (Fin (k + 1))) (y : CayleyGroup k) :
    actWord (l₁ ++ l₂) y = actWord l₁ (actWord l₂ y) := by
  induction l₁ with
  | nil => rfl
  | cons a t ih => simp [actWord, ih]

lemma actWord_nil_right {k : ℕ} {l : List (Fin (k + 1))} (hl : l.IsChain (· ≠ ·)) :
    actWord l ⟨[], .nil⟩ = ⟨l, hl⟩ := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ht : t.IsChain (· ≠ ·) := hl.tail
    change actGen a (actWord t ⟨[], .nil⟩) = ⟨a :: t, hl⟩
    rw [ih ht]
    apply CayleyGroup.ext
    cases t with
    | nil => rfl
    | cons b t' =>
      have hab : a ≠ b := (List.isChain_cons_cons.1 hl).1
      simp [actGen, actGenList, hab]

lemma actWord_actGen {k : ℕ} (a : Fin (k + 1)) (u z : CayleyGroup k) :
    actWord (actGen a u).1 z = actGen a (actWord u.1 z) := by
  rcases u with ⟨l, hl⟩
  cases l with
  | nil => rfl
  | cons b t =>
    by_cases h : a = b
    · subst h
      have hact : (actGen a ⟨a :: t, hl⟩).1 = t := by simp [actGen, actGenList]
      rw [hact]
      change actWord t z = actGen a (actGen a (actWord t z))
      exact (actGen_invol a (actWord t z)).symm
    · have hact : (actGen a ⟨b :: t, hl⟩).1 = a :: b :: t := by simp [actGen, actGenList, h]
      rw [hact]
      rfl

lemma actWord_assoc {k : ℕ} (l : List (Fin (k + 1))) (y z : CayleyGroup k) :
    actWord (actWord l y).1 z = actWord l (actWord y.1 z) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [actWord, actWord_actGen, ih]

lemma actWord_reverse_cancel {k : ℕ} (l : List (Fin (k + 1))) (y : CayleyGroup k) :
    actWord l.reverse (actWord l y) = y := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp [actWord, actWord_append, actGen_invol, ih]

/-- The group structure on `CayleyGroup k`, where multiplication is reduced word concatenation
and inversion reverses reduced words. -/
instance CayleyGroup.instGroup (k : ℕ) : Group (CayleyGroup k) where
  one := ⟨[], .nil⟩
  mul x y := actWord x.1 y
  inv x := ⟨x.1.reverse, List.isChain_reverse.2 (x.2.imp fun _ _ h ↦ h.symm)⟩
  mul_assoc x y z := actWord_assoc x.1 y z
  one_mul _ := rfl
  mul_one x := actWord_nil_right x.2
  inv_mul_cancel x := by
    change actWord x.1.reverse x = ⟨[], .nil⟩
    have hx : x = actWord x.1 ⟨[], .nil⟩ := (actWord_nil_right x.2).symm
    conv_lhs => arg 2; rw [hx]
    exact actWord_reverse_cancel x.1 ⟨[], .nil⟩

@[simp]
theorem CayleyGroup.one_val (k : ℕ) : (1 : CayleyGroup k).1 = [] :=
  rfl

@[simp, grind =]
theorem CayleyGroup.inv_val {k : ℕ} (x : CayleyGroup k) : x⁻¹.1 = x.1.reverse :=
  rfl

/-- The `i`-th canonical involution generator $a_i$ of `CayleyGroup k`. -/
def gen {k : ℕ} (i : Fin (k + 1)) : CayleyGroup k :=
  ⟨[i], List.isChain_singleton i⟩

theorem gen_def {k : ℕ} (i : Fin (k + 1)) :
    gen i = ⟨[i], List.isChain_singleton i⟩ :=
  rfl

@[simp, grind =]
theorem gen_val {k : ℕ} (i : Fin (k + 1)) : (gen i).1 = [i] :=
  rfl

/-- Every canonical generator `gen i` of `CayleyGroup k` has order $2$. -/
@[simp, grind =]
theorem gen_mul_self {k : ℕ} (i : Fin (k + 1)) : gen i * gen i = 1 := by
  apply CayleyGroup.ext
  change actGenList i [i] = []
  simp [actGenList]

@[simp, grind =]
theorem gen_inv {k : ℕ} (i : Fin (k + 1)) : (gen i)⁻¹ = gen i :=
  CayleyGroup.ext rfl

/-- No canonical generator `gen i` equals the identity element of `CayleyGroup k`. -/
theorem gen_ne_one {k : ℕ} (i : Fin (k + 1)) : gen i ≠ 1 := by
  intro h
  have hval := congrArg Subtype.val h
  simp at hval

/-- The map `gen : Fin (k + 1) → CayleyGroup k` is injective. -/
theorem gen_injective (k : ℕ) : Function.Injective (gen (k := k)) := by
  intro i j h
  have hval := congrArg Subtype.val h
  simpa using hval

private lemma gen_mul_eq_actGen {k : ℕ} (i : Fin (k + 1)) (x : CayleyGroup k) :
    gen i * x = actGen i x :=
  rfl

/-- Every element of `CayleyGroup k` is the product of the generators in its reduced word. -/
theorem CayleyGroup.eq_prod_map_gen {k : ℕ} (x : CayleyGroup k) :
    x = (x.1.map gen).prod := by
  have hgo : ∀ (l : List (Fin (k + 1))) (hl : l.IsChain (· ≠ ·)),
      (⟨l, hl⟩ : CayleyGroup k) = (l.map gen).prod := by
    intro l
    induction l with
    | nil => intro hl; rfl
    | cons a t ih =>
      intro hl
      have ht : t.IsChain (· ≠ ·) := hl.tail
      have hsub : (⟨t, ht⟩ : CayleyGroup k) = (t.map gen).prod := ih ht
      rw [List.map_cons, List.prod_cons, ← hsub]
      change (⟨a :: t, hl⟩ : CayleyGroup k) = actGen a ⟨t, ht⟩
      apply CayleyGroup.ext
      cases t with
      | nil => rfl
      | cons b t' =>
        have hab : a ≠ b := (List.isChain_cons_cons.1 hl).1
        simp [actGen, actGenList, hab]
  exact hgo x.1 x.2

/-- Universal property of `CayleyGroup k`: any map `f : Fin (k + 1) → G` into a group `G`
whose images square to `1` extends to a group homomorphism `CayleyGroup k →* G`. -/
def CayleyGroup.lift {k : ℕ} {G : Type*} [Group G] (f : Fin (k + 1) → G)
    (hf : ∀ i, f i * f i = 1) : CayleyGroup k →* G where
  toFun x := (x.1.map f).prod
  map_one' := rfl
  map_mul' x y := by
    have hstep : ∀ (a : Fin (k + 1)) (u : CayleyGroup k),
        ((actGen a u).1.map f).prod = f a * (u.1.map f).prod := by
      intro a ⟨l, hl⟩
      cases l with
      | nil => simp [actGen, actGenList]
      | cons b t =>
        dsimp [actGen, actGenList]
        split_ifs with h
        · subst h
          simp [← mul_assoc, hf]
        · simp
    have hword : ∀ (l : List (Fin (k + 1))) (u : CayleyGroup k),
        ((actWord l u).1.map f).prod = (l.map f).prod * (u.1.map f).prod := by
      intro l u
      induction l with
      | nil => simp [actWord]
      | cons a t ih =>
        simp [actWord, hstep, ih, mul_assoc]
    exact hword x.1 y

theorem CayleyGroup.lift_def {k : ℕ} {G : Type*} [Group G] (f : Fin (k + 1) → G)
    (hf : ∀ i, f i * f i = 1) (x : CayleyGroup k) :
    CayleyGroup.lift f hf x = (x.1.map f).prod :=
  rfl

@[simp, grind =]
theorem CayleyGroup.lift_gen {k : ℕ} {G : Type*} [Group G] (f : Fin (k + 1) → G)
    (hf : ∀ i, f i * f i = 1) (i : Fin (k + 1)) :
    CayleyGroup.lift f hf (gen i) = f i := by
  simp [CayleyGroup.lift_def]

/-- Uniqueness in the universal property of `CayleyGroup k`: a homomorphism out of `CayleyGroup k`
is uniquely determined by its values on the generators `gen i`. -/
theorem CayleyGroup.lift_unique {k : ℕ} {G : Type*} [Group G] (f : Fin (k + 1) → G)
    (hf : ∀ i, f i * f i = 1) (φ : CayleyGroup k →* G) (hφ : ∀ i, φ (gen i) = f i) :
    φ = CayleyGroup.lift f hf := by
  ext x
  conv_lhs => rw [x.eq_prod_map_gen]
  rw [map_list_prod, List.map_map, CayleyGroup.lift_def]
  congr 1
  exact List.map_congr_left fun i _ ↦ hφ i

/-- Reduced word length `|x|` of an element `x` in `CayleyGroup k`. -/
def wordLen {k : ℕ} (x : CayleyGroup k) : ℕ :=
  x.1.length

theorem wordLen_def {k : ℕ} (x : CayleyGroup k) : wordLen x = x.1.length :=
  rfl

@[simp, grind =]
theorem wordLen_one (k : ℕ) : wordLen (1 : CayleyGroup k) = 0 :=
  rfl

@[simp, grind =]
theorem wordLen_eq_zero_iff {k : ℕ} {x : CayleyGroup k} : wordLen x = 0 ↔ x = 1 := by
  rw [wordLen_def, List.length_eq_zero_iff, CayleyGroup.ext_iff, CayleyGroup.one_val]

@[simp, grind =]
theorem wordLen_gen {k : ℕ} (i : Fin (k + 1)) : wordLen (gen i) = 1 :=
  rfl

@[simp, grind =]
theorem wordLen_inv {k : ℕ} (x : CayleyGroup k) : wordLen x⁻¹ = wordLen x := by
  simp [wordLen_def]

private lemma mul_gen_val {k : ℕ} (x : CayleyGroup k) (i : Fin (k + 1)) :
    (x * gen i).1 = (actGenList i x.1.reverse).reverse := by
  have h : (x * gen i)⁻¹ = gen i * x⁻¹ := by
    rw [mul_inv_rev, gen_inv]
  have h1 : (x * gen i).1 = ((x * gen i)⁻¹.1).reverse := by
    rw [CayleyGroup.inv_val, List.reverse_reverse]
  rw [h1, h]
  rfl

private lemma mul_gen_val_of_last_ne {k : ℕ} {x : CayleyGroup k} {i : Fin (k + 1)}
    (h : x.1.getLast? ≠ some i) : (x * gen i).1 = x.1 ++ [i] := by
  rw [mul_gen_val]
  cases hr : x.1.reverse with
  | nil =>
    have hx : x.1 = [] := List.reverse_eq_nil_iff.1 hr
    simp [hx, actGenList]
  | cons j l =>
    have hlast : x.1.getLast? = some j := by
      rw [← List.head?_reverse, hr]
      rfl
    have hij : i ≠ j := fun heq ↦ h (by simp [hlast, heq])
    have hx : x.1 = l.reverse ++ [j] := by
      have := congrArg List.reverse hr
      simpa using this
    simp [actGenList, hij, hx]

private lemma mul_gen_val_of_last_eq {k : ℕ} {x : CayleyGroup k} {i : Fin (k + 1)}
    (h : x.1.getLast? = some i) : (x * gen i).1 = x.1.dropLast := by
  rw [mul_gen_val]
  cases hr : x.1.reverse with
  | nil =>
    have hx : x.1 = [] := List.reverse_eq_nil_iff.1 hr
    simp [hx] at h
  | cons j l =>
    have hlast : x.1.getLast? = some j := by
      rw [← List.head?_reverse, hr]
      rfl
    have hij : i = j := Option.some.inj (h.symm.trans hlast)
    have hx : x.1 = l.reverse ++ [j] := by
      have := congrArg List.reverse hr
      simpa using this
    simp [actGenList, hij, hx]

private lemma wordLen_mul_gen_eq {k : ℕ} (x : CayleyGroup k) (i : Fin (k + 1)) :
    (x.1.getLast? = some i ∧ wordLen (x * gen i) + 1 = wordLen x) ∨
      (x.1.getLast? ≠ some i ∧ wordLen (x * gen i) = wordLen x + 1) := by
  by_cases h : x.1.getLast? = some i
  · left
    refine ⟨h, ?_⟩
    have hne : x.1 ≠ [] := fun hx ↦ by simp [hx] at h
    rw [wordLen_def, mul_gen_val_of_last_eq h, List.length_dropLast, wordLen_def]
    have hpos : 0 < x.1.length := List.length_pos_iff.2 hne
    omega
  · right
    refine ⟨h, ?_⟩
    rw [wordLen_def, mul_gen_val_of_last_ne h, List.length_append, List.length_singleton,
      wordLen_def]

/-- The Cayley graph of `CayleyGroup k` with respect to the canonical generating set
`{gen i | i : Fin (k + 1)}`, representing the Cayley tree of order `k`. -/
def cayleyTreeGraph (k : ℕ) : SimpleGraph (CayleyGroup k) where
  Adj x y := ∃ i : Fin (k + 1), y = x * gen i
  symm := ⟨by
    rintro x y ⟨i, rfl⟩
    exact ⟨i, by simp [mul_assoc]⟩⟩
  loopless := ⟨by
    rintro x ⟨i, hi⟩
    have : gen i = 1 := mul_left_cancel (a := x) (by simpa using hi.symm)
    exact gen_ne_one i this⟩

@[simp, grind =]
theorem cayleyTreeGraph_adj {k : ℕ} {x y : CayleyGroup k} :
    (cayleyTreeGraph k).Adj x y ↔ ∃ i : Fin (k + 1), y = x * gen i :=
  Iff.rfl

/-- The parent $x_{\downarrow}$ of a vertex $x \in G_k$ towards the root $1$ (dropping the last
letter of its reduced word, with `parent 1 = 1`). -/
def parent {k : ℕ} (x : CayleyGroup k) : CayleyGroup k :=
  ⟨x.1.dropLast, x.2.prefix (List.dropLast_prefix x.1)⟩

theorem parent_def {k : ℕ} (x : CayleyGroup k) :
    parent x = ⟨x.1.dropLast, x.2.prefix (List.dropLast_prefix x.1)⟩ :=
  rfl

@[simp, grind =]
theorem parent_one (k : ℕ) : parent (1 : CayleyGroup k) = 1 :=
  rfl

/-- Removing the last letter of a non-identity element reduces word length by $1$. -/
theorem wordLen_parent_add_one {k : ℕ} {x : CayleyGroup k} (hx : x ≠ 1) :
    wordLen (parent x) + 1 = wordLen x := by
  have hne : x.1 ≠ [] := fun h ↦ hx (CayleyGroup.ext h)
  have hpos : 0 < x.1.length := List.length_pos_iff.2 hne
  dsimp only [wordLen, parent]
  rw [List.length_dropLast]
  omega

/-- Every non-identity vertex $x \in G_k$ is adjacent to its parent $x_{\downarrow}$. -/
theorem adj_parent_of_ne_one {k : ℕ} {x : CayleyGroup k} (hx : x ≠ 1) :
    (cayleyTreeGraph k).Adj x (parent x) := by
  have hne : x.1 ≠ [] := fun h ↦ hx (CayleyGroup.ext h)
  refine ⟨x.1.getLast hne, ?_⟩
  apply CayleyGroup.ext
  have hlast : x.1.getLast? = some (x.1.getLast hne) := List.getLast?_eq_some_getLast hne
  rw [mul_gen_val_of_last_eq hlast]
  rfl

/-- The set $S(x)$ of direct successors of $x \in G_k$: neighbors whose word length is
`wordLen x + 1`. -/
def directSucc {k : ℕ} (x : CayleyGroup k) : Finset (CayleyGroup k) :=
  (Finset.univ.image fun i : Fin (k + 1) ↦ x * gen i).filter fun y ↦
    wordLen y = wordLen x + 1

theorem directSucc_def {k : ℕ} (x : CayleyGroup k) :
    directSucc x = (Finset.univ.image fun i : Fin (k + 1) ↦ x * gen i).filter fun y ↦
      wordLen y = wordLen x + 1 :=
  rfl

@[simp, grind =]
theorem mem_directSucc {k : ℕ} {x y : CayleyGroup k} :
    y ∈ directSucc x ↔ (cayleyTreeGraph k).Adj x y ∧ wordLen y = wordLen x + 1 := by
  simp only [directSucc_def, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
    cayleyTreeGraph_adj, eq_comm]

/-- The parent of a non-identity vertex is not among its direct successors. -/
theorem parent_notMem_directSucc {k : ℕ} {x : CayleyGroup k} (hx : x ≠ 1) :
    parent x ∉ directSucc x := by
  rw [mem_directSucc]
  rintro ⟨_, hlen⟩
  have := wordLen_parent_add_one hx
  omega

/-- For any vertex $x \in G_k$, any neighbor of $x$ not in `directSucc x` equals `parent x`. -/
theorem parent_unique {k : ℕ} {x y : CayleyGroup k}
    (hadj : (cayleyTreeGraph k).Adj x y) (hnot : y ∉ directSucc x) :
    y = parent x := by
  rcases hadj with ⟨i, rfl⟩
  rcases wordLen_mul_gen_eq x i with ⟨hlast, _⟩ | ⟨_, hlen⟩
  · exact CayleyGroup.ext (mul_gen_val_of_last_eq hlast)
  · exfalso
    exact hnot (mem_directSucc.2 ⟨⟨i, rfl⟩, hlen⟩)

/-- The root $1 \in G_k$ has $k + 1$ direct successors. -/
theorem card_directSucc_one (k : ℕ) : (directSucc (1 : CayleyGroup k)).card = k + 1 := by
  have hfilt : directSucc (1 : CayleyGroup k) = Finset.univ.image (gen (k := k)) := by
    ext y
    simp only [directSucc_def, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      one_mul]
    constructor
    · exact And.left
    · rintro ⟨i, rfl⟩
      exact ⟨⟨i, rfl⟩, by simp⟩
  rw [hfilt, Finset.card_image_of_injective _ (gen_injective k), Finset.card_fin]

/-- Every non-identity vertex $x \in G_k$ has exactly $k$ direct successors. -/
theorem card_directSucc_of_ne_one {k : ℕ} {x : CayleyGroup k} (hx : x ≠ 1) :
    (directSucc x).card = k := by
  have hne : x.1 ≠ [] := fun h ↦ hx (CayleyGroup.ext h)
  let j : Fin (k + 1) := x.1.getLast hne
  have hlast : x.1.getLast? = some j := List.getLast?_eq_some_getLast hne
  have hinj : Function.Injective (fun i : Fin (k + 1) ↦ x * gen i) :=
    fun a b hab ↦ gen_injective k (mul_left_cancel hab)
  have hfilt : directSucc x =
      (Finset.univ.erase j).image (fun i : Fin (k + 1) ↦ x * gen i) := by
    ext y
    simp only [mem_directSucc, cayleyTreeGraph_adj, Finset.mem_image, Finset.mem_erase,
      Finset.mem_univ, and_true]
    constructor
    · rintro ⟨⟨i, rfl⟩, hlen⟩
      refine ⟨i, ?_, rfl⟩
      intro hij
      subst hij
      rcases wordLen_mul_gen_eq x j with ⟨_, hdec⟩ | ⟨hneq, _⟩
      · omega
      · exact hneq hlast
    · rintro ⟨i, hij, rfl⟩
      refine ⟨⟨i, rfl⟩, ?_⟩
      have hneq : x.1.getLast? ≠ some i := by
        rw [hlast]
        exact fun h ↦ hij (Option.some.inj h).symm
      rcases wordLen_mul_gen_eq x i with ⟨heq, _⟩ | ⟨_, hlen⟩
      · exact (hneq heq).elim
      · exact hlen
  rw [hfilt, Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem (Finset.mem_univ j),
    Finset.card_fin, Nat.add_sub_cancel]

/-- The Cayley graph `cayleyTreeGraph k` is a tree (connected and acyclic). -/
theorem cayleyTreeGraph_isTree (k : ℕ) : (cayleyTreeGraph k).IsTree := by
  refine ⟨⟨fun x y ↦ ?_⟩, ?_⟩
  · have hreach : ∀ (n : ℕ) (z : CayleyGroup k), wordLen z = n →
        (cayleyTreeGraph k).Reachable 1 z := by
      intro n
      induction n with
      | zero =>
        intro z hz
        rw [wordLen_eq_zero_iff.1 hz]
      | succ n ih =>
        intro z hz
        have hzne : z ≠ 1 := fun h ↦ by simp [h] at hz
        have hplen : wordLen (parent z) = n := by
          have := wordLen_parent_add_one hzne
          omega
        exact (ih (parent z) hplen).trans (adj_parent_of_ne_one hzne).symm.reachable
    exact (hreach (wordLen x) x rfl).symm.trans (hreach (wordLen y) y rfl)
  · refine isAcyclic_of_unique_parent wordLen ?_ ?_
    · rintro u v ⟨i, rfl⟩
      rcases wordLen_mul_gen_eq u i with ⟨_, hdec⟩ | ⟨_, hinc⟩
      · exact Or.inr hdec.symm
      · exact Or.inl hinc
    · intro u v w huv huw hdv hdw
      have hv : v ∉ directSucc u := fun h ↦ by
        have := (mem_directSucc.1 h).2
        omega
      have hw : w ∉ directSucc u := fun h ↦ by
        have := (mem_directSucc.1 h).2
        omega
      exact (parent_unique huv hv).trans (parent_unique huw hw).symm

/-- Number of occurrences $w_x(a_i)$ of generator `i` in the reduced word of `x : CayleyGroup k`. -/
def genCount {k : ℕ} (i : Fin (k + 1)) (x : CayleyGroup k) : ℕ :=
  x.1.count i

theorem genCount_def {k : ℕ} (i : Fin (k + 1)) (x : CayleyGroup k) :
    genCount i x = x.1.count i :=
  rfl

@[simp, grind =]
theorem genCount_one {k : ℕ} (i : Fin (k + 1)) : genCount i (1 : CayleyGroup k) = 0 :=
  rfl

/-- Right multiplication by `gen j` flips the parity of `genCount j` and preserves the parity of
`genCount i` for `i ≠ j`. -/
theorem genCount_mul_gen_mod_two {k : ℕ} (i j : Fin (k + 1)) (x : CayleyGroup k) :
    genCount i (x * gen j) % 2 =
      if i = j then (genCount i x + 1) % 2 else genCount i x % 2 := by
  by_cases hlast : x.1.getLast? = some j
  · have hne : x.1 ≠ [] := fun hx ↦ by simp [hx] at hlast
    have hx : x.1 = x.1.dropLast ++ [j] := by
      have hget : x.1.getLast hne = j :=
        Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hlast)
      rw [← hget]
      exact (List.dropLast_append_getLast hne).symm
    have hmul : (x * gen j).1 = x.1.dropLast := mul_gen_val_of_last_eq hlast
    rw [genCount_def, hmul, genCount_def]
    conv_rhs => rw [hx]
    rw [List.count_append, List.count_singleton]
    by_cases hij : i = j
    · simp [hij]
      omega
    · simp [hij, Ne.symm hij]
  · rw [genCount_def, mul_gen_val_of_last_ne hlast, List.count_append, List.count_singleton,
      genCount_def]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij]

/-! ### Section 2: Half Cayley Tree `HalfTree k` -/

/-- The rooted $k$-ary half Cayley tree, whose vertices are lists over `Fin k` (root `[]`,
direct successors `i :: x` for `i : Fin k`, and depth `x.length`). -/
abbrev HalfTree (k : ℕ) : Type :=
  List (Fin k)

/-- The undirected graph structure on `HalfTree k`, joining each vertex `x` to its children
`i :: x`. -/
def halfTreeGraph (k : ℕ) : SimpleGraph (HalfTree k) where
  Adj u v := (∃ i : Fin k, v = i :: u) ∨ (∃ i : Fin k, u = i :: v)
  symm := ⟨by
    rintro u v (h | h)
    · exact Or.inr h
    · exact Or.inl h⟩
  loopless := ⟨by
    rintro u (⟨i, hi⟩ | ⟨i, hi⟩) <;>
    · have := congrArg List.length hi
      simp at this⟩

@[simp, grind =]
theorem halfTreeGraph_adj {k : ℕ} {u v : HalfTree k} :
    (halfTreeGraph k).Adj u v ↔ (∃ i : Fin k, v = i :: u) ∨ (∃ i : Fin k, u = i :: v) :=
  Iff.rfl

/-- Decidable adjacency relation on `halfTreeGraph k`. -/
instance instDecidableRelHalfTreeGraphAdj (k : ℕ) : DecidableRel (halfTreeGraph k).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable ((∃ i : Fin k, _ = i :: _) ∨ (∃ i : Fin k, _ = i :: _)))

/-- The half Cayley tree graph `halfTreeGraph k` is a tree. -/
theorem halfTreeGraph_isTree (k : ℕ) : (halfTreeGraph k).IsTree := by
  refine ⟨⟨fun u v ↦ ?_⟩, ?_⟩
  · have hreach : ∀ x : HalfTree k, (halfTreeGraph k).Reachable [] x := by
      intro x
      induction x with
      | nil => exact SimpleGraph.Reachable.rfl
      | cons i t ih =>
        exact ih.trans (SimpleGraph.Adj.reachable (Or.inl ⟨i, rfl⟩))
    exact (hreach u).symm.trans (hreach v)
  · refine isAcyclic_of_unique_parent List.length ?_ ?_
    · rintro u v (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro u v w (⟨i, rfl⟩ | ⟨i, rfl⟩) (⟨j, rfl⟩ | ⟨j, hju⟩) hdv hdw
      · simp only [List.length_cons] at hdv; omega
      · simp only [List.length_cons] at hdv; omega
      · simp only [List.length_cons] at hdw; omega
      · exact congrArg List.tail hju

/-- The finite set $S(x) = \{i :: x \mid i \in \mathrm{Fin}\,k\}$ of direct successors of
`x : HalfTree k`. -/
def halfSucc {k : ℕ} (x : HalfTree k) : Finset (HalfTree k) :=
  Finset.univ.image fun i : Fin k ↦ i :: x

theorem halfSucc_def {k : ℕ} (x : HalfTree k) :
    halfSucc x = Finset.univ.image fun i : Fin k ↦ i :: x :=
  rfl

@[simp, grind =]
theorem mem_halfSucc {k : ℕ} {x y : HalfTree k} :
    y ∈ halfSucc x ↔ ∃ i : Fin k, y = i :: x := by
  simp [halfSucc_def, eq_comm]

@[simp, grind =]
theorem card_halfSucc {k : ℕ} (x : HalfTree k) : (halfSucc x).card = k := by
  rw [halfSucc_def, Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).1),
    Finset.card_fin]

/-- Distinct vertices of `HalfTree k` have disjoint sets of direct successors. -/
theorem disjoint_halfSucc {k : ℕ} {x y : HalfTree k} (hxy : x ≠ y) :
    Disjoint (halfSucc x) (halfSucc y) := by
  rw [Finset.disjoint_left]
  intro z hzx hzy
  rcases mem_halfSucc.1 hzx with ⟨i, rfl⟩
  rcases mem_halfSucc.1 hzy with ⟨j, h⟩
  exact hxy (List.cons.inj h).2

/-- The $n$-th sphere $W_n$ of `HalfTree k`, consisting of all vertices of depth `n`. -/
def halfSphere (k : ℕ) : ℕ → Finset (HalfTree k)
  | 0 => {[]}
  | n + 1 => (halfSphere k n).biUnion halfSucc

@[simp, grind =]
theorem halfSphere_zero (k : ℕ) : halfSphere k 0 = {[]} :=
  rfl

theorem halfSphere_succ (k n : ℕ) :
    halfSphere k (n + 1) = (halfSphere k n).biUnion halfSucc :=
  rfl

@[simp, grind =]
theorem mem_halfSphere (k n : ℕ) (x : HalfTree k) :
    x ∈ halfSphere k n ↔ x.length = n := by
  induction n generalizing x with
  | zero => simp [halfSphere_zero]
  | succ n ih =>
    rw [halfSphere_succ, Finset.mem_biUnion]
    constructor
    · rintro ⟨y, hy, hxy⟩
      rcases mem_halfSucc.1 hxy with ⟨i, rfl⟩
      simp [(ih y).1 hy]
    · intro hx
      cases x with
      | nil => simp at hx
      | cons i t =>
        exact ⟨t, (ih t).2 (by simpa using hx), mem_halfSucc.2 ⟨i, rfl⟩⟩

@[simp, grind =]
theorem card_halfSphere (k n : ℕ) : (halfSphere k n).card = k ^ n := by
  induction n with
  | zero => simp [halfSphere_zero]
  | succ n ih =>
    rw [halfSphere_succ, Finset.card_biUnion (fun x _ y _ hxy ↦ disjoint_halfSucc hxy)]
    simp [ih, pow_succ]

/-- The ball $V_n = \bigcup_{m=0}^n W_m$ of radius `n` in `HalfTree k`. -/
def halfBall (k : ℕ) : ℕ → Finset (HalfTree k)
  | 0 => {[]}
  | n + 1 => halfBall k n ∪ halfSphere k (n + 1)

@[simp, grind =]
theorem halfBall_zero (k : ℕ) : halfBall k 0 = {[]} :=
  rfl

theorem halfBall_succ (k n : ℕ) :
    halfBall k (n + 1) = halfBall k n ∪ halfSphere k (n + 1) :=
  rfl

@[simp, grind =]
theorem mem_halfBall (k n : ℕ) (x : HalfTree k) :
    x ∈ halfBall k n ↔ x.length ≤ n := by
  induction n with
  | zero => simp [halfBall_zero]
  | succ n ih =>
    rw [halfBall_succ, Finset.mem_union, ih, mem_halfSphere]
    omega

/-- The ball $V_n$ and the next sphere $W_{n+1}$ are disjoint. -/
theorem disjoint_halfBall_halfSphere (k n : ℕ) :
    Disjoint (halfBall k n) (halfSphere k (n + 1)) := by
  rw [Finset.disjoint_left]
  intro x h1 h2
  rw [mem_halfBall] at h1
  rw [mem_halfSphere] at h2
  omega

/-- The sphere $W_n$ is contained in the ball $V_n$. -/
theorem halfSphere_subset_halfBall (k n : ℕ) : halfSphere k n ⊆ halfBall k n := by
  intro x hx
  rw [mem_halfBall]
  exact le_of_eq ((mem_halfSphere k n x).1 hx)

/-- The ball $V_n$ is contained in $V_{n+1}$. -/
theorem halfBall_subset_succ (k n : ℕ) : halfBall k n ⊆ halfBall k (n + 1) := by
  rw [halfBall_succ]
  exact Finset.subset_union_left

@[simp, grind =]
theorem card_halfBall_succ (k n : ℕ) :
    (halfBall k (n + 1)).card = (halfBall k n).card + k ^ (n + 1) := by
  rw [halfBall_succ, Finset.card_union_of_disjoint (disjoint_halfBall_halfSphere k n),
    card_halfSphere]

/-- Geometric-series identity $(k - 1) |V_n| = k^{n+1} - 1$ for $1 \le k$. -/
theorem mul_card_halfBall {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (k - 1) * (halfBall k n).card = k ^ (n + 1) - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [card_halfBall_succ, mul_add, ih]
    have hpow : 1 ≤ k ^ (n + 1) := Nat.one_le_pow _ _ hk
    zify [hk, hpow, Nat.one_le_pow (n + 2) k hk]
    ring

@[simp, grind =]
theorem halfBall_sdiff_halfSphere (k n : ℕ) :
    halfBall k (n + 1) \ halfSphere k (n + 1) = halfBall k n := by
  rw [halfBall_succ]
  exact Finset.union_sdiff_cancel_right (disjoint_halfBall_halfSphere k n)

/-- Underlying map of the canonical embedding `HalfTree k → CayleyGroup k`. -/
def halfTreeToCayleyFun (k : ℕ) : HalfTree k → CayleyGroup k
  | [] => 1
  | i :: x =>
    let y := halfTreeToCayleyFun k x
    let last : Fin (k + 1) := y.1.getLast?.getD 0
    y * gen (last.succAbove i)

private lemma halfTreeToCayleyFun_cons_val (k : ℕ) (i : Fin k) (x : HalfTree k) :
    (halfTreeToCayleyFun k (i :: x)).1 =
      (halfTreeToCayleyFun k x).1 ++
        [((halfTreeToCayleyFun k x).1.getLast?.getD 0).succAbove i] := by
  dsimp [halfTreeToCayleyFun]
  apply mul_gen_val_of_last_ne
  cases h : (halfTreeToCayleyFun k x).1.getLast? with
  | none => simp
  | some j =>
    simp only [Option.getD_some, ne_eq, Option.some.injEq]
    exact (Fin.succAbove_ne j i).symm

private lemma wordLen_halfTreeToCayleyFun (k : ℕ) (x : HalfTree k) :
    wordLen (halfTreeToCayleyFun k x) = x.length := by
  induction x with
  | nil => rfl
  | cons i t ih =>
    rw [wordLen_def, halfTreeToCayleyFun_cons_val, List.length_append, List.length_singleton,
      ← wordLen_def, ih, List.length_cons]

lemma halfTreeToCayleyFun_injective (k : ℕ) :
    Function.Injective (halfTreeToCayleyFun k) := by
  intro x y hxy
  induction x generalizing y with
  | nil =>
    have hlen := congrArg wordLen hxy
    simp [wordLen_halfTreeToCayleyFun] at hlen
    exact (List.length_eq_zero_iff.1 hlen.symm).symm
  | cons i t ih =>
    cases y with
    | nil =>
      have hlen := congrArg wordLen hxy
      simp [wordLen_halfTreeToCayleyFun] at hlen
    | cons j s =>
      have hval := congrArg Subtype.val hxy
      rw [halfTreeToCayleyFun_cons_val, halfTreeToCayleyFun_cons_val] at hval
      have hpref := List.append_inj_left' hval (by simp)
      have hlast := List.append_inj_right' hval (by simp)
      have hts : t = s := ih (CayleyGroup.ext hpref)
      subst hts
      have hij : i = j :=
        Fin.succAbove_right_injective (List.singleton_injective hlast)
      subst hij
      rfl

/-- Canonical embedding of the rooted $k$-ary half-tree `HalfTree k` into the Cayley tree
group `CayleyGroup k`, sending the root `[]` to `1` and branching via `Fin.succAbove`. -/
def halfTreeToCayley (k : ℕ) : HalfTree k ↪ CayleyGroup k :=
  ⟨halfTreeToCayleyFun k, halfTreeToCayleyFun_injective k⟩

@[simp, grind =]
theorem halfTreeToCayley_nil (k : ℕ) : halfTreeToCayley k [] = 1 :=
  rfl

/-- The embedding `halfTreeToCayley` preserves depth (distance to the root). -/
@[simp, grind =]
theorem wordLen_halfTreeToCayley (k : ℕ) (x : HalfTree k) :
    wordLen (halfTreeToCayley k x) = x.length :=
  wordLen_halfTreeToCayleyFun k x

/-- The embedding `halfTreeToCayley` is an induced graph embedding from `halfTreeGraph k`
into `cayleyTreeGraph k`. -/
theorem halfTreeToCayley_adj_iff (k : ℕ) (u v : HalfTree k) :
    (cayleyTreeGraph k).Adj (halfTreeToCayley k u) (halfTreeToCayley k v) ↔
      (halfTreeGraph k).Adj u v := by
  constructor
  · intro hadj
    have hstep : wordLen (halfTreeToCayley k v) = wordLen (halfTreeToCayley k u) + 1 ∨
        wordLen (halfTreeToCayley k u) = wordLen (halfTreeToCayley k v) + 1 := by
      rcases hadj with ⟨a, ha⟩
      rcases wordLen_mul_gen_eq (halfTreeToCayley k u) a with ⟨_, hdec⟩ | ⟨_, hinc⟩
      · exact Or.inr (by rw [ha]; exact hdec.symm)
      · exact Or.inl (by rw [ha]; exact hinc)
    have hparent_step : ∀ {a b : HalfTree k},
        (cayleyTreeGraph k).Adj (halfTreeToCayley k a) (halfTreeToCayley k b) →
        b.length = a.length + 1 → ∃ i : Fin k, b = i :: a := by
      intro a b hab hlen
      cases b with
      | nil => simp at hlen
      | cons i b' =>
        have hnot : halfTreeToCayley k a ∉ directSucc (halfTreeToCayley k (i :: b')) := by
          rw [mem_directSucc]
          rintro ⟨_, h⟩
          rw [wordLen_halfTreeToCayley, wordLen_halfTreeToCayley] at h
          simp only [List.length_cons] at h hlen
          omega
        have hpa : halfTreeToCayley k a = parent (halfTreeToCayley k (i :: b')) :=
          parent_unique hab.symm hnot
        have hpb : parent (halfTreeToCayley k (i :: b')) = halfTreeToCayley k b' := by
          apply CayleyGroup.ext
          change (halfTreeToCayleyFun k (i :: b')).1.dropLast = (halfTreeToCayleyFun k b').1
          rw [halfTreeToCayleyFun_cons_val, List.dropLast_concat]
        have hab' : a = b' := (halfTreeToCayley k).injective (hpa.trans hpb)
        exact ⟨i, by subst hab'; rfl⟩
    simp only [wordLen_halfTreeToCayley] at hstep
    rcases hstep with h | h
    · exact Or.inl (hparent_step hadj h)
    · exact Or.inr (hparent_step hadj.symm h)
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨_, rfl⟩
    · exact (SimpleGraph.Adj.symm ⟨_, rfl⟩)

/-- For every non-root vertex `x ≠ []`, `halfTreeToCayley k` maps `halfSucc x` bijectively onto
`directSucc (halfTreeToCayley k x)`. -/
theorem image_halfSucc_halfTreeToCayley (k : ℕ) {x : HalfTree k} (hx : x ≠ []) :
    (halfSucc x).image (halfTreeToCayley k) = directSucc (halfTreeToCayley k x) := by
  have hne : (halfTreeToCayleyFun k x).1 ≠ [] := by
    intro h
    have hlen : wordLen (halfTreeToCayleyFun k x) = 0 := by simp [wordLen_def, h]
    rw [wordLen_halfTreeToCayleyFun, List.length_eq_zero_iff] at hlen
    exact hx hlen
  let j : Fin (k + 1) := (halfTreeToCayleyFun k x).1.getLast hne
  have hlast : (halfTreeToCayleyFun k x).1.getLast? = some j :=
    List.getLast?_eq_some_getLast hne
  ext z
  simp only [Finset.mem_image, mem_halfSucc, mem_directSucc, cayleyTreeGraph_adj]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    refine ⟨⟨j.succAbove i, ?_⟩, ?_⟩
    · change halfTreeToCayleyFun k (i :: x) = halfTreeToCayleyFun k x * gen (j.succAbove i)
      simp [halfTreeToCayleyFun, hlast]
    · simp
  · rintro ⟨⟨a, rfl⟩, hlen⟩
    have haj : a ≠ j := by
      intro heq
      subst heq
      rcases wordLen_mul_gen_eq (halfTreeToCayley k x) j with ⟨_, hdec⟩ | ⟨hneq, _⟩
      · omega
      · exact hneq hlast
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq haj
    refine ⟨i :: x, ⟨i, rfl⟩, ?_⟩
    change halfTreeToCayleyFun k (i :: x) = halfTreeToCayleyFun k x * gen a
    simp [halfTreeToCayleyFun, hlast, hi]

end Papers.arxiv_2306_03429
