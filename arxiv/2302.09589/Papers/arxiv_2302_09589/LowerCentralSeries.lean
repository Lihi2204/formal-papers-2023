module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raimundo Bastos, Csaba Schneider, Danilo
   Silveira, "Generalized torsion elements in groups", arXiv:2302.09589 (v1),
   https://arxiv.org/abs/2302.09589v1, DOI: https://doi.org/10.1007/s00013-023-01931-5. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Commutator.HallPetrescu
public import Papers.arxiv_2302_09589.Defs

import Mathlib.Tactic.Group

/-!
# Generalized Torsion Elements and the Lower Central Series

This module develops right-handed commutator calculus, formal commutator-tree collection
identities, and the lower central series theorem for generalized torsion elements in
Raimundo Bastos, Csaba Schneider, and Danilo Silveira, *"Generalized torsion elements in groups"*
(`arXiv:2302.09589v1`), under standard Lean axioms.

Using right-handed conjugation $x^y = y^{-1} x y$ and right-handed commutators
$[x, y] = x^{-1} y^{-1} x y$, we prove that if $o_{\bullet}(x) = k$, then $x^{k^m} \in \gamma_m(G)$
for all $m \ge 1$; consequently, $\mathrm{T}_{\bullet}(G) = \mathrm{T}(G)$ in every nilpotent group.

## Main declarations

* `rightComm_eq_commutatorElement_inv`, `rightComm_mem_commutator`, `mul_eq_mul_rightComm`,
  `rightConj_eq_mul_rightComm`, `rightComm_mul_left`, `rightComm_pow_left`,
  `exists_hallPetrescu_pow`: right-handed commutator calculus and Hall–Petrescu formula.
* `CommutatorTree.eval_mem_lowerCentralSeries`, `lowerCentralSeries_eq_closure_commutatorTree`:
  lower central series membership and generation by formal commutator trees.
* `exists_commutatorTree_prod_rightConj`,
  `exists_commutatorTree_prod_pow_of_generalizedOrder_eq`,
  `exists_commutatorTree_prod_tree_pow_of_generalizedOrder_eq`,
  `exists_commutatorTree_prod_list_pow_of_generalizedOrder_eq`,
  `exists_commutatorTree_prod_rightConj_pow_pow_of_generalizedOrder_eq`: commutator-collection
  identities.
* `pow_generalizedOrder_pow_mem_lowerCentralSeries`,
  `isOfFinOrder_of_isNilpotent_of_isGeneralizedTorsion`,
  `isGeneralizedTorsion_iff_isOfFinOrder_of_isNilpotent`,
  `generalizedTorsion_eq_torsionSet_of_isNilpotent`: lower central series containment
  $x^{k^m} \in \gamma_m(G)$ and coincidence $\mathrm{T}_{\bullet}(G) = \mathrm{T}(G)$.

## Source correspondence

Citing `main.tex` (`arXiv:2302.09589v1`), Section 1 and Section 4: ,
, and .
-/

public section

namespace Papers.arxiv_2302_09589

open PaperLib

open scoped commutatorElement

private lemma evalConjWord_eq_prod_rightConj {G : Type*} [Group G] {k : ℕ} (g : Fin k → G)
    (x : G) : Group.evalConjWord g x = (List.ofFn fun i ↦ rightConj x (g i)).prod := by
  rw [Group.evalConjWord_def]
  simp only [rightConj_def]

section RightCommutatorCalculus

variable {G : Type*} [Group G]

/-- `rightComm x y` coincides with the standard commutator `⁅x⁻¹, y⁻¹⁆` of inverses. -/
theorem rightComm_eq_commutatorElement_inv (x y : G) : rightComm x y = ⁅x⁻¹, y⁻¹⁆ := by
  simp [rightComm_def, commutatorElement_def, mul_assoc]

/-- If $x \in H$ and $y \in K$, then `rightComm x y` belongs to `⁅H, K⁆`. -/
theorem rightComm_mem_commutator {H K : Subgroup G} {x y : G} (hx : x ∈ H) (hy : y ∈ K) :
    rightComm x y ∈ ⁅H, K⁆ := by
  rw [rightComm_eq_commutatorElement_inv]
  exact Subgroup.commutator_mem_commutator (inv_mem hx) (inv_mem hy)

/-- Swapping two group elements multiplies on the right by their commutator:
$x y = y x [x, y]$. -/
theorem mul_eq_mul_rightComm (x y : G) : x * y = y * x * rightComm x y := by
  rw [rightComm_def]; group

/-- Right-handed conjugation decomposes as $x^y = x [x, y]$. -/
theorem rightConj_eq_mul_rightComm (x y : G) : rightConj x y = x * rightComm x y := by
  rw [rightConj_def, rightComm_def]; group

/-- Left-product expansion for right-handed commutators:
$[x y, z] = [x, z] [[x, z], y] [y, z]$. -/
theorem rightComm_mul_left (x y z : G) :
    rightComm (x * y) z = rightComm x z * rightComm (rightComm x z) y * rightComm y z := by
  simp only [rightComm_def]; group

private lemma rightComm_mul_right (x y z : G) :
    rightComm x (y * z) = rightComm x z * rightComm x y * rightComm (rightComm x y) z := by
  simp only [rightComm_def]; group

/-- Power-left expansion for right-handed commutators: for $k \ge 1$,
$[x^k, y] = [x, y]^{x^{k-1}} [x, y]^{x^{k-2}} \cdots [x, y]^x [x, y]$. -/
theorem rightComm_pow_left (x y : G) {k : ℕ} (hk : 1 ≤ k) :
    rightComm (x ^ k) y =
      ((List.range k).reverse.map fun j ↦ rightConj (rightComm x y) (x ^ j)).prod := by
  refine Nat.le_induction (by simp [rightConj_def, rightComm_def]) (fun n _ ih ↦ ?_) k hk
  rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.map_cons, List.prod_cons, ← ih]
  simp only [pow_succ', rightConj_def, rightComm_def]; group

/-- **Hall–Petrescu formula**: for $x, y \in G$ and $k \in \mathbb{N}$, there exists
$c : \mathbb{N} \to G$ with $c_i \in \gamma_i(\langle x, y \rangle)$ (`lowerCentralSeries (i - 1)`)
for every $i \in \mathbb{N}$ such that $x^k y^k = (x y)^k \prod_{i = 2}^k c_i^{\binom{k}{i}}$. -/
theorem exists_hallPetrescu_pow (x y : G) (k : ℕ) :
    ∃ c : ℕ → G,
      (∀ i : ℕ, c i ∈ (Subgroup.closure ({x, y} : Set G)).lowerCentralSeries (i - 1)) ∧
      x ^ k * y ^ k =
        (x * y) ^ k * ((List.range' 2 (k - 1)).map fun i ↦ c i ^ k.choose i).prod := by
  obtain ⟨c₀, hc₀, hprod⟩ := Group.exists_hallPetrescu x y k
  refine ⟨fun i ↦ if 2 ≤ i ∧ i ≤ k then c₀ i else 1, fun i ↦ ?_, ?_⟩
  · dsimp only; split_ifs with hi
    · exact hc₀ i hi.1 hi.2
    · exact one_mem _
  · rw [hprod]; congr 2
    refine List.map_congr_left fun i hi ↦ ?_
    rw [List.mem_range'] at hi
    have hik : 2 ≤ i ∧ i ≤ k := ⟨by omega, by omega⟩
    simp [hik]

end RightCommutatorCalculus

section CommutatorTrees

namespace CommutatorTree

section LowerCentral

variable {G : Type*} [Group G]

/-- Every formal commutator tree $c$ evaluates into `(⊤ : Subgroup G).lowerCentralSeries (w - 1)`,
where $w = c.\mathrm{weight}$. -/
theorem eval_mem_lowerCentralSeries (c : CommutatorTree G) :
    c.eval ∈ (⊤ : Subgroup G).lowerCentralSeries (c.weight - 1) := by
  induction c with
  | leaf g =>
    rw [weight_leaf, eval_leaf, Nat.sub_self, Subgroup.lowerCentralSeries_zero]
    exact Subgroup.mem_top g
  | comm c₁ c₂ ih₁ ih₂ =>
    have h₁ := one_le_weight c₁; have h₂ := one_le_weight c₂
    have hidx : (c₁.weight - 1) + (c₂.weight - 1) + 1 = (comm c₁ c₂).weight - 1 := by
      rw [weight_comm]; omega
    rw [eval_comm, ← hidx]
    exact Subgroup.commutator_top_lowerCentralSeries_le G (c₁.weight - 1) (c₂.weight - 1)
      (rightComm_mem_commutator ih₁ ih₂)

private def invTree : CommutatorTree G → CommutatorTree G
  | leaf g => leaf g⁻¹
  | comm c₁ c₂ => comm c₂ c₁

private lemma eval_invTree : ∀ c : CommutatorTree G, (invTree c).eval = c.eval⁻¹
  | leaf _ => rfl
  | comm c₁ c₂ => (inv_rightComm c₁.eval c₂.eval).symm

private lemma weight_invTree : ∀ c : CommutatorTree G, (invTree c).weight = c.weight
  | leaf _ => rfl
  | comm c₁ c₂ => Nat.add_comm c₂.weight c₁.weight

private lemma mem_entries_invTree_of_two_le {c : CommutatorTree G} (hc : 2 ≤ c.weight) (x : G) :
    x ∈ (invTree c).entries ↔ x ∈ c.entries := by
  cases c with
  | leaf _ => simp at hc
  | comm _ _ => simp [invTree, or_comm]

private lemma prod_map_eval_reverse_invTree :
    ∀ L : List (CommutatorTree G), ((L.reverse.map invTree).map eval).prod = (L.map eval).prod⁻¹
  | [] => by simp
  | c :: cs => by
    rw [List.reverse_cons, List.map_append, List.map_append, List.prod_append,
      prod_map_eval_reverse_invTree cs, List.map_singleton, List.map_singleton,
      List.prod_singleton, eval_invTree, List.map_cons, List.prod_cons, mul_inv_rev]

private lemma exists_commutatorTree_of_iteratedCommutator :
    ∀ {l : List G}, 1 ≤ l.length →
      ∃ c : CommutatorTree G, c.weight = l.length ∧ c.eval = Group.iteratedCommutator l
  | [], h => by simp at h
  | [x], _ => ⟨leaf x, rfl, by simp⟩
  | x :: y :: xs, _ => by
    obtain ⟨c, hcw, hce⟩ := exists_commutatorTree_of_iteratedCommutator (l := y :: xs) (by simp)
    refine ⟨comm (leaf x⁻¹) (invTree c), by simp [weight_invTree, hcw, Nat.add_comm], ?_⟩
    rw [Group.iteratedCommutator_cons_cons, ← hce, eval_comm, eval_leaf, eval_invTree,
      rightComm_eq_commutatorElement_inv, inv_inv, inv_inv]

end LowerCentral

end CommutatorTree

/-- For $i \ge 1$, `(⊤ : Subgroup G).lowerCentralSeries (i - 1)` is generated by the evaluations of
all formal commutator trees of weight $i$. -/
theorem lowerCentralSeries_eq_closure_commutatorTree {G : Type*} [Group G] {i : ℕ} (hi : 1 ≤ i) :
    (⊤ : Subgroup G).lowerCentralSeries (i - 1) =
      Subgroup.closure {g : G | ∃ c : CommutatorTree G, c.weight = i ∧ c.eval = g} := by
  rw [Subgroup.lowerCentralSeries_eq_closure_iteratedCommutator G (i - 1)]
  refine le_antisymm ((Subgroup.closure_le _).mpr ?_) ((Subgroup.closure_le _).mpr ?_)
  · rintro _ ⟨l, hl, rfl⟩
    obtain ⟨c, hcw, hce⟩ := CommutatorTree.exists_commutatorTree_of_iteratedCommutator
      (l := l) (by omega)
    exact Subgroup.subset_closure ⟨c, hcw.trans (by omega), hce⟩
  · rintro _ ⟨c, hcw, rfl⟩
    rw [← Subgroup.lowerCentralSeries_eq_closure_iteratedCommutator G (i - 1), ← hcw]
    exact c.eval_mem_lowerCentralSeries

section PureTreeCollection

variable {G : Type*}

open CommutatorTree

private def commRightList (c : CommutatorTree G) : List (CommutatorTree G) → List (CommutatorTree G)
  | [] => []
  | b :: bs => commRightList c bs ++ [comm c b] ++ commRightList (comm c b) bs

private lemma mem_commRightList_invariants {c d : CommutatorTree G} {B : List (CommutatorTree G)}
    {w₂ : ℕ} (hB : ∀ b ∈ B, w₂ ≤ b.weight) (hd : d ∈ commRightList c B) :
    d.firstEntry = c.firstEntry ∧ c.weight + w₂ ≤ d.weight ∧
      ∀ x ∈ c.entries, x ∈ d.entries := by
  induction B generalizing c d with
  | nil => simp [commRightList] at hd
  | cons b bs ih =>
    have hb : w₂ ≤ b.weight := hB b List.mem_cons_self
    have hbs : ∀ b' ∈ bs, w₂ ≤ b'.weight := fun b' hb' ↦ hB b' (List.mem_cons_of_mem b hb')
    simp only [commRightList, List.mem_append, List.mem_singleton] at hd
    rcases hd with (hd | rfl) | hd
    · exact ih hbs hd
    · exact ⟨rfl, by rw [weight_comm]; omega, fun x hx ↦ by simp [hx]⟩
    · obtain ⟨hfe, hw, hent⟩ := ih (c := comm c b) hbs hd
      rw [weight_comm] at hw
      exact ⟨hfe, by omega, fun x hx ↦ hent x (by simp [hx])⟩

private def commLeftList : List (CommutatorTree G) → CommutatorTree G → List (CommutatorTree G)
  | [], _ => []
  | a :: as, c => [comm a c] ++ commRightList (comm a c) as ++ commLeftList as c

private lemma mem_commLeftList_invariants {A : List (CommutatorTree G)} {c d : CommutatorTree G}
    {w₁ : ℕ} (hA : ∀ a ∈ A, w₁ ≤ a.weight) (hd : d ∈ commLeftList A c) :
    (∃ a ∈ A, d.firstEntry = a.firstEntry ∧ ∀ x ∈ a.entries, x ∈ d.entries) ∧
      w₁ + c.weight ≤ d.weight ∧ ∀ x ∈ c.entries, x ∈ d.entries := by
  induction A with
  | nil => simp [commLeftList] at hd
  | cons a as ih =>
    have ha : w₁ ≤ a.weight := hA a List.mem_cons_self
    have has : ∀ a' ∈ as, w₁ ≤ a'.weight := fun a' ha' ↦ hA a' (List.mem_cons_of_mem a ha')
    simp only [commLeftList, List.mem_append, List.mem_singleton] at hd
    rcases hd with (rfl | hd) | hd
    · exact ⟨⟨a, List.mem_cons_self, rfl, fun x hx ↦ by simp [hx]⟩,
        by rw [weight_comm]; omega, fun x hx ↦ by simp [hx]⟩
    · obtain ⟨hfe, hw, hent⟩ :=
        mem_commRightList_invariants (w₂ := 1) (fun a' _ ↦ one_le_weight a') hd
      rw [weight_comm] at hw
      exact ⟨⟨a, List.mem_cons_self, hfe, fun x hx ↦ hent x (by simp [hx])⟩,
        by omega, fun x hx ↦ hent x (by simp [hx])⟩
    · obtain ⟨⟨a', ha', hfe, ha'ent⟩, hw, hcent⟩ := ih has hd
      exact ⟨⟨a', List.mem_cons_of_mem a ha', hfe, ha'ent⟩, hw, hcent⟩

private def commListList (A : List (CommutatorTree G)) :
    List (CommutatorTree G) → List (CommutatorTree G)
  | [] => []
  | b :: bs => commListList A bs ++ commLeftList A b ++ commListList (commLeftList A b) bs

private lemma mem_commListList_invariants {A B : List (CommutatorTree G)} {d : CommutatorTree G}
    {w₁ w₂ : ℕ} {x : G} (hA : ∀ a ∈ A, w₁ ≤ a.weight) (hB : ∀ b ∈ B, w₂ ≤ b.weight)
    (hAB : (∀ a ∈ A, x ∈ a.entries) ∨ (∀ b ∈ B, x ∈ b.entries))
    (hd : d ∈ commListList A B) : w₁ + w₂ ≤ d.weight ∧ x ∈ d.entries := by
  induction B generalizing A d w₁ with
  | nil => simp [commListList] at hd
  | cons b bs ih =>
    have hb : w₂ ≤ b.weight := hB b List.mem_cons_self
    have hbs : ∀ b' ∈ bs, w₂ ≤ b'.weight := fun b' hb' ↦ hB b' (List.mem_cons_of_mem b hb')
    have hL_w : ∀ c ∈ commLeftList A b, w₁ + b.weight ≤ c.weight :=
      fun _ hc ↦ (mem_commLeftList_invariants hA hc).2.1
    simp only [commListList, List.mem_append] at hd
    rcases hAB with hAx | hBx
    · have hL_x : ∀ c ∈ commLeftList A b, x ∈ c.entries := fun c hc ↦ by
        obtain ⟨⟨a, ha, _, hae⟩, -⟩ := mem_commLeftList_invariants hA hc
        exact hae x (hAx a ha)
      rcases hd with (hd | hd) | hd
      · exact ih hA hbs (Or.inl hAx) hd
      · exact ⟨by have hw := hL_w d hd; omega, hL_x d hd⟩
      · obtain ⟨hw, hdx⟩ := ih hL_w hbs (Or.inl hL_x) hd
        exact ⟨by omega, hdx⟩
    · have hb_x : x ∈ b.entries := hBx b List.mem_cons_self
      have hbs_x : ∀ b' ∈ bs, x ∈ b'.entries := fun b' hb' ↦ hBx b' (List.mem_cons_of_mem b hb')
      rcases hd with (hd | hd) | hd
      · exact ih hA hbs (Or.inr hbs_x) hd
      · obtain ⟨_, hw, hbe⟩ := mem_commLeftList_invariants hA hd
        exact ⟨by omega, hbe x hb_x⟩
      · obtain ⟨hw, hdx⟩ := ih hL_w hbs (Or.inr hbs_x) hd
        exact ⟨by omega, hdx⟩

private def toInvCommPair (x : G) : CommutatorTree G → CommutatorTree G × CommutatorTree G
  | CommutatorTree.leaf _ => (leaf x, leaf x)
  | CommutatorTree.comm c₁ c₂ => (c₂, c₁)

end PureTreeCollection

section CommutatorCollection

variable {G : Type*} [Group G]

open CommutatorTree

private lemma eval_commRightList (c : CommutatorTree G) (B : List (CommutatorTree G)) :
    ((commRightList c B).map eval).prod = rightComm c.eval (B.map eval).prod := by
  induction B generalizing c with
  | nil => simp [commRightList]
  | cons b bs ih =>
    simp only [commRightList, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, eval_comm, ih c, ih (comm c b)]
    rw [rightComm_mul_right, mul_assoc]

private lemma eval_commLeftList (A : List (CommutatorTree G)) (c : CommutatorTree G) :
    ((commLeftList A c).map eval).prod = rightComm (A.map eval).prod c.eval := by
  induction A with
  | nil => simp [commLeftList]
  | cons a as ih =>
    simp only [commLeftList, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, eval_comm, eval_commRightList, ih]
    rw [rightComm_mul_left]

private lemma eval_commListList (A B : List (CommutatorTree G)) :
    ((commListList A B).map eval).prod = rightComm (A.map eval).prod (B.map eval).prod := by
  induction B generalizing A with
  | nil => simp [commListList]
  | cons b bs ih =>
    simp only [commListList, List.map_append, List.prod_append, List.map_cons, List.prod_cons,
      ih A, eval_commLeftList, ih (commLeftList A b)]
    rw [rightComm_mul_right, mul_assoc]

private lemma prod_map_eval_replicate_flatten (B : List (CommutatorTree G)) :
    ∀ n : ℕ, (((List.replicate n B).flatten).map eval).prod = (B.map eval).prod ^ n
  | 0 => by simp
  | n + 1 => by
    rw [List.replicate_succ, List.flatten_cons, List.map_append, List.prod_append,
      prod_map_eval_replicate_flatten B n, pow_succ']

private lemma mul_pow_commutatorTree (A B : List (CommutatorTree G)) {w₁ w₂ : ℕ} {x : G}
    (hw₁ : 1 ≤ w₁) (hw₂ : 1 ≤ w₂) (hA : ∀ a ∈ A, w₁ ≤ a.weight) (hB : ∀ b ∈ B, w₂ ≤ b.weight)
    (hAB : (∀ a ∈ A, x ∈ a.entries) ∨ (∀ b ∈ B, x ∈ b.entries)) (n : ℕ) :
    ∃ R : List (CommutatorTree G), (∀ d ∈ R, w₁ + w₂ ≤ d.weight ∧ x ∈ d.entries) ∧
      ((A.map eval).prod * (B.map eval).prod) ^ n =
        (A.map eval).prod ^ n * (B.map eval).prod ^ n * (R.map eval).prod := by
  induction n with
  | zero => exact ⟨[], by simp, by simp⟩
  | succ n ih =>
    obtain ⟨Rn, hRn, heq⟩ := ih
    let Bn := (List.replicate n B).flatten ++ Rn
    have hBn_w : ∀ b ∈ Bn, w₂ ≤ b.weight := fun b hb ↦ by
      rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨L, hL, hbL⟩ := List.mem_flatten.mp hb
        exact hB b (List.eq_of_mem_replicate hL ▸ hbL)
      · have hdw := (hRn b hb).1; omega
    have hBnA_x : (∀ b ∈ Bn, x ∈ b.entries) ∨ (∀ a ∈ A, x ∈ a.entries) :=
      hAB.elim Or.inr fun hBx ↦ Or.inl fun b hb ↦ by
        rcases List.mem_append.mp hb with hb | hb
        · obtain ⟨L, hL, hbL⟩ := List.mem_flatten.mp hb
          exact hBx b (List.eq_of_mem_replicate hL ▸ hbL)
        · exact (hRn b hb).2
    let M := Rn ++ commListList Bn A
    have hM : ∀ d ∈ M, w₁ + w₂ ≤ d.weight ∧ x ∈ d.entries := fun d hd ↦
      (List.mem_append.mp hd).elim (hRn d) fun hd' ↦ by
        obtain ⟨hw, hdx⟩ := mem_commListList_invariants hBn_w hA hBnA_x hd'
        exact ⟨by omega, hdx⟩
    let Rnext := M ++ commListList M B
    refine ⟨Rnext, fun d hd ↦ (List.mem_append.mp hd).elim (hM d) fun hd' ↦ ?_, ?_⟩
    · obtain ⟨hw, hdx⟩ := mem_commListList_invariants (fun c hc ↦ (hM c hc).1) hB
        (Or.inl fun c hc ↦ (hM c hc).2) hd'
      exact ⟨by omega, hdx⟩
    · let U := (A.map eval).prod; let V := (B.map eval).prod
      have hBn_e : (Bn.map eval).prod = V ^ n * (Rn.map eval).prod := by
        dsimp only [Bn, V]; rw [List.map_append, List.prod_append, prod_map_eval_replicate_flatten]
      have hM_e : (M.map eval).prod = (Rn.map eval).prod * rightComm (Bn.map eval).prod U := by
        dsimp only [M, U]; rw [List.map_append, List.prod_append, eval_commListList]
      have hR_e : (Rnext.map eval).prod = (M.map eval).prod * rightComm (M.map eval).prod V := by
        dsimp only [Rnext, V]; rw [List.map_append, List.prod_append, eval_commListList]
      calc
        (U * V) ^ (n + 1) = U ^ n * V ^ n * (Rn.map eval).prod * (U * V) := by rw [pow_succ, heq]
        _ = U ^ n * ((Bn.map eval).prod * U) * V := by rw [hBn_e]; simp only [mul_assoc]
        _ = U ^ (n + 1) * V ^ n * ((M.map eval).prod * V) := by
          rw [mul_eq_mul_rightComm (Bn.map eval).prod U, hM_e, hBn_e, pow_succ]
          simp only [mul_assoc]
        _ = U ^ (n + 1) * V ^ (n + 1) * (Rnext.map eval).prod := by
          rw [mul_eq_mul_rightComm (M.map eval).prod V, hR_e, pow_succ, pow_succ]
          simp only [mul_assoc]

private lemma exists_commutatorTree_prod_rightConj_aux :
    ∀ (n : ℕ) (x : G) (g : Fin n → G), ∃ L : List (CommutatorTree G),
      (∀ c ∈ L, 2 ≤ c.weight ∧ c.firstEntry = x) ∧
      (List.ofFn fun i ↦ rightConj x (g i)).prod = x ^ n * (L.map eval).prod
  | 0, x, _ => ⟨[], by simp, by simp⟩
  | n + 1, x, g => by
    obtain ⟨L₀, hL₀, ih⟩ := exists_commutatorTree_prod_rightConj_aux n x (fun i ↦ g i.castSucc)
    let L := L₀ ++ commLeftList L₀ (leaf x) ++ [comm (leaf x) (leaf (g (Fin.last n)))]
    refine ⟨L, fun c hc ↦ ?_, ?_⟩
    · simp only [L, List.mem_append, List.mem_singleton] at hc
      rcases hc with (hc | hc) | rfl
      · exact hL₀ c hc
      · obtain ⟨⟨a, ha, hfe, _⟩, hw, _⟩ :=
          mem_commLeftList_invariants (fun a ha ↦ (hL₀ a ha).1) hc
        rw [weight_leaf] at hw
        exact ⟨by omega, hfe.trans (hL₀ a ha).2⟩
      · exact ⟨by simp, rfl⟩
    · rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton, ih]
      have hL_e : (L.map eval).prod =
          (L₀.map eval).prod * rightComm (L₀.map eval).prod x * rightComm x (g (Fin.last n)) := by
        simp [L, List.map_append, List.prod_append, eval_commLeftList, mul_assoc]
      rw [rightConj_eq_mul_rightComm, hL_e, pow_succ]
      have hswap := mul_eq_mul_rightComm (L₀.map eval).prod x
      calc
        x ^ n * (L₀.map eval).prod * (x * rightComm x (g (Fin.last n))) =
            x ^ n * ((L₀.map eval).prod * x) * rightComm x (g (Fin.last n)) := by
          simp only [mul_assoc]
        _ = x ^ n * x * ((L₀.map eval).prod * rightComm (L₀.map eval).prod x *
            rightComm x (g (Fin.last n))) := by rw [hswap]; simp only [mul_assoc]

/-- For $k \ge 2$, $x \in G$, and $g_1, \dots, g_k \in G$, the conjugate product
$x^{g_1} \cdots x^{g_k}$ equals $x^k \sigma_2$, where $\sigma_2$ is a product of formal commutator
trees of weight at least $2$ each having leftmost entry $x$. -/
theorem exists_commutatorTree_prod_rightConj {k : ℕ} (hk : 2 ≤ k) (x : G) (g : Fin k → G) :
    ∃ L : List (CommutatorTree G),
      (∀ c ∈ L, 2 ≤ c.weight ∧ c.firstEntry = x) ∧
      (List.ofFn fun i ↦ rightConj x (g i)).prod = x ^ k * (L.map CommutatorTree.eval).prod := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact exists_commutatorTree_prod_rightConj_aux (2 + m) x g

/-- If $k \ge 2$ and $o_{\bullet}(x) = k$, then $x^k$ is a product of commutators
$[c_{i,1}, c_{i,2}]$ such that the leftmost entry of each $c_{i,2}$ is $x$. -/
theorem exists_commutatorTree_prod_pow_of_generalizedOrder_eq {k : ℕ} (hk : 2 ≤ k) {x : G}
    (hx : Group.generalizedOrder x = k) :
    ∃ L : List (CommutatorTree G × CommutatorTree G),
      (∀ p ∈ L, p.2.firstEntry = x) ∧
      x ^ k = (L.map fun p ↦ (CommutatorTree.comm p.1 p.2).eval).prod := by
  obtain ⟨g₀, hg₀⟩ := Group.exists_evalConjWord_eq_one_generalizedOrder
    (Group.generalizedOrder_pos_iff.mp (by rw [hx]; omega))
  let g : Fin k → G := g₀ ∘ Fin.cast hx.symm
  have hg_prod : (List.ofFn fun i ↦ rightConj x (g i)).prod = 1 := by
    rw [← evalConjWord_eq_prod_rightConj]; dsimp only [g]; rwa [Group.evalConjWord_comp_cast]
  obtain ⟨L₀, hL₀, hdecomp⟩ := exists_commutatorTree_prod_rightConj hk x g
  have hpow : x ^ k = (L₀.map eval).prod⁻¹ := eq_inv_of_mul_eq_one_left (hg_prod ▸ hdecomp).symm
  refine ⟨L₀.reverse.map (toInvCommPair x), fun p hp ↦ ?_, ?_⟩
  · obtain ⟨c, hc_rev, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hw, hfe⟩ := hL₀ c (List.mem_reverse.mp hc_rev)
    obtain ⟨c₁, c₂, rfl⟩ := two_le_weight_iff_exists_comm.mp hw
    simpa [toInvCommPair] using hfe
  · rw [hpow, ← prod_map_eval_reverse_invTree, List.map_map, List.map_map]; congr 1
    refine List.map_congr_left fun c hc_rev ↦ ?_
    obtain ⟨c₁, c₂, rfl⟩ := two_le_weight_iff_exists_comm.mp (hL₀ c (List.mem_reverse.mp hc_rev)).1
    simp [toInvCommPair, invTree]

private lemma collect_mul_eval_list (c : CommutatorTree G) {w : ℕ} {x : G} :
    ∀ (Ls : List (List (CommutatorTree G))),
      (∀ S ∈ Ls, ∀ d ∈ S, w ≤ d.weight ∧ x ∈ d.entries) →
      ∃ T : List (CommutatorTree G), (∀ d ∈ T, w ≤ d.weight ∧ x ∈ d.entries) ∧
        (Ls.map fun S ↦ c.eval * (S.map eval).prod).prod =
          c.eval ^ Ls.length * (T.map eval).prod
  | [], _ => ⟨[], by simp, by simp⟩
  | S :: Ls', hLs => by
    have hS : ∀ d ∈ S, w ≤ d.weight ∧ x ∈ d.entries := fun d hd ↦ hLs S List.mem_cons_self d hd
    obtain ⟨T', hT', heq⟩ := collect_mul_eval_list c Ls'
      fun S' hS' d hd ↦ hLs S' (List.mem_cons_of_mem S hS') d hd
    let Cm := List.replicate Ls'.length c
    let T := S ++ commListList S Cm ++ T'
    refine ⟨T, fun d hd ↦ ?_, ?_⟩
    · simp only [T, List.mem_append] at hd
      rcases hd with (hd | hd) | hd
      · exact hS d hd
      · obtain ⟨hw, hdx⟩ := mem_commListList_invariants (fun a ha ↦ (hS a ha).1)
          (fun b _ ↦ one_le_weight b) (Or.inl fun a ha ↦ (hS a ha).2) hd
        exact ⟨by omega, hdx⟩
      · exact hT' d hd
    · have hT_e : (T.map eval).prod = (S.map eval).prod *
          rightComm (S.map eval).prod (c.eval ^ Ls'.length) * (T'.map eval).prod := by
        simp [T, Cm, List.map_append, List.prod_append, eval_commListList, List.map_replicate,
          List.prod_replicate, mul_assoc]
      simp only [List.map_cons, List.prod_cons, List.length_cons, heq, hT_e, pow_succ']
      have hswap := mul_eq_mul_rightComm (S.map eval).prod (c.eval ^ Ls'.length)
      calc
        c.eval * (S.map eval).prod * (c.eval ^ Ls'.length * (T'.map eval).prod) =
            c.eval * ((S.map eval).prod * c.eval ^ Ls'.length) * (T'.map eval).prod := by
          simp only [mul_assoc]
        _ = c.eval * c.eval ^ Ls'.length * ((S.map eval).prod *
            rightComm (S.map eval).prod (c.eval ^ Ls'.length) * (T'.map eval).prod) := by
          rw [hswap]; simp only [mul_assoc]

private lemma comm_pow_of_left_ih {k : ℕ} (hk : 2 ≤ k) {x : G}
    (c₁ c₂ : CommutatorTree G) (hx : x ∈ c₁.entries) (L₁ : List (CommutatorTree G))
    (hL₁ : ∀ d ∈ L₁, c₁.weight + 1 ≤ d.weight ∧ x ∈ d.entries)
    (hpow₁ : c₁.eval ^ k = (L₁.map eval).prod) :
    ∃ L : List (CommutatorTree G),
      (∀ d ∈ L, (comm c₁ c₂).weight + 1 ≤ d.weight ∧ x ∈ d.entries) ∧
      (comm c₁ c₂).eval ^ k = (L.map eval).prod := by
  let c := comm c₁ c₂
  let Ls := (List.range k).reverse.map fun j ↦ commRightList c (List.replicate j c₁)
  have hLs : ∀ S ∈ Ls, ∀ d ∈ S, c.weight + 1 ≤ d.weight ∧ x ∈ d.entries := fun S hS d hd ↦ by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hS
    obtain ⟨_, hw, hent⟩ := mem_commRightList_invariants (w₂ := 1) (fun b _ ↦ one_le_weight b) hd
    exact ⟨by omega, hent x (by simp [c, hx])⟩
  obtain ⟨T, hT, hT_eval⟩ := collect_mul_eval_list c Ls hLs
  have hpow_comm : rightComm (c₁.eval ^ k) c₂.eval = c.eval ^ k * (T.map eval).prod := by
    rw [rightComm_pow_left c₁.eval c₂.eval (by omega), ← eval_comm]
    have hmap : ((List.range k).reverse.map fun j ↦ rightConj c.eval (c₁.eval ^ j)) =
        Ls.map fun S ↦ c.eval * (S.map eval).prod := by
      simp only [Ls, List.map_map, Function.comp_def]
      refine List.map_congr_left fun j _ ↦ ?_
      rw [rightConj_eq_mul_rightComm, eval_commRightList]
      simp [List.map_replicate, List.prod_replicate]
    rw [hmap, hT_eval, show Ls.length = k by simp [Ls]]
  have hc_pow : c.eval ^ k = rightComm (L₁.map eval).prod c₂.eval * (T.map eval).prod⁻¹ := by
    rw [← hpow₁, hpow_comm]; group
  refine ⟨commLeftList L₁ c₂ ++ T.reverse.map invTree, fun d hd ↦ ?_, ?_⟩
  · rcases List.mem_append.mp hd with hd | hd
    · obtain ⟨⟨a, ha, _, hae⟩, hw, _⟩ :=
        mem_commLeftList_invariants (fun a ha ↦ (hL₁ a ha).1) hd
      rw [weight_comm]; exact ⟨by omega, hae x (hL₁ a ha).2⟩
    · obtain ⟨t, ht_rev, rfl⟩ := List.mem_map.mp hd
      obtain ⟨htw, htx⟩ := hT t (List.mem_reverse.mp ht_rev)
      have hc2 : 2 ≤ t.weight := by
        have h1 := one_le_weight c₁; have h2 := one_le_weight c₂; rw [weight_comm] at htw; omega
      exact ⟨by rwa [weight_invTree], (mem_entries_invTree_of_two_le hc2 x).mpr htx⟩
  · rw [hc_pow, ← eval_commLeftList, ← prod_map_eval_reverse_invTree, List.map_append,
      List.prod_append]

/-- If $k \ge 2$, $o_{\bullet}(x) = k$, and $c$ is a formal commutator tree containing $x$ among
its leaf entries, then $c.\mathrm{eval}^k$ is a product of formal commutator trees each of weight
at least $c.\mathrm{weight} + 1$ and containing $x$. -/
theorem exists_commutatorTree_prod_tree_pow_of_generalizedOrder_eq {k : ℕ} (hk : 2 ≤ k) {x : G}
    (hx : Group.generalizedOrder x = k) (c : CommutatorTree G) (hmem : x ∈ c.entries) :
    ∃ L : List (CommutatorTree G),
      (∀ d ∈ L, c.weight + 1 ≤ d.weight ∧ x ∈ d.entries) ∧
      c.eval ^ k = (L.map CommutatorTree.eval).prod := by
  induction c with
  | leaf y =>
    rcases List.mem_singleton.mp hmem with rfl
    obtain ⟨L₀, hL₀, hpow⟩ := exists_commutatorTree_prod_pow_of_generalizedOrder_eq hk hx
    refine ⟨L₀.map fun p ↦ comm p.1 p.2, fun d hd ↦ ?_, by rw [List.map_map]; exact hpow⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
    have hw₁ := one_le_weight p.1; have hw₂ := one_le_weight p.2
    refine ⟨by simp; omega, ?_⟩
    rw [entries_comm, List.mem_append, ← hL₀ p hp]; exact Or.inr p.2.firstEntry_mem_entries
  | comm c₁ c₂ ih₁ ih₂ =>
    rcases List.mem_append.mp (entries_comm c₁ c₂ ▸ hmem) with hx₁ | hx₂
    · obtain ⟨L₁, hL₁, hpow₁⟩ := ih₁ hx₁
      exact comm_pow_of_left_ih hk c₁ c₂ hx₁ L₁ hL₁ hpow₁
    · obtain ⟨L₂, hL₂, hpow₂⟩ := ih₂ hx₂
      obtain ⟨L', hL', hpow'⟩ := comm_pow_of_left_ih hk c₂ c₁ hx₂ L₂ hL₂ hpow₂
      refine ⟨L'.reverse.map invTree, fun d hd ↦ ?_, ?_⟩
      · obtain ⟨t, ht_rev, rfl⟩ := List.mem_map.mp hd
        obtain ⟨htw, htx⟩ := hL' t (List.mem_reverse.mp ht_rev)
        have h1 := one_le_weight c₁; have h2 := one_le_weight c₂
        have ht2 : 2 ≤ t.weight := by rw [weight_comm] at htw; omega
        rw [weight_invTree, weight_comm]; rw [weight_comm] at htw
        exact ⟨by omega, (mem_entries_invTree_of_two_le ht2 x).mpr htx⟩
      · rw [eval_comm, ← inv_rightComm, inv_pow, ← eval_comm, hpow',
          ← prod_map_eval_reverse_invTree]

/-- If $k \ge 2$, $m \ge 1$, $o_{\bullet}(x) = k$, and $S$ is a list of formal commutator trees each
of weight at least $m$ and containing $x$, then $(S.\mathrm{map}\ \mathrm{eval}).\mathrm{prod}^k$ is
a product of formal commutator trees each of weight at least $m + 1$ and containing $x$. -/
theorem exists_commutatorTree_prod_list_pow_of_generalizedOrder_eq {k m : ℕ} (hk : 2 ≤ k)
    (hm : 1 ≤ m) {x : G} (hx : Group.generalizedOrder x = k) (S : List (CommutatorTree G))
    (hS : ∀ d ∈ S, m ≤ d.weight ∧ x ∈ d.entries) :
    ∃ L : List (CommutatorTree G),
      (∀ d ∈ L, m + 1 ≤ d.weight ∧ x ∈ d.entries) ∧
      (S.map CommutatorTree.eval).prod ^ k = (L.map CommutatorTree.eval).prod := by
  induction S with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons c S' ih =>
    obtain ⟨hcw, hcx⟩ := hS c List.mem_cons_self
    have hS' : ∀ d ∈ S', m ≤ d.weight ∧ x ∈ d.entries :=
      fun d hd ↦ hS d (List.mem_cons_of_mem c hd)
    obtain ⟨L₁, hL₁, hpow₁⟩ :=
      exists_commutatorTree_prod_tree_pow_of_generalizedOrder_eq hk hx c hcx
    obtain ⟨L₂, hL₂, hpow₂⟩ := ih hS'
    obtain ⟨R, hR, hmul⟩ := mul_pow_commutatorTree [c] S' hm hm
      (fun a ha ↦ by simpa [List.mem_singleton.mp ha] using hcw) (fun b hb ↦ (hS' b hb).1)
      (Or.inl fun a ha ↦ by simpa [List.mem_singleton.mp ha] using hcx) k
    refine ⟨L₁ ++ L₂ ++ R, fun d hd ↦ ?_, ?_⟩
    · simp only [List.mem_append] at hd
      rcases hd with (hd | hd) | hd
      · obtain ⟨hdw, hdx⟩ := hL₁ d hd; exact ⟨by omega, hdx⟩
      · exact hL₂ d hd
      · obtain ⟨hdw, hdx⟩ := hR d hd; exact ⟨by omega, hdx⟩
    · rw [List.map_singleton, List.prod_singleton] at hmul
      rw [List.map_cons, List.prod_cons, hmul, hpow₁, hpow₂, List.map_append, List.map_append,
        List.prod_append, List.prod_append]

/-- If $k \ge 2$, $m \in \mathbb{N}$, and $o_{\bullet}(x) = k$, then for any
$g_1, \dots, g_k \in G$, $(x^{g_1} \cdots x^{g_k})^{k^m} = x^{k^{m+1}} \sigma_{m+1}$, where
$\sigma_{m+1}$ is a product of formal commutator trees each of weight at least $m + 1$ and
containing $x$. -/
theorem exists_commutatorTree_prod_rightConj_pow_pow_of_generalizedOrder_eq {k : ℕ} (hk : 2 ≤ k)
    (m : ℕ) {x : G} (hx : Group.generalizedOrder x = k) (g : Fin k → G) :
    ∃ L : List (CommutatorTree G),
      (∀ d ∈ L, m + 1 ≤ d.weight ∧ x ∈ d.entries) ∧
      ((List.ofFn fun i ↦ rightConj x (g i)).prod) ^ (k ^ m) =
        x ^ (k ^ (m + 1)) * (L.map CommutatorTree.eval).prod := by
  induction m with
  | zero =>
    obtain ⟨L₀, hL₀, hdecomp⟩ := exists_commutatorTree_prod_rightConj hk x g
    refine ⟨L₀, fun d hd ↦ ?_, ?_⟩
    · have hw := (hL₀ d hd).1; exact ⟨by omega, (hL₀ d hd).2 ▸ d.firstEntry_mem_entries⟩
    · simpa only [pow_zero, Nat.zero_add, pow_one] using hdecomp
  | succ n ih =>
    obtain ⟨Ln, hLn, heq⟩ := ih
    let A := List.replicate (k ^ (n + 1)) (leaf x)
    have hA_e : (A.map eval).prod = x ^ (k ^ (n + 1)) := by
      simp [A, List.map_replicate, List.prod_replicate]
    obtain ⟨R, hR, hmul⟩ := mul_pow_commutatorTree (x := x) A Ln le_rfl (by omega)
      (fun a _ ↦ a.one_le_weight) (fun b hb ↦ (hLn b hb).1)
      (Or.inl fun a ha ↦ by dsimp only [A] at ha; rw [List.mem_replicate] at ha; simp [ha.2]) k
    obtain ⟨L', hL', hpowL⟩ :=
      exists_commutatorTree_prod_list_pow_of_generalizedOrder_eq hk (by omega) hx Ln hLn
    refine ⟨L' ++ R, fun d hd ↦ (List.mem_append.mp hd).elim (hL' d) fun hd' ↦ ?_, ?_⟩
    · obtain ⟨hdw, hdx⟩ := hR d hd'; exact ⟨by omega, hdx⟩
    · rw [pow_succ, pow_mul, heq, ← hA_e, hmul, hA_e, ← pow_mul, ← pow_succ, hpowL,
        List.map_append, List.prod_append, mul_assoc]

end CommutatorCollection

end CommutatorTrees

section NilpotentMainTheorem

/-- If $o_{\bullet}(x) = k$, then $x^{k^m}$ belongs to `(⊤ : Subgroup G).lowerCentralSeries (m - 1)`
for every $m \ge 1$. -/
theorem pow_generalizedOrder_pow_mem_lowerCentralSeries {G : Type*} [Group G] (x : G) {k : ℕ}
    (hk : Group.generalizedOrder x = k) {m : ℕ} (hm : 1 ≤ m) :
    x ^ (k ^ m) ∈ (⊤ : Subgroup G).lowerCentralSeries (m - 1) := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with rfl | rfl | hk2
  · rw [Nat.zero_pow (by omega), pow_zero]; exact one_mem _
  · rw [Group.generalizedOrder_eq_one_iff.mp hk, one_pow]; exact one_mem _
  · rcases (by omega : m = 1 ∨ 2 ≤ m) with rfl | hm2
    · rw [Nat.sub_self, Subgroup.lowerCentralSeries_zero]; exact Subgroup.mem_top _
    · obtain ⟨g₀, hg₀⟩ :=
        Group.exists_evalConjWord_eq_one_generalizedOrder
          (Group.generalizedOrder_pos_iff.mp (by rw [hk]; omega))
      let g : Fin k → G := g₀ ∘ Fin.cast hk.symm
      have hg_prod : (List.ofFn fun i ↦ rightConj x (g i)).prod = 1 := by
        rw [← evalConjWord_eq_prod_rightConj]; dsimp only [g]; rwa [Group.evalConjWord_comp_cast]
      obtain ⟨L, hL, hpow⟩ := exists_commutatorTree_prod_rightConj_pow_pow_of_generalizedOrder_eq
        hk2 (m - 1) hk g
      rw [hg_prod, one_pow, show m - 1 + 1 = m by omega] at hpow
      rw [eq_inv_of_mul_eq_one_left hpow.symm]
      refine inv_mem (Subgroup.list_prod_mem _ fun y hy ↦ ?_)
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hy
      have hdw : m ≤ d.weight := by have h := (hL d hd).1; omega
      exact (⊤ : Subgroup G).lowerCentralSeries_antitone (by omega : m - 1 ≤ d.weight - 1)
        d.eval_mem_lowerCentralSeries

/-- In a nilpotent group $G$, every generalized torsion element has finite order. -/
theorem isOfFinOrder_of_isNilpotent_of_isGeneralizedTorsion {G : Type*} [Group G]
    [Group.IsNilpotent G] {x : G} (hx : Group.IsGeneralizedTorsion x) : IsOfFinOrder x := by
  set c := Group.nilpotencyClass G
  have hmem :=
    pow_generalizedOrder_pow_mem_lowerCentralSeries x rfl (m := c + 1) (Nat.zero_lt_succ c)
  rw [Nat.add_sub_cancel, Subgroup.lowerCentralSeries_nilpotencyClass, Subgroup.mem_bot] at hmem
  exact isOfFinOrder_iff_pow_eq_one.mpr
    ⟨_, pow_pos (Group.generalizedOrder_pos_iff.mpr hx) (c + 1), hmem⟩

/-- In a nilpotent group $G$, an element is generalized torsion iff it has finite order. -/
theorem isGeneralizedTorsion_iff_isOfFinOrder_of_isNilpotent {G : Type*} [Group G]
    [Group.IsNilpotent G] {x : G} : Group.IsGeneralizedTorsion x ↔ IsOfFinOrder x :=
  ⟨isOfFinOrder_of_isNilpotent_of_isGeneralizedTorsion, Group.IsGeneralizedTorsion.of_isOfFinOrder⟩

/-- In a nilpotent group $G$, $\mathrm{T}_{\bullet}(G) = \mathrm{T}(G)$. -/
theorem generalizedTorsion_eq_torsionSet_of_isNilpotent (G : Type*) [Group G]
    [Group.IsNilpotent G] : Group.generalizedTorsion G = torsionSet G := by
  ext x
  rw [Group.mem_generalizedTorsion_iff, mem_torsionSet_iff,
    isGeneralizedTorsion_iff_isOfFinOrder_of_isNilpotent]

end NilpotentMainTheorem

end Papers.arxiv_2302_09589
