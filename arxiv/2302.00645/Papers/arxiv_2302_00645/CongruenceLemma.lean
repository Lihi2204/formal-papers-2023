module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hunter Waldron, "A combinatorial proof of a
   partition perimeter inequality", arXiv:2302.00645, https://arxiv.org/abs/2302.00645. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_00645.Defs

/-!
# Congruence Lemma via Modular Diagram Rotation for Waldron (2023)

This module formalizes the modular-diagram bijection from Hunter
Waldron's *A Combinatorial Proof of a Partition Perimeter Inequality* (`arXiv:2302.00645`): for
`2 ≤ m`, `1 ≤ n`, and `R ⊆ {1, ..., m - 1}`, compositions of `n` with parts congruent modulo `m`
to elements of `R` are in explicit bijection (`congruenceEquiv`) with compositions of `n` having
parts in `R ∪ {m}` and last part in `R`, via flattening `modularDiagram m c` and inverting with
`collapseModBlocks m`.

## Main declarations

- `compModSet`, `compPartsInLastIn`: compositions with parts in `R` modulo `m`, and compositions
  with parts in `R ∪ {m}` and last part in `R`.
- `collapseModBlocks`: right-to-left block-collapsing inverse of `modularDiagram` flattening.
- `congruenceEquiv`, `congruence_lemma`: explicit bijection and cardinality equality.
- `congruence_figure5_witness`, `congruence_lemma_sharpness_zero`: Figure 5 witness at
  `(m, n) = (4, 27)` and `n = 0` sharpness counterexample.

## Source correspondence

- `draft.tex:458-534` (, Figure 5):
  `compModSet`, `compPartsInLastIn`, `collapseModBlocks`, `congruenceEquiv`, `congruence_lemma`,
  `congruence_figure5_witness`, `congruence_lemma_sharpness_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_00645

open scoped Finset

/-! ### Congruence Lemma -/

/-- Compositions of `n` whose parts are all congruent modulo `m` to some element of `R`. -/
def compModSet (n m : ℕ) (R : Finset ℕ) : Finset (Composition n) :=
  Finset.univ.filter fun c ↦ ∀ x ∈ c.blocks, ∃ r ∈ R, x ≡ r [MOD m]

/-- Definitional unfolding of `compModSet`. -/
theorem compModSet_def (n m : ℕ) (R : Finset ℕ) :
    compModSet n m R = Finset.univ.filter fun c ↦ ∀ x ∈ c.blocks, ∃ r ∈ R, x ≡ r [MOD m] := by
  rfl

@[simp]
theorem mem_compModSet {n m : ℕ} {R : Finset ℕ} {c : Composition n} :
    c ∈ compModSet n m R ↔ ∀ x ∈ c.blocks, ∃ r ∈ R, x ≡ r [MOD m] := by
  simp [compModSet_def]

/-- Compositions of `n` whose parts belong to `R ∪ {m}` and whose last part belongs to `R`. -/
def compPartsInLastIn (n m : ℕ) (R : Finset ℕ) : Finset (Composition n) :=
  Finset.univ.filter fun c ↦
    (∀ x ∈ c.blocks, x ∈ insert m R) ∧
      if h : c.blocks ≠ [] then c.blocks.getLast h ∈ R else False

/-- Definitional unfolding of `compPartsInLastIn`. -/
theorem compPartsInLastIn_def (n m : ℕ) (R : Finset ℕ) :
    compPartsInLastIn n m R =
      Finset.univ.filter fun c ↦
        (∀ x ∈ c.blocks, x ∈ insert m R) ∧
          if h : c.blocks ≠ [] then c.blocks.getLast h ∈ R else False := by rfl

@[simp]
theorem mem_compPartsInLastIn {n m : ℕ} {R : Finset ℕ} {c : Composition n} :
    c ∈ compPartsInLastIn n m R ↔
      (∀ x ∈ c.blocks, x ∈ insert m R) ∧ ∃ h : c.blocks ≠ [], c.blocks.getLast h ∈ R := by
  rw [compPartsInLastIn_def, Finset.mem_filter]; simp only [Finset.mem_univ, true_and]
  refine and_congr_right fun _ ↦ ?_; by_cases h : c.blocks ≠ [] <;> simp [h]

/-- Inverse modular-diagram operation (`draft.tex:493-499`): iterating upward from the last part,
each non-`m` block starts a new part and each `m` directly above is added to it. -/
def collapseModBlocks (m : ℕ) (l : List ℕ) : List ℕ :=
  l.foldr (fun a r ↦
    if a = m then match r with | [] => [m] | h :: t => (m + h) :: t else a :: r) []

/-- Definitional unfolding of `collapseModBlocks`. -/
theorem collapseModBlocks_def (m : ℕ) (l : List ℕ) :
    collapseModBlocks m l =
      l.foldr (fun a r ↦
        if a = m then match r with | [] => [m] | h :: t => (m + h) :: t else a :: r) [] := by rfl

@[simp]
theorem collapseModBlocks_nil (m : ℕ) : collapseModBlocks m [] = [] := by rfl

/-- Cons step for `collapseModBlocks`. -/
theorem collapseModBlocks_cons (m a : ℕ) (t : List ℕ) :
    collapseModBlocks m (a :: t) =
      if a = m then match collapseModBlocks m t with | [] => [m] | h :: r => (m + h) :: r
      else a :: collapseModBlocks m t := by rfl

private theorem mod_sub_one_add_one {m x r : ℕ} (hr1 : 1 ≤ r) (hrm : r < m)
    (hmod : x ≡ r [MOD m]) : (x - 1) % m + 1 = r := by
  have hxmod : x % m = r := by rw [Nat.ModEq] at hmod; rw [hmod, Nat.mod_eq_of_lt hrm]
  have hdiv : x = m * (x / m) + r := by have := Nat.div_add_mod x m; omega
  rw [show x - 1 = (r - 1) + m * (x / m) by omega, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (by omega)]
  omega

private theorem modularDiagramRow_lt {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r < m) :
    modularDiagramRow m r = [r] := by
  rw [modularDiagramRow_def, Nat.div_eq_of_lt (by omega : r - 1 < m),
    Nat.mod_eq_of_lt (by omega : r - 1 < m), List.replicate_zero, List.nil_append]
  simp [Nat.sub_add_cancel hr1]

private theorem modularDiagramRow_add_left {m h : ℕ} (hm : 1 ≤ m) (hh : 1 ≤ h) :
    modularDiagramRow m (m + h) = m :: modularDiagramRow m h := by
  rw [modularDiagramRow_def, modularDiagramRow_def, show m + h - 1 = (h - 1) + m by omega,
    Nat.add_div_right _ hm, Nat.add_mod_right, List.replicate_succ, List.cons_append]

private theorem modularDiagramRow_getLast {m x : ℕ} (hrow : modularDiagramRow m x ≠ []) :
    (modularDiagramRow m x).getLast hrow = (x - 1) % m + 1 := by
  have hq : (modularDiagramRow m x).getLast? = some ((x - 1) % m + 1) := by
    rw [modularDiagramRow_def, List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton]
  exact Option.some.inj ((List.getLast?_eq_some_getLast hrow).symm.trans hq)

private theorem mem_modularDiagram_flatten {n m y : ℕ} {c : Composition n} :
    y ∈ (modularDiagram m c).flatten ↔ ∃ x ∈ c.blocks, y ∈ modularDiagramRow m x := by
  rw [modularDiagram_def, List.mem_flatten]
  exact ⟨fun ⟨r, hr, hyr⟩ ↦ let ⟨x, hx, hrx⟩ := List.mem_map.mp hr; ⟨x, hx, hrx ▸ hyr⟩,
    fun ⟨x, hx, hyx⟩ ↦ ⟨modularDiagramRow m x, List.mem_map.mpr ⟨x, hx, rfl⟩, hyx⟩⟩

private theorem modularDiagram_flatten_pos {n m : ℕ} (hm : 1 ≤ m) (c : Composition n) :
    ∀ y ∈ (modularDiagram m c).flatten, 0 < y := fun _ hy ↦
  let ⟨_, _, hyx⟩ := mem_modularDiagram_flatten.mp hy; (mem_modularDiagramRow_le hm hyx).1

private theorem modularDiagram_flatten_insert {n m : ℕ} (hm : 2 ≤ m) {R : Finset ℕ}
    (hR : R ⊆ Finset.Icc 1 (m - 1)) {c : Composition n} (hc : c ∈ compModSet n m R) :
    ∀ y ∈ (modularDiagram m c).flatten, y ∈ insert m R := by
  intro y hy; obtain ⟨x, hx, hyx⟩ := mem_modularDiagram_flatten.mp hy
  obtain ⟨r, hr, hxr⟩ := mem_compModSet.mp hc x hx
  have hrIcc := Finset.mem_Icc.mp (hR hr)
  have hrem := mod_sub_one_add_one hrIcc.1 (by omega) hxr
  rw [modularDiagramRow_def, List.mem_append, List.mem_replicate, List.mem_singleton] at hyx
  rcases hyx with ⟨_, hmy⟩ | rfl
  · rw [hmy]; exact Finset.mem_insert_self m R
  · exact hrem ▸ Finset.mem_insert_of_mem hr

private theorem modularDiagram_flatten_sum {n m : ℕ} (c : Composition n) :
    (modularDiagram m c).flatten.sum = n := by
  have hmap : c.blocks.map (List.sum ∘ modularDiagramRow m) = c.blocks.map id :=
    List.map_congr_left fun x hx ↦ sum_modularDiagramRow (c.blocks_pos hx)
  rw [modularDiagram_def, List.sum_flatten, List.map_map, hmap, List.map_id, c.blocks_sum]

private theorem modularDiagram_flatten_last {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m)
    {R : Finset ℕ} (hR : R ⊆ Finset.Icc 1 (m - 1)) {c : Composition n}
    (hc : c ∈ compModSet n m R) :
    ∃ h : (modularDiagram m c).flatten ≠ [], (modularDiagram m c).flatten.getLast h ∈ R := by
  have hcne : c.blocks ≠ [] := by rw [ne_eq, c.blocks_eq_nil]; omega
  obtain ⟨r, hr, hxr⟩ := mem_compModSet.mp hc (c.blocks.getLast hcne) (List.getLast_mem hcne)
  have hrIcc := Finset.mem_Icc.mp (hR hr)
  have hrem := mod_sub_one_add_one hrIcc.1 (by omega) hxr
  have hflat : (modularDiagram m c).flatten =
      (c.blocks.dropLast.map (modularDiagramRow m)).flatten ++
        modularDiagramRow m (c.blocks.getLast hcne) := by
    conv_lhs => rw [modularDiagram_def, ← List.dropLast_append_getLast hcne]
    simp
  have hrow_ne : modularDiagramRow m (c.blocks.getLast hcne) ≠ [] := by
    rw [modularDiagramRow_def]; simp
  have hne : (modularDiagram m c).flatten ≠ [] :=
    hflat ▸ List.append_ne_nil_of_right_ne_nil _ hrow_ne
  refine ⟨hne, ?_⟩
  have hlast : (modularDiagram m c).flatten.getLast hne =
      (modularDiagramRow m (c.blocks.getLast hcne)).getLast hrow_ne := by
    simp only [hflat]; exact List.getLast_append_of_ne_nil _ hrow_ne
  rw [hlast, modularDiagramRow_getLast hrow_ne, hrem]; exact hr

private theorem collapseModBlocks_ne_nil {m : ℕ} :
    ∀ {l : List ℕ}, l ≠ [] → collapseModBlocks m l ≠ []
  | [], h => absurd rfl h
  | _ :: t, _ => by
    rw [collapseModBlocks_cons]; split_ifs <;> [cases collapseModBlocks m t <;> simp; simp]

private theorem collapseModBlocks_pos {m : ℕ} (hm : 0 < m) :
    ∀ {l : List ℕ}, (∀ x ∈ l, 0 < x) → ∀ x ∈ collapseModBlocks m l, 0 < x
  | [], _, _, hx => by simp at hx
  | a :: t, hl, x, hx => by
    have ha : 0 < a := hl a List.mem_cons_self
    have ih := collapseModBlocks_pos hm (fun y hy ↦ hl y (List.mem_cons_of_mem a hy))
    rw [collapseModBlocks_cons] at hx; split_ifs at hx
    · cases hres : collapseModBlocks m t with
      | nil => rw [hres] at hx; simp only [List.mem_singleton] at hx; exact hx ▸ hm
      | cons u us =>
        rw [hres, List.mem_cons] at hx
        rcases hx with rfl | hx'
        · omega
        · exact ih x (hres ▸ List.mem_cons_of_mem u hx')
    · exact (List.mem_cons.mp hx).elim (fun h ↦ h ▸ ha) (ih x)

private theorem collapseModBlocks_sum (m : ℕ) :
    ∀ l : List ℕ, (collapseModBlocks m l).sum = l.sum
  | [] => by simp
  | a :: t => by
    have ih := collapseModBlocks_sum m t; rw [collapseModBlocks_cons, List.sum_cons]
    split_ifs with h
    · rw [h]; cases hres : collapseModBlocks m t with
      | nil => rw [hres, List.sum_nil] at ih; simp [ih]
      | cons u us => rw [hres, List.sum_cons] at ih; simp [ih, add_assoc]
    · simp [ih]

private theorem collapseModBlocks_mem_mod {m : ℕ} {R : Finset ℕ} (hR : R ⊆ Finset.Icc 1 (m - 1)) :
    ∀ {l : List ℕ}, (∀ x ∈ l, x ∈ insert m R) → (∃ h : l ≠ [], l.getLast h ∈ R) →
      ∀ x ∈ collapseModBlocks m l, ∃ r ∈ R, x ≡ r [MOD m]
  | [], _, ⟨h, _⟩, _, _ => absurd rfl h
  | [a], _, ⟨_, haR⟩, x, hx => by
    simp only [List.getLast_singleton] at haR
    have haIcc := Finset.mem_Icc.mp (hR haR)
    rw [collapseModBlocks_cons, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
      collapseModBlocks_nil, List.mem_singleton] at hx
    exact ⟨a, haR, hx ▸ Nat.ModEq.rfl⟩
  | a :: b :: t, hl, ⟨_, hlast⟩, x, hx => by
    have ih := collapseModBlocks_mem_mod hR (fun y hy ↦ hl y (List.mem_cons_of_mem a hy))
      ⟨List.cons_ne_nil b t, by simpa using hlast⟩
    rw [collapseModBlocks_cons] at hx; split_ifs at hx with ham
    · cases hres : collapseModBlocks m (b :: t) with
      | nil => exact absurd hres (collapseModBlocks_ne_nil (List.cons_ne_nil b t))
      | cons u us =>
        rw [hres, List.mem_cons] at hx
        rcases hx with rfl | hx'
        · obtain ⟨r, hr, hur⟩ := ih u (hres ▸ List.mem_cons_self)
          exact ⟨r, hr, by simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_refl m)).add hur⟩
        · exact ih x (hres ▸ List.mem_cons_of_mem u hx')
    · exact (List.mem_cons.mp hx).elim (fun hxa ↦ ⟨x,
        hxa ▸ (Finset.mem_insert.mp (hl a List.mem_cons_self)).resolve_left ham, Nat.ModEq.rfl⟩)
        (ih x)

private theorem collapseModBlocks_replicate_append {m q r : ℕ} (hrm : r ≠ m) (ys : List ℕ) :
    collapseModBlocks m (List.replicate q m ++ r :: ys) =
      (q * m + r) :: collapseModBlocks m ys := by
  induction q with
  | zero =>
    rw [List.replicate_zero, List.nil_append, collapseModBlocks_cons,
      ite_eq_right_iff.mpr fun h ↦ absurd h hrm, zero_mul, zero_add]
  | succ q ih =>
    rw [List.replicate_succ, List.cons_append, collapseModBlocks_cons,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ih]; dsimp only; congr 1; ring

private theorem collapseModBlocks_modularDiagram_flatten {m : ℕ} (hm : 2 ≤ m)
    {R : Finset ℕ} (hR : R ⊆ Finset.Icc 1 (m - 1)) :
    ∀ {bs : List ℕ}, (∀ x ∈ bs, 0 < x) → (∀ x ∈ bs, ∃ r ∈ R, x ≡ r [MOD m]) →
      collapseModBlocks m (bs.map (modularDiagramRow m)).flatten = bs
  | [], _, _ => rfl
  | x :: xs, hpos, hmod => by
    have hx : 1 ≤ x := hpos x List.mem_cons_self
    obtain ⟨r, hr, hxr⟩ := hmod x List.mem_cons_self
    have hrIcc := Finset.mem_Icc.mp (hR hr)
    have hrem := mod_sub_one_add_one hrIcc.1 (by omega) hxr
    have ih := collapseModBlocks_modularDiagram_flatten hm hR
      (fun y hy ↦ hpos y (List.mem_cons_of_mem x hy))
      (fun y hy ↦ hmod y (List.mem_cons_of_mem x hy))
    rw [List.map_cons, List.flatten_cons, modularDiagramRow_def, hrem, List.append_assoc,
      List.singleton_append, collapseModBlocks_replicate_append (by omega), ih]
    have hdm := Nat.div_add_mod' (x - 1) m; congr 1; omega

private theorem modularDiagram_collapseModBlocks {m : ℕ} (hm : 2 ≤ m)
    {R : Finset ℕ} (hR : R ⊆ Finset.Icc 1 (m - 1)) :
    ∀ {l : List ℕ}, (∀ x ∈ l, x ∈ insert m R) → (∃ h : l ≠ [], l.getLast h ∈ R) →
      ((collapseModBlocks m l).map (modularDiagramRow m)).flatten = l
  | [], _, ⟨h, _⟩ => absurd rfl h
  | [a], _, ⟨_, haR⟩ => by
    simp only [List.getLast_singleton] at haR
    have haIcc := Finset.mem_Icc.mp (hR haR)
    rw [collapseModBlocks_cons, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
      collapseModBlocks_nil, List.map_singleton, List.flatten_singleton,
      modularDiagramRow_lt haIcc.1 (by omega)]
  | a :: b :: t, hl, ⟨_, hlast⟩ => by
    have htail_mem : ∀ y ∈ b :: t, y ∈ insert m R := fun y hy ↦ hl y (List.mem_cons_of_mem a hy)
    have ih := modularDiagram_collapseModBlocks hm hR htail_mem
      ⟨List.cons_ne_nil b t, by simpa using hlast⟩
    have htail_pos : ∀ y ∈ b :: t, 0 < y := fun y hy ↦
      (Finset.mem_insert.mp (htail_mem y hy)).elim (fun h ↦ by omega)
        (fun h ↦ (Finset.mem_Icc.mp (hR h)).1)
    rw [collapseModBlocks_cons]; split_ifs with ham
    · cases hres : collapseModBlocks m (b :: t) with
      | nil => exact absurd hres (collapseModBlocks_ne_nil (List.cons_ne_nil b t))
      | cons u us =>
        have hu_pos := collapseModBlocks_pos (by omega) htail_pos u (hres ▸ List.mem_cons_self)
        rw [List.map_cons, List.flatten_cons, modularDiagramRow_add_left (by omega) hu_pos,
          List.cons_append, ham]
        congr 1; simpa [hres] using ih
    · have haIcc := Finset.mem_Icc.mp
        (hR ((Finset.mem_insert.mp (hl a List.mem_cons_self)).resolve_left ham))
      rw [List.map_cons, List.flatten_cons, modularDiagramRow_lt haIcc.1 (by omega),
        List.singleton_append, ih]

/-- Explicit bijection proving Lemma  (`draft.tex:458-501`) via
`m`-modular diagram rotation `(modularDiagram m c).flatten` and inverse `collapseModBlocks m`. -/
def congruenceEquiv {n m : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (R : Finset ℕ)
    (hR : R ⊆ Finset.Icc 1 (m - 1)) :
    compModSet n m R ≃ compPartsInLastIn n m R where
  toFun c :=
    ⟨⟨(modularDiagram m c.1).flatten, fun hy ↦ modularDiagram_flatten_pos (by omega) c.1 _ hy,
        modularDiagram_flatten_sum c.1⟩,
      mem_compPartsInLastIn.mpr
        ⟨modularDiagram_flatten_insert hm hR c.2, modularDiagram_flatten_last hn hm hR c.2⟩⟩
  invFun d :=
    ⟨⟨collapseModBlocks m d.1.blocks,
        fun hx ↦ collapseModBlocks_pos (by omega) (fun _ hy ↦ d.1.blocks_pos hy) _ hx,
        by rw [collapseModBlocks_sum, d.1.blocks_sum]⟩,
      mem_compModSet.mpr (let hd := mem_compPartsInLastIn.mp d.2
        collapseModBlocks_mem_mod hR hd.1 hd.2)⟩
  left_inv c := by
    apply Subtype.ext; ext1; change collapseModBlocks m (modularDiagram m c.1).flatten = c.1.blocks
    rw [modularDiagram_def]
    exact collapseModBlocks_modularDiagram_flatten hm hR (fun _ hx ↦ c.1.blocks_pos hx)
      (mem_compModSet.mp c.2)
  right_inv d := by
    apply Subtype.ext; ext1; change (modularDiagram m _).flatten = d.1.blocks
    rw [modularDiagram_def]; have hd := mem_compPartsInLastIn.mp d.2
    exact modularDiagram_collapseModBlocks hm hR hd.1 hd.2

@[simp]
theorem congruenceEquiv_apply_blocks {n m : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (R : Finset ℕ)
    (hR : R ⊆ Finset.Icc 1 (m - 1)) (c : compModSet n m R) :
    (congruenceEquiv hm hn R hR c).1.blocks = (modularDiagram m c.1).flatten := by rfl

@[simp]
theorem congruenceEquiv_symm_apply_blocks {n m : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (R : Finset ℕ)
    (hR : R ⊆ Finset.Icc 1 (m - 1)) (d : compPartsInLastIn n m R) :
    ((congruenceEquiv hm hn R hR).symm d).1.blocks = collapseModBlocks m d.1.blocks := by rfl

/-- **Lemma (, `draft.tex:458-464`)**: for `2 ≤ m`, `1 ≤ n`, and
`R ⊆ {1, ..., m - 1}`, the number of compositions of `n` with parts `≡ R [MOD m]` equals the
number of compositions of `n` with parts in `R ∪ {m}` and last part in `R`. -/
theorem congruence_lemma (m n : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n) (R : Finset ℕ)
    (hR : R ⊆ Finset.Icc 1 (m - 1)) :
    (compModSet n m R).card = (compPartsInLastIn n m R).card := by
  rw [← Fintype.card_coe, ← Fintype.card_coe]; exact Fintype.card_congr (congruenceEquiv hm hn R hR)

/-- Figure 5 witness (`draft.tex:503-534`): at `m = 4`, `R = {1, 3}`, `n = 27`,
`congruenceEquiv` maps `(7, 9, 1, 7, 3)` to `(4, 3, 4, 4, 1, 1, 4, 3, 3)` and back. -/
theorem congruence_figure5_witness :
    let c₀ : Composition 27 := ⟨[7, 9, 1, 7, 3], by decide, by decide⟩
    let d₀ : Composition 27 := ⟨[4, 3, 4, 4, 1, 1, 4, 3, 3], by decide, by decide⟩
    ∃ (hc : c₀ ∈ compModSet 27 4 {1, 3}) (hd : d₀ ∈ compPartsInLastIn 27 4 {1, 3}),
      (congruenceEquiv (by decide) (by decide) {1, 3} (by decide) ⟨c₀, hc⟩).1 = d₀ ∧
      ((congruenceEquiv (by decide) (by decide) {1, 3} (by decide)).symm ⟨d₀, hd⟩).1 = c₀ ∧
      0 < (compModSet 27 4 {1, 3}).card ∧
      (compModSet 27 4 {1, 3}).card = (compPartsInLastIn 27 4 {1, 3}).card := by
  let c₀ : Composition 27 := ⟨[7, 9, 1, 7, 3], by decide, by decide⟩
  let d₀ : Composition 27 := ⟨[4, 3, 4, 4, 1, 1, 4, 3, 3], by decide, by decide⟩
  have hc : c₀ ∈ compModSet 27 4 {1, 3} := by rw [mem_compModSet]; decide
  have hd : d₀ ∈ compPartsInLastIn 27 4 {1, 3} := by
    rw [mem_compPartsInLastIn]; refine ⟨by decide, by decide, by decide⟩
  have hcb : c₀.blocks = [7, 9, 1, 7, 3] := rfl
  have hdb : d₀.blocks = [4, 3, 4, 4, 1, 1, 4, 3, 3] := rfl
  refine ⟨hc, hd, ?_, ?_, Finset.card_pos.mpr ⟨c₀, hc⟩,
    congruence_lemma 4 27 (by omega) (by omega) {1, 3} (by decide)⟩
  · ext1; rw [congruenceEquiv_apply_blocks, modularDiagram_def, hcb, hdb]
    simp only [List.map_cons, List.map_nil, modularDiagramRow_def]; decide
  · ext1; rw [congruenceEquiv_symm_apply_blocks, collapseModBlocks_def, hcb, hdb]; decide

/-- Sharpness of `1 ≤ n` in `congruence_lemma`: at `n = 0`, `m = 4`, `R = {1, 3}`,
`compModSet 0 4 {1, 3}` has cardinality `1` while `compPartsInLastIn 0 4 {1, 3}` is empty. -/
theorem congruence_lemma_sharpness_zero :
    (compModSet 0 4 {1, 3}).card = 1 ∧ (compPartsInLastIn 0 4 {1, 3}).card = 0 ∧
      (compModSet 0 4 {1, 3}).card ≠ (compPartsInLastIn 0 4 {1, 3}).card := by
  have h1 : compModSet 0 4 {1, 3} = Finset.univ := by ext c; simp [c.blocks_eq_nil.mpr rfl]
  have h2 : compPartsInLastIn 0 4 {1, 3} = ∅ := by ext c; simp [c.blocks_eq_nil.mpr rfl]
  rw [h1, h2, Finset.card_univ, composition_card, Finset.card_empty]; norm_num

end Papers.arxiv_2302_00645
