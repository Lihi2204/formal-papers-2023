module
/-
Source paper attribution (adapted work):
Authors: Peter J. Cameron, Aparna Lakshmanan S., and Midhuna V. Ajith.
Title: "Hypergraphs defined on algebraic structures", arXiv:2303.00546 (v1),
https://arxiv.org/abs/2303.00546v1
Copyright (c) 2023 Peter J. Cameron, Aparna Lakshmanan S., and Midhuna V. Ajith.
Source paper licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Provided without warranties; see Section 5 (Disclaimer of Warranties and Limitation of Liability)
of CC BY 4.0.
Modifications: This Lean 4 module is an AI-generated formalization adapted from the source
preprint. No endorsement by the original authors or licensors is implied.
-/

public import Papers.arxiv_2303_00546.Basic

/-!
# Connectedness and Connected Components of Power Hypergraphs

This module formalizes Section 4.2 ("Connectedness of $\mathrm{Pow}_H(G)$") of Cameron, Lakshmanan,
and Ajith (`arXiv:2303.00546v1`), characterizing path reachability, connected components, and
connectedness for power hypergraphs of finite semigroups and arbitrary groups inside
`namespace Papers.arxiv_2303_00546`:

1. **Idempotent positive powers and the equal-power relation $\rho$**: in any finite semigroup `S`,
   every element `a : S` has a unique idempotent positive power
   (`Papers.arxiv_2303_00546.existsUnique_isIdempotentElem_ppow`,
   `Papers.arxiv_2303_00546.idempotentPower`). For any semigroup `S`,
   `Papers.arxiv_2303_00546.SamePowerRel a b` (`a^m = b^m` for some `m : ℕ+`) is an equivalence
   relation (`Papers.arxiv_2303_00546.equivalence_samePowerRel`), and on finite semigroups it
   holds if and only if `a` and `b` admit positive powers equal to a common idempotent
   (`Papers.arxiv_2303_00546.samePowerRel_iff_exists_isIdempotentElem`).
2. **Path reachability in $\mathrm{Pow}_H(S)$**: for a finite semigroup `S`, vertex reachability in
   `Papers.arxiv_2303_00546.powerHypergraph S`, existence of a Berge path
   (`Hypergraph.Walk.IsPath`), and (for `a ≠ b`) existence of a Dharmarajan–Kannan vertex-simple
   path (`Papers.arxiv_2303_00546.IsVertexPath`) are all unconditionally equivalent to
   `Papers.arxiv_2303_00546.SamePowerRel a b`.
3. **Connected components of $\mathrm{Pow}_H(S)$**: defines
   `Papers.arxiv_2303_00546.idempotentComponent e` as `{a : S | SamePowerRel a e}`, identifies it
   for idempotent `e` (without finiteness) with `{a : S | ∃ m : ℕ+, Semigroup.ppow a m = e}` and
   `(Papers.arxiv_2303_00546.powerHypergraph S).componentOf e`, proves the three structural
   observations on idempotent adjacency and disjointness, and establishes the component
   decomposition `Papers.arxiv_2303_00546.powerHypergraph_components_eq` together with the
   canonical bijection `Papers.arxiv_2303_00546.idempotentEquivPowerHypergraphComponents`.
4. **Connectedness criteria for finite semigroups, finite groups, and periodic groups**: proves
   `(Papers.arxiv_2303_00546.powerHypergraph S).IsConnected ↔ ∃! e : S, IsIdempotentElem e` for
   finite semigroups (without any nonemptiness assumption), connectedness of
   `Papers.arxiv_2303_00546.powerHypergraph G` for finite groups, and
   `(Papers.arxiv_2303_00546.powerHypergraph G).IsConnected ↔ IsMulTorsion G` for arbitrary
   groups, complemented by concrete disconnectedness witnesses on `(ZMod 6, *)` and
   `Multiplicative ℤ`.

## Main declarations

- `Papers.arxiv_2303_00546.isIdempotentElem_eq_of_ppow_eq`,
  `Papers.arxiv_2303_00546.existsUnique_isIdempotentElem_ppow`,
  `Papers.arxiv_2303_00546.idempotentPower`
- `Papers.arxiv_2303_00546.SamePowerRel`, `Papers.arxiv_2303_00546.samePowerRel_refl`,
  `Papers.arxiv_2303_00546.SamePowerRel.symm`, `Papers.arxiv_2303_00546.SamePowerRel.trans`,
  `Papers.arxiv_2303_00546.equivalence_samePowerRel`,
  `Papers.arxiv_2303_00546.samePowerRel_iff_exists_isIdempotentElem`
- `Papers.arxiv_2303_00546.powerHypergraph_vertReachable_iff_samePowerRel`,
  `Papers.arxiv_2303_00546.exists_isVertexPath_powerHypergraph_iff_samePowerRel`,
  `Papers.arxiv_2303_00546.exists_isPath_powerHypergraph_iff_samePowerRel`
- `Papers.arxiv_2303_00546.idempotentComponent`,
  `Papers.arxiv_2303_00546.idempotentComponent_eq_setOf_exists_ppow`,
  `Papers.arxiv_2303_00546.existsUnique_isIdempotentElem_eq_or_adj`,
  `Papers.arxiv_2303_00546.existsUnique_isIdempotentElem_adj`,
  `Papers.arxiv_2303_00546.not_vertReachable_of_isIdempotentElem_of_ne`,
  `Papers.arxiv_2303_00546.powerHypergraph_componentOf_eq_idempotentComponent`,
  `Papers.arxiv_2303_00546.isIdempotentElem_mem_idempotentComponent_iff`,
  `Papers.arxiv_2303_00546.powerHypergraph_adj_of_mem_idempotentComponent`,
  `Papers.arxiv_2303_00546.powerHypergraph_components_eq`,
  `Papers.arxiv_2303_00546.idempotentEquivPowerHypergraphComponents`,
  `Papers.arxiv_2303_00546.powerHypergraph_componentCount_eq_ncard_isIdempotentElem`
- `Papers.arxiv_2303_00546.powerHypergraph_isConnected_iff_existsUnique_isIdempotentElem`,
  `Papers.arxiv_2303_00546.powerHypergraph_isConnected_of_finite`,
  `Papers.arxiv_2303_00546.powerHypergraph_isConnected_iff_isMulTorsion`
- `Papers.arxiv_2303_00546.powerHypergraph_zmod_six_componentCount`,
  `Papers.arxiv_2303_00546.not_isConnected_powerHypergraph_zmod_six`,
  `Papers.arxiv_2303_00546.not_isConnected_powerHypergraph_multiplicative_int`

## Source correspondence

- `Hypergraphs.tex`:
  - Section 4.2,  (lines 346–351):
    `Papers.arxiv_2303_00546.isIdempotentElem_eq_of_ppow_eq`,
    `Papers.arxiv_2303_00546.existsUnique_isIdempotentElem_ppow`,
    `Papers.arxiv_2303_00546.SamePowerRel`.
  - Section 4.2, first theorem (lines 353–356):
    `Papers.arxiv_2303_00546.samePowerRel_iff_exists_isIdempotentElem`,
    `Papers.arxiv_2303_00546.equivalence_samePowerRel`.
  - Section 4.2, second theorem (lines 357–360):
    `Papers.arxiv_2303_00546.powerHypergraph_vertReachable_iff_samePowerRel`,
    `Papers.arxiv_2303_00546.exists_isVertexPath_powerHypergraph_iff_samePowerRel`,
    `Papers.arxiv_2303_00546.exists_isPath_powerHypergraph_iff_samePowerRel`.
  - Section 4.2, third theorem and proof observations (lines 361–376):
    `Papers.arxiv_2303_00546.idempotentComponent`,
    `Papers.arxiv_2303_00546.idempotentComponent_eq_setOf_exists_ppow`,
    `Papers.arxiv_2303_00546.existsUnique_isIdempotentElem_eq_or_adj`,
    `Papers.arxiv_2303_00546.not_vertReachable_of_isIdempotentElem_of_ne`,
    `Papers.arxiv_2303_00546.powerHypergraph_componentOf_eq_idempotentComponent`,
    `Papers.arxiv_2303_00546.isIdempotentElem_mem_idempotentComponent_iff`,
    `Papers.arxiv_2303_00546.powerHypergraph_adj_of_mem_idempotentComponent`,
    `Papers.arxiv_2303_00546.powerHypergraph_components_eq`,
    `Papers.arxiv_2303_00546.idempotentEquivPowerHypergraphComponents`.
  - Section 4.2, corollaries and periodic group theorem (lines 380–390):
    `Papers.arxiv_2303_00546.powerHypergraph_isConnected_iff_existsUnique_isIdempotentElem`,
    `Papers.arxiv_2303_00546.powerHypergraph_isConnected_of_finite`,
    `Papers.arxiv_2303_00546.powerHypergraph_isConnected_iff_isMulTorsion`.

## Formalization Notes

- Section 4.2, second theorem (lines 357–360): the source statement includes the typographic
  repetition `"such that a ρ b"` before `"then a and b are connected by a path in the hypergraph
  Pow_H(S) if and only if a ρ b"`. The formalization proves the unconditional equivalence without
  assuming `SamePowerRel a b`
  (`Papers.arxiv_2303_00546.powerHypergraph_vertReachable_iff_samePowerRel`,
  `Papers.arxiv_2303_00546.exists_isVertexPath_powerHypergraph_iff_samePowerRel`,
  `Papers.arxiv_2303_00546.exists_isPath_powerHypergraph_iff_samePowerRel`).
- Section 4.2, third theorem and proof (lines 362–375): the displayed equation equates the family
  `{C_e | e ∈ E(S)}` of components with the individual component sets
  `{a ∈ S | a ρ e} = {a ∈ S | a^m = e}`, and the first proof bullet states that every vertex is
  adjacent to a unique idempotent (treating an idempotent vertex `e` itself via equality or
  hyperedge self-incidence). We separate the individual component identity
  `Papers.arxiv_2303_00546.idempotentComponent_eq_setOf_exists_ppow` from the component-set
  characterization `Papers.arxiv_2303_00546.powerHypergraph_components_eq` and provide both
  `Papers.arxiv_2303_00546.existsUnique_isIdempotentElem_eq_or_adj` and
  `Papers.arxiv_2303_00546.existsUnique_isIdempotentElem_adj`.
-/

@[expose] public section

namespace Papers.arxiv_2303_00546

open scoped Hypergraph

/-! ### 1. Idempotent Positive Powers and the Equal-Power Relation $\rho$ -/

section SamePowerRel

variable {S : Type*} [Semigroup S]

/-- If `a^m = e` and `a^n = f` for idempotents `e, f : S` and `m, n : ℕ+`, then `e = f`. -/
theorem isIdempotentElem_eq_of_ppow_eq {a e f : S} {m n : ℕ+}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hm : Semigroup.ppow a m = e) (hn : Semigroup.ppow a n = f) : e = f :=
  Semigroup.isIdempotentElem_eq_of_mem_closure_singleton
    (Semigroup.mem_closure_singleton_iff_exists_ppow.mpr ⟨m, hm⟩) he
    (Semigroup.mem_closure_singleton_iff_exists_ppow.mpr ⟨n, hn⟩) hf

/-- The binary relation $\rho$ on a semigroup `S`: `SamePowerRel a b` holds if and only if
`a^m = b^m` for some positive integer exponent `m : ℕ+`. -/
def SamePowerRel (a b : S) : Prop :=
  ∃ m : ℕ+, Semigroup.ppow a m = Semigroup.ppow b m

lemma samePowerRel_def (a b : S) :
    SamePowerRel a b ↔ ∃ m : ℕ+, Semigroup.ppow a m = Semigroup.ppow b m := Iff.rfl

@[simp, grind =]
theorem samePowerRel_iff {a b : S} :
    SamePowerRel a b ↔ ∃ m : ℕ+, Semigroup.ppow a m = Semigroup.ppow b m := Iff.rfl

/-- Every element of a semigroup satisfies `SamePowerRel a a` via exponent `1`. -/
@[refl]
theorem samePowerRel_refl (a : S) : SamePowerRel a a :=
  ⟨1, rfl⟩

/-- `Papers.arxiv_2303_00546.SamePowerRel` is symmetric. -/
@[symm]
theorem SamePowerRel.symm {a b : S} (h : SamePowerRel a b) : SamePowerRel b a :=
  let ⟨m, hm⟩ := h
  ⟨m, hm.symm⟩

/-- Symmetry equivalence for `Papers.arxiv_2303_00546.SamePowerRel`. -/
theorem samePowerRel_comm {a b : S} : SamePowerRel a b ↔ SamePowerRel b a :=
  ⟨SamePowerRel.symm, SamePowerRel.symm⟩

/-- `Papers.arxiv_2303_00546.SamePowerRel` is transitive on every semigroup: if `a^m = b^m` and
`b^n = c^n`, then `a^(m * n) = c^(m * n)`. -/
@[trans]
theorem SamePowerRel.trans {a b c : S} (hab : SamePowerRel a b) (hbc : SamePowerRel b c) :
    SamePowerRel a c := by
  obtain ⟨m, hm⟩ := hab
  obtain ⟨n, hn⟩ := hbc
  refine ⟨m * n, ?_⟩
  calc Semigroup.ppow a (m * n)
      = Semigroup.ppow (Semigroup.ppow a m) n := Semigroup.ppow_mul a m n
    _ = Semigroup.ppow b (m * n) := by rw [hm, ← Semigroup.ppow_mul]
    _ = Semigroup.ppow (Semigroup.ppow b n) m := by rw [mul_comm m n, Semigroup.ppow_mul]
    _ = Semigroup.ppow c (m * n) := by rw [hn, ← Semigroup.ppow_mul, mul_comm n m]

/-- `Papers.arxiv_2303_00546.SamePowerRel` is an equivalence relation on any semigroup `S`. -/
theorem equivalence_samePowerRel : Equivalence (SamePowerRel (S := S)) where
  refl := samePowerRel_refl
  symm := SamePowerRel.symm
  trans := SamePowerRel.trans

variable (S) in
/-- The `Setoid` on a semigroup `S` induced by `Papers.arxiv_2303_00546.SamePowerRel`. -/
def samePowerRelSetoid : Setoid S where
  r := SamePowerRel
  iseqv := equivalence_samePowerRel

end SamePowerRel

/-! ### 2. Unique Idempotent Powers and Characterization of `SamePowerRel` -/

section FiniteIdempotentPower

variable {S : Type*} [Semigroup S] [Finite S]

/-- In a finite semigroup `S`, every element `a : S` has a unique idempotent positive power. -/
theorem existsUnique_isIdempotentElem_ppow (a : S) :
    ∃! e : S, IsIdempotentElem e ∧ ∃ m : ℕ+, Semigroup.ppow a m = e := by
  obtain ⟨e, ⟨he_mem, he_idem⟩, huniq⟩ :=
    Semigroup.existsUnique_isIdempotentElem_mem_closure_singleton (x := a)
      (Semigroup.IsPeriodic.of_finite S a)
  exact ⟨e, ⟨he_idem, Semigroup.mem_closure_singleton_iff_exists_ppow.mp he_mem⟩,
    fun y ⟨hy_idem, hy⟩ ↦
      huniq y ⟨Semigroup.mem_closure_singleton_iff_exists_ppow.mpr hy, hy_idem⟩⟩

/-- The unique idempotent positive power of an element `a` in a finite semigroup `S`. -/
noncomputable def idempotentPower (a : S) : S :=
  (existsUnique_isIdempotentElem_ppow a).choose

/-- `Papers.arxiv_2303_00546.idempotentPower a` is idempotent and equals a positive power of `a`.
-/
theorem idempotentPower_spec (a : S) :
    IsIdempotentElem (idempotentPower a) ∧
      ∃ m : ℕ+, Semigroup.ppow a m = idempotentPower a :=
  (existsUnique_isIdempotentElem_ppow a).choose_spec.1

/-- `Papers.arxiv_2303_00546.idempotentPower a` is an idempotent element of `S`. -/
theorem idempotentPower_isIdempotentElem (a : S) : IsIdempotentElem (idempotentPower a) :=
  (idempotentPower_spec a).1

/-- Every element `a` of a finite semigroup `S` has a positive power equal to
`Papers.arxiv_2303_00546.idempotentPower a`. -/
theorem exists_ppow_eq_idempotentPower (a : S) :
    ∃ m : ℕ+, Semigroup.ppow a m = idempotentPower a :=
  (idempotentPower_spec a).2

/-- Any idempotent positive power of `a` equals `Papers.arxiv_2303_00546.idempotentPower a`. -/
theorem eq_idempotentPower_of_ppow_eq {a e : S} {m : ℕ+} (he : IsIdempotentElem e)
    (hm : Semigroup.ppow a m = e) : e = idempotentPower a :=
  (existsUnique_isIdempotentElem_ppow a).choose_spec.2 e ⟨he, m, hm⟩

/-- If `e : S` is idempotent, its unique idempotent positive power is `e` itself. -/
@[simp]
theorem idempotentPower_of_isIdempotentElem {e : S} (he : IsIdempotentElem e) :
    idempotentPower e = e :=
  (eq_idempotentPower_of_ppow_eq he (Semigroup.ppow_one e)).symm

/-- **Idempotent Characterization of $\rho$**: in a finite semigroup `S`, two elements `a, b : S`
satisfy `SamePowerRel a b` if and only if `a^{m₁} = e` and `b^{m₂} = e` for some positive integers
`m₁, m₂ : ℕ+` and some idempotent `e : S`. -/
theorem samePowerRel_iff_exists_isIdempotentElem {a b : S} :
    SamePowerRel a b ↔
      ∃ (m₁ m₂ : ℕ+) (e : S),
        IsIdempotentElem e ∧ Semigroup.ppow a m₁ = e ∧ Semigroup.ppow b m₂ = e := by
  refine ⟨?_, ?_⟩
  · rintro ⟨m, hm⟩
    obtain ⟨k, hk⟩ := exists_ppow_eq_idempotentPower (Semigroup.ppow a m)
    refine ⟨m * k, m * k, idempotentPower (Semigroup.ppow a m),
      idempotentPower_isIdempotentElem _, ?_, ?_⟩
    · rw [Semigroup.ppow_mul, hk]
    · rw [Semigroup.ppow_mul, ← hm, hk]
  · rintro ⟨m₁, m₂, e, he, hm₁, hm₂⟩
    refine ⟨m₁ * m₂, ?_⟩
    calc Semigroup.ppow a (m₁ * m₂)
        = Semigroup.ppow (Semigroup.ppow a m₁) m₂ := Semigroup.ppow_mul a m₁ m₂
      _ = e := by rw [hm₁, Semigroup.IsIdempotentElem.ppow_eq he]
      _ = Semigroup.ppow (Semigroup.ppow b m₂) m₁ := by
        rw [hm₂, Semigroup.IsIdempotentElem.ppow_eq he]
      _ = Semigroup.ppow b (m₁ * m₂) := by rw [← Semigroup.ppow_mul, mul_comm]

/-- In a finite semigroup `S`, `SamePowerRel a b` holds if and only if
`idempotentPower a = idempotentPower b`. -/
theorem samePowerRel_iff_idempotentPower_eq {a b : S} :
    SamePowerRel a b ↔ idempotentPower a = idempotentPower b := by
  rw [samePowerRel_iff_exists_isIdempotentElem]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨m₁, m₂, e, he, hm₁, hm₂⟩
    exact (eq_idempotentPower_of_ppow_eq he hm₁).symm.trans (eq_idempotentPower_of_ppow_eq he hm₂)
  · obtain ⟨m₁, hm₁⟩ := exists_ppow_eq_idempotentPower a
    obtain ⟨m₂, hm₂⟩ := exists_ppow_eq_idempotentPower b
    exact ⟨m₁, m₂, idempotentPower a, idempotentPower_isIdempotentElem a, hm₁, hm₂.trans h.symm⟩

/-- In a finite semigroup `S`, power-comparable elements satisfy `SamePowerRel`. -/
theorem SamePowerRel.of_isPowerComparable {a b : S} (h : IsPowerComparable a b) :
    SamePowerRel a b := by
  rw [isPowerComparable_iff] at h
  rcases h with ⟨m, rfl⟩ | ⟨n, rfl⟩
  · obtain ⟨k, hk⟩ := exists_ppow_eq_idempotentPower (Semigroup.ppow a m)
    exact samePowerRel_iff_exists_isIdempotentElem.mpr
      ⟨m * k, k, idempotentPower (Semigroup.ppow a m), idempotentPower_isIdempotentElem _,
        (Semigroup.ppow_mul a m k).trans hk, hk⟩
  · obtain ⟨k, hk⟩ := exists_ppow_eq_idempotentPower (Semigroup.ppow b n)
    exact samePowerRel_iff_exists_isIdempotentElem.mpr
      ⟨k, n * k, idempotentPower (Semigroup.ppow b n), idempotentPower_isIdempotentElem _,
        hk, (Semigroup.ppow_mul b n k).trans hk⟩

end FiniteIdempotentPower

/-! ### 3. Idempotent Components and Unconditional Idempotent Reachability -/

section IdempotentComponent

variable {S : Type*} [Semigroup S]

/-- Every vertex `a : S` is self-adjacent in `Papers.arxiv_2303_00546.powerHypergraph S` (since
`a` belongs to at least one maximal pairwise power-comparable subset of `S`). -/
theorem powerHypergraph_adj_self (a : S) : (powerHypergraph S).Adj a a := by
  rw [powerHypergraph_eq_cliqueHypergraph]
  obtain ⟨c, hc, hac⟩ := exists_mem_cliqueHypergraph_of_vertex (semigroupPowerGraph S) a
  exact ⟨c, hc, hac, hac⟩

/-- For any idempotent `e : S` (without requiring finiteness of `S`), a vertex `a : S` is adjacent
to `e` in `Papers.arxiv_2303_00546.powerHypergraph S` if and only if `a^m = e` for some `m : ℕ+`.
-/
theorem powerHypergraph_adj_iff_exists_ppow_of_isIdempotentElem {a e : S}
    (he : IsIdempotentElem e) :
    (powerHypergraph S).Adj a e ↔ ∃ m : ℕ+, Semigroup.ppow a m = e := by
  by_cases hae : a = e
  · subst hae
    exact ⟨fun _ ↦ ⟨1, Semigroup.ppow_one a⟩, fun _ ↦ powerHypergraph_adj_self a⟩
  · rw [powerHypergraph_adj_iff hae, semigroupPowerGraph_adj, isPowerComparable_iff]
    refine ⟨?_, fun h ↦ ⟨hae, Or.inl h⟩⟩
    rintro ⟨-, h | ⟨n, hn⟩⟩
    · exact h
    · exact (hae ((Semigroup.IsIdempotentElem.ppow_eq he n).symm.trans hn).symm).elim

/-- If `a^m = b` for some `m : ℕ+`, then `a` and `b` are mutually reachable in
`Papers.arxiv_2303_00546.powerHypergraph S`. -/
theorem powerHypergraph_vertReachable_of_ppow_eq {a b : S} {m : ℕ+}
    (hm : Semigroup.ppow a m = b) : (powerHypergraph S).VertReachable a b := by
  by_cases hab : a = b
  · subst hab
    exact Hypergraph.VertReachable.refl (Set.mem_univ a)
  · exact Hypergraph.VertReachable.of_adj
      ((powerHypergraph_adj_iff hab).mpr ⟨hab, isPowerComparable_iff.mpr (Or.inl ⟨m, hm⟩)⟩)

/-- For any idempotent `e : S` in an arbitrary semigroup `S`, a vertex `a : S` is reachable from `e`
in `Papers.arxiv_2303_00546.powerHypergraph S` if and only if `a^m = e` for some `m : ℕ+`. -/
theorem powerHypergraph_vertReachable_iff_exists_ppow_of_isIdempotentElem {e a : S}
    (he : IsIdempotentElem e) :
    (powerHypergraph S).VertReachable e a ↔ ∃ m : ℕ+, Semigroup.ppow a m = e := by
  refine ⟨?_, fun ⟨m, hm⟩ ↦ (powerHypergraph_vertReachable_of_ppow_eq hm).symm⟩
  rw [Hypergraph.vertReachable_def]
  rintro ⟨-, -, hrel⟩
  induction hrel with
  | refl => exact ⟨1, Semigroup.ppow_one e⟩
  | @tail x y _ hadj ih =>
    obtain ⟨m, hm⟩ := ih
    by_cases hxy : x = y
    · exact hxy ▸ ⟨m, hm⟩
    · have hcomp := (semigroupPowerGraph_adj.mp ((powerHypergraph_adj_iff hxy).mp hadj)).2
      rw [isPowerComparable_iff] at hcomp
      rcases hcomp with ⟨k, rfl⟩ | ⟨k, hky⟩
      · refine ⟨m, ?_⟩
        rw [← Semigroup.ppow_mul, mul_comm, Semigroup.ppow_mul, hm,
          Semigroup.IsIdempotentElem.ppow_eq he]
      · refine ⟨k * m, ?_⟩
        rw [Semigroup.ppow_mul, hky, hm]

/-- The $\rho$-class `C_e = {a : S | SamePowerRel a e}` associated with an element `e : S`. -/
def idempotentComponent (e : S) : Set S :=
  {a : S | SamePowerRel a e}

lemma idempotentComponent_def (e : S) :
    idempotentComponent e = {a : S | SamePowerRel a e} := rfl

@[simp, grind =]
theorem mem_idempotentComponent_iff {e a : S} :
    a ∈ idempotentComponent e ↔ SamePowerRel a e := Iff.rfl

/-- Every element `e : S` belongs to `Papers.arxiv_2303_00546.idempotentComponent e`. -/
theorem self_mem_idempotentComponent (e : S) : e ∈ idempotentComponent e :=
  samePowerRel_refl e

/-- For any idempotent `e : S` (without requiring finiteness of `S`), `idempotentComponent e`
equals `{a : S | ∃ m : ℕ+, Semigroup.ppow a m = e}`. -/
theorem idempotentComponent_eq_setOf_exists_ppow {e : S} (he : IsIdempotentElem e) :
    idempotentComponent e = {a : S | ∃ m : ℕ+, Semigroup.ppow a m = e} := by
  ext a
  simp only [mem_idempotentComponent_iff, samePowerRel_iff, Set.mem_ofPred_eq,
    Semigroup.IsIdempotentElem.ppow_eq he]

/-- Membership in `idempotentComponent e` for an idempotent `e : S` holds iff some positive power
equals `e`. -/
theorem mem_idempotentComponent_iff_exists_ppow {e a : S} (he : IsIdempotentElem e) :
    a ∈ idempotentComponent e ↔ ∃ m : ℕ+, Semigroup.ppow a m = e := by
  rw [idempotentComponent_eq_setOf_exists_ppow he, Set.mem_ofPred_eq]

/-- No two distinct idempotents of a semigroup `S` are mutually reachable in
`Papers.arxiv_2303_00546.powerHypergraph S`. -/
theorem not_vertReachable_of_isIdempotentElem_of_ne {e f : S}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) (hne : e ≠ f) :
    ¬ (powerHypergraph S).VertReachable e f := by
  rw [powerHypergraph_vertReachable_iff_exists_ppow_of_isIdempotentElem he]
  rintro ⟨m, hm⟩
  exact hne ((Semigroup.IsIdempotentElem.ppow_eq hf m).symm.trans hm).symm

/-- No two distinct idempotents of a semigroup `S` are joined by a Dharmarajan–Kannan vertex-simple
path in `Papers.arxiv_2303_00546.powerHypergraph S`. -/
theorem not_exists_isVertexPath_of_isIdempotentElem_of_ne {e f : S}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) (hne : e ≠ f) :
    ¬ ∃ w : (powerHypergraph S).Walk e f, IsVertexPath w := by
  rintro ⟨w, -⟩
  exact not_vertReachable_of_isIdempotentElem_of_ne he hf hne
    (Hypergraph.vertReachable_iff_exists_walk.mpr ⟨w⟩)

/-- For any idempotent `e : S`, the connected component of `e` in
`Papers.arxiv_2303_00546.powerHypergraph S` coincides with
`Papers.arxiv_2303_00546.idempotentComponent e`. -/
theorem powerHypergraph_componentOf_eq_idempotentComponent {e : S} (he : IsIdempotentElem e) :
    (powerHypergraph S).componentOf e = idempotentComponent e := by
  ext a
  rw [Hypergraph.mem_componentOf_iff,
    powerHypergraph_vertReachable_iff_exists_ppow_of_isIdempotentElem he,
    mem_idempotentComponent_iff_exists_ppow he]

/-- For an idempotent `e : S`, `e` is the unique idempotent element in
`Papers.arxiv_2303_00546.idempotentComponent e`. -/
theorem isIdempotentElem_mem_idempotentComponent_iff {e a : S} (he : IsIdempotentElem e)
    (ha : a ∈ idempotentComponent e) : IsIdempotentElem a ↔ a = e := by
  refine ⟨fun ha_idem ↦ ?_, fun h ↦ h ▸ he⟩
  obtain ⟨m, hm⟩ := (mem_idempotentComponent_iff_exists_ppow he).mp ha
  exact (Semigroup.IsIdempotentElem.ppow_eq ha_idem m).symm.trans hm

/-- Every element `a ∈ idempotentComponent e` distinct from an idempotent `e : S` is adjacent to `e`
in `Papers.arxiv_2303_00546.powerHypergraph S`. -/
theorem powerHypergraph_adj_of_mem_idempotentComponent {e a : S} (he : IsIdempotentElem e)
    (ha : a ∈ idempotentComponent e) (hne : a ≠ e) : (powerHypergraph S).Adj a e :=
  (powerHypergraph_adj_iff hne).mpr
    ⟨hne, isPowerComparable_iff.mpr (Or.inl ((mem_idempotentComponent_iff_exists_ppow he).mp ha))⟩

end IdempotentComponent

/-! ### 4. Path Reachability and Component Decomposition on Finite Semigroups -/

section FinitePowerComponents

variable {S : Type*} [Semigroup S] [Finite S]

/-- **Path Reachability Criterion in $\mathrm{Pow}_H(S)$**: in a finite semigroup `S`, two vertices
`a, b : S` are mutually reachable in `Papers.arxiv_2303_00546.powerHypergraph S` if and only if
`SamePowerRel a b`. -/
theorem powerHypergraph_vertReachable_iff_samePowerRel {a b : S} :
    (powerHypergraph S).VertReachable a b ↔ SamePowerRel a b := by
  refine ⟨?_, ?_⟩
  · rw [Hypergraph.vertReachable_def]
    rintro ⟨-, -, hrel⟩
    induction hrel with
    | refl => exact samePowerRel_refl a
    | @tail x y _ hadj ih =>
      by_cases hxy : x = y
      · exact hxy ▸ ih
      · exact ih.trans (SamePowerRel.of_isPowerComparable
          (semigroupPowerGraph_adj.mp ((powerHypergraph_adj_iff hxy).mp hadj)).2)
  · rw [samePowerRel_iff_exists_isIdempotentElem]
    rintro ⟨m₁, m₂, e, -, hm₁, hm₂⟩
    exact (powerHypergraph_vertReachable_of_ppow_eq hm₁).trans
      (powerHypergraph_vertReachable_of_ppow_eq hm₂).symm

/-- **Berge Path Criterion in $\mathrm{Pow}_H(S)$**: in a finite semigroup `S`, two vertices
`a, b : S` are joined by a Berge path (`Hypergraph.Walk.IsPath`) in
`Papers.arxiv_2303_00546.powerHypergraph S` if and only if `SamePowerRel a b`. -/
theorem exists_isPath_powerHypergraph_iff_samePowerRel {a b : S} :
    (∃ w : (powerHypergraph S).Walk a b, w.IsPath) ↔ SamePowerRel a b :=
  Hypergraph.vertReachable_iff_exists_isPath.symm.trans
    powerHypergraph_vertReachable_iff_samePowerRel

/-- **Vertex-Simple Path Criterion in $\mathrm{Pow}_H(S)$**: in a finite semigroup `S`, two distinct
vertices `a ≠ b` are joined by a Dharmarajan–Kannan vertex-simple path
(`Papers.arxiv_2303_00546.IsVertexPath`) in `Papers.arxiv_2303_00546.powerHypergraph S` if and
only if `SamePowerRel a b`. -/
theorem exists_isVertexPath_powerHypergraph_iff_samePowerRel {a b : S} (hab : a ≠ b) :
    (∃ w : (powerHypergraph S).Walk a b, IsVertexPath w) ↔ SamePowerRel a b := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨w, -⟩
    exact powerHypergraph_vertReachable_iff_samePowerRel.mp
      (Hypergraph.vertReachable_iff_exists_walk.mpr ⟨w⟩)
  · obtain ⟨w, hw⟩ := exists_isPath_powerHypergraph_iff_samePowerRel.mpr h
    exact ⟨w, isVertexPath_of_isPath hw hab⟩

/-- In a finite semigroup `S`, every vertex `a : S` is adjacent in
`Papers.arxiv_2303_00546.powerHypergraph S` to a unique idempotent element of `S`. -/
theorem existsUnique_isIdempotentElem_adj (a : S) :
    ∃! e : S, IsIdempotentElem e ∧ (powerHypergraph S).Adj a e := by
  obtain ⟨e, ⟨he_idem, hex⟩, huniq⟩ := existsUnique_isIdempotentElem_ppow a
  refine ⟨e, ⟨he_idem, (powerHypergraph_adj_iff_exists_ppow_of_isIdempotentElem he_idem).mpr hex⟩,
    fun f ⟨hf_idem, hadj⟩ ↦ huniq f ⟨hf_idem,
      (powerHypergraph_adj_iff_exists_ppow_of_isIdempotentElem hf_idem).mp hadj⟩⟩

/-- In a finite semigroup `S`, every vertex `a : S` is equal or adjacent in
`Papers.arxiv_2303_00546.powerHypergraph S` to a unique idempotent element of `S`. -/
theorem existsUnique_isIdempotentElem_eq_or_adj (a : S) :
    ∃! e : S, IsIdempotentElem e ∧ (a = e ∨ (powerHypergraph S).Adj a e) := by
  obtain ⟨e, ⟨he_idem, hadj⟩, huniq⟩ := existsUnique_isIdempotentElem_adj a
  refine ⟨e, ⟨he_idem, Or.inr hadj⟩, fun f ⟨hf_idem, hor⟩ ↦ huniq f ⟨hf_idem, ?_⟩⟩
  rcases hor with rfl | h
  · exact powerHypergraph_adj_self a
  · exact h

/-- Every connected component of `Papers.arxiv_2303_00546.powerHypergraph S` on a finite
semigroup `S` equals
`Papers.arxiv_2303_00546.idempotentComponent (Papers.arxiv_2303_00546.idempotentPower a)` for
any `a` in it. -/
theorem powerHypergraph_componentOf_eq_idempotentComponent_idempotentPower (a : S) :
    (powerHypergraph S).componentOf a = idempotentComponent (idempotentPower a) := by
  rw [← powerHypergraph_componentOf_eq_idempotentComponent (idempotentPower_isIdempotentElem a)]
  obtain ⟨m, hm⟩ := exists_ppow_eq_idempotentPower a
  exact ((powerHypergraph S).componentOf_eq_componentOf_iff (Set.mem_univ a)).mpr
    (powerHypergraph_vertReachable_of_ppow_eq hm)

/-- Every connected component `C ∈ (Papers.arxiv_2303_00546.powerHypergraph S).components` of a
finite semigroup `S` contains a unique idempotent `e ∈ C`, to which every other vertex `a ∈ C`
(`a ≠ e`) is adjacent in `Papers.arxiv_2303_00546.powerHypergraph S`. -/
theorem existsUnique_isIdempotentElem_mem_of_mem_components {C : Set S}
    (hC : C ∈ (powerHypergraph S).components) :
    ∃! e : S, e ∈ C ∧ IsIdempotentElem e ∧ ∀ a ∈ C, a ≠ e → (powerHypergraph S).Adj a e := by
  obtain ⟨u, -, rfl⟩ := hC
  let e := idempotentPower u
  have he : IsIdempotentElem e := idempotentPower_isIdempotentElem u
  rw [powerHypergraph_componentOf_eq_idempotentComponent_idempotentPower u]
  refine ⟨e, ⟨self_mem_idempotentComponent e, he,
    fun a ha hne ↦ powerHypergraph_adj_of_mem_idempotentComponent he ha hne⟩, ?_⟩
  rintro f ⟨hf_mem, hf_idem, -⟩
  exact (isIdempotentElem_mem_idempotentComponent_iff he hf_mem).mp hf_idem

/-- **Connected Components of $\mathrm{Pow}_H(S)$**: for a finite semigroup `S`, the connected
components of `Papers.arxiv_2303_00546.powerHypergraph S` are precisely the sets
`Papers.arxiv_2303_00546.idempotentComponent e` for idempotent elements `e : S`. -/
theorem powerHypergraph_components_eq :
    (powerHypergraph S).components =
      {C : Set S | ∃ e : S, IsIdempotentElem e ∧ idempotentComponent e = C} := by
  ext C
  simp only [Hypergraph.mem_components_iff, powerHypergraph_vertexSet, Set.mem_univ, true_and,
    Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, rfl⟩
    exact ⟨idempotentPower u, idempotentPower_isIdempotentElem u,
      (powerHypergraph_componentOf_eq_idempotentComponent_idempotentPower u).symm⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨e, powerHypergraph_componentOf_eq_idempotentComponent he⟩

/-- Canonical bijection between the idempotent elements of a finite semigroup `S` and the connected
components of `Papers.arxiv_2303_00546.powerHypergraph S`, sending `e` to
`Papers.arxiv_2303_00546.idempotentComponent e`. -/
noncomputable def idempotentEquivPowerHypergraphComponents :
    {e : S // IsIdempotentElem e} ≃ (powerHypergraph S).components :=
  Equiv.ofBijective
    (fun e ↦ ⟨idempotentComponent e.1, by
      rw [powerHypergraph_components_eq]
      exact ⟨e.1, e.2, rfl⟩⟩)
    ⟨by
      intro e₁ e₂ h
      have heq : idempotentComponent e₁.1 = idempotentComponent e₂.1 := congrArg Subtype.val h
      have hmem : e₁.1 ∈ idempotentComponent e₂.1 := heq ▸ self_mem_idempotentComponent e₁.1
      exact Subtype.ext ((isIdempotentElem_mem_idempotentComponent_iff e₂.2 hmem).mp e₁.2),
     by
      rintro ⟨C, hC⟩
      rw [powerHypergraph_components_eq] at hC
      obtain ⟨e, he, rfl⟩ := hC
      exact ⟨⟨e, he⟩, rfl⟩⟩

@[simp, grind =]
theorem idempotentEquivPowerHypergraphComponents_apply_coe (e : {e : S // IsIdempotentElem e}) :
    (idempotentEquivPowerHypergraphComponents e : Set S) = idempotentComponent e.1 := rfl

/-- For every connected component `C` of `Papers.arxiv_2303_00546.powerHypergraph S`, the
idempotent assigned by `idempotentEquivPowerHypergraphComponents.symm C` belongs to `C`. -/
@[simp]
theorem coe_idempotentEquivPowerHypergraphComponents_symm_mem
    (C : (powerHypergraph S).components) :
    ((idempotentEquivPowerHypergraphComponents.symm C : {e : S // IsIdempotentElem e}) : S) ∈
      (C : Set S) := by
  have h := congrArg (fun D : (powerHypergraph S).components ↦ (D : Set S))
    (idempotentEquivPowerHypergraphComponents.apply_symm_apply C)
  rw [idempotentEquivPowerHypergraphComponents_apply_coe] at h
  exact h ▸ self_mem_idempotentComponent _

/-- Characterization of `idempotentEquivPowerHypergraphComponents.symm` by component membership. -/
theorem coe_idempotentEquivPowerHypergraphComponents_symm_eq_iff
    {C : (powerHypergraph S).components} {e : S} (he : IsIdempotentElem e) :
    ((idempotentEquivPowerHypergraphComponents.symm C : {e : S // IsIdempotentElem e}) : S) = e ↔
      e ∈ (C : Set S) := by
  have hC := congrArg (fun D : (powerHypergraph S).components ↦ (D : Set S))
    (idempotentEquivPowerHypergraphComponents.apply_symm_apply C)
  rw [idempotentEquivPowerHypergraphComponents_apply_coe] at hC
  rw [← hC]
  let e₀ := idempotentEquivPowerHypergraphComponents.symm C
  exact ⟨fun h ↦ h ▸ self_mem_idempotentComponent e₀.1,
    fun hmem ↦ ((isIdempotentElem_mem_idempotentComponent_iff e₀.2 hmem).mp he).symm⟩

/-- In a finite semigroup `S`, the number of connected components of
`Papers.arxiv_2303_00546.powerHypergraph S` equals the number of idempotent elements of `S`. -/
theorem powerHypergraph_componentCount_eq_ncard_isIdempotentElem :
    (powerHypergraph S).componentCount = {e : S | IsIdempotentElem e}.ncard := by
  rw [Hypergraph.componentCount_def, Set.ncard_def, Set.ncard_def]
  exact Nat.card_congr idempotentEquivPowerHypergraphComponents.symm

/-- **Single-Idempotent Connectedness Criterion**: for any finite semigroup `S` (including empty
`S`), `Papers.arxiv_2303_00546.powerHypergraph S` is connected if and only if `S` contains a
unique idempotent element. -/
theorem powerHypergraph_isConnected_iff_existsUnique_isIdempotentElem :
    (powerHypergraph S).IsConnected ↔ ∃! e : S, IsIdempotentElem e := by
  rw [Hypergraph.isConnected_def, powerHypergraph_vertexSet]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨a₀, -⟩, hreach⟩
    obtain ⟨e, ⟨he, -⟩, -⟩ := existsUnique_isIdempotentElem_ppow a₀
    refine ⟨e, he, fun f hf ↦ by_contra fun hfe ↦ ?_⟩
    exact not_vertReachable_of_isIdempotentElem_of_ne hf he hfe (hreach trivial trivial)
  · rintro ⟨e, he, huniq⟩
    refine ⟨⟨e, Set.mem_univ e⟩, fun u _ v _ ↦ ?_⟩
    rw [powerHypergraph_vertReachable_iff_samePowerRel, samePowerRel_iff_idempotentPower_eq]
    rw [huniq (idempotentPower u) (idempotentPower_isIdempotentElem u),
      huniq (idempotentPower v) (idempotentPower_isIdempotentElem v)]

end FinitePowerComponents

/-! ### 5. Connectedness of Group Power Hypergraphs and Non-Vacuity Benchmarks -/

section GroupPowerConnectedness

variable {G : Type*} [Group G]

private lemma isIdempotentElem_iff_eq_one {e : G} : IsIdempotentElem e ↔ e = 1 :=
  ⟨fun h ↦ mul_left_cancel (h.eq.trans (mul_one e).symm), fun h ↦ h ▸ one_mul 1⟩

/-- **Finite Group Power Hypergraph Connectedness**: for every finite group `G`,
`Papers.arxiv_2303_00546.powerHypergraph G` is connected. -/
theorem powerHypergraph_isConnected_of_finite [Finite G] :
    (powerHypergraph G).IsConnected :=
  powerHypergraph_isConnected_iff_existsUnique_isIdempotentElem.mpr
    ⟨1, one_mul 1, fun _ he ↦ isIdempotentElem_iff_eq_one.mp he⟩

/-- **Periodic Group Power Hypergraph Connectedness Criterion**: for an arbitrary group `G`,
`Papers.arxiv_2303_00546.powerHypergraph G` is connected if and only if `G` is periodic
(`IsMulTorsion G`, i.e., every element of `G` has finite order). -/
theorem powerHypergraph_isConnected_iff_isMulTorsion :
    (powerHypergraph G).IsConnected ↔ IsMulTorsion G := by
  rw [Hypergraph.isConnected_def, powerHypergraph_vertexSet]
  have h1 : IsIdempotentElem (1 : G) := one_mul 1
  refine ⟨fun ⟨_, hreach⟩ g ↦ ?_, fun htor ↦ ⟨⟨1, Set.mem_univ 1⟩, fun u _ v _ ↦ ?_⟩⟩
  · obtain ⟨m, hm⟩ :=
      (powerHypergraph_vertReachable_iff_exists_ppow_of_isIdempotentElem h1).mp
        (hreach (Set.mem_univ 1) (Set.mem_univ g))
    rw [Semigroup.ppow_eq_pow] at hm
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨(m : ℕ), m.pos, hm⟩
  · have hu : (powerHypergraph G).VertReachable 1 u := by
      let m : ℕ+ := ⟨orderOf u, (htor u).orderOf_pos⟩
      exact (powerHypergraph_vertReachable_iff_exists_ppow_of_isIdempotentElem h1).mpr
        ⟨m, (Semigroup.ppow_eq_pow u m).trans (pow_orderOf_eq_one u)⟩
    have hv : (powerHypergraph G).VertReachable 1 v := by
      let m : ℕ+ := ⟨orderOf v, (htor v).orderOf_pos⟩
      exact (powerHypergraph_vertReachable_iff_exists_ppow_of_isIdempotentElem h1).mpr
        ⟨m, (Semigroup.ppow_eq_pow v m).trans (pow_orderOf_eq_one v)⟩
    exact hu.symm.trans hv

end GroupPowerConnectedness

/-! ### 6. Concrete Non-Vacuity and Sharpness Witnesses -/

section NonVacuity

/-- Under multiplication on `ZMod 6`, the idempotents are `{0, 1, 3, 4}`, so
`Papers.arxiv_2303_00546.powerHypergraph (ZMod 6)` has exactly `4` connected components. -/
theorem powerHypergraph_zmod_six_componentCount :
    (powerHypergraph (ZMod 6)).componentCount = 4 := by
  rw [powerHypergraph_componentCount_eq_ncard_isIdempotentElem]
  have heq : {e : ZMod 6 | IsIdempotentElem e} =
      (({0, 1, 3, 4} : Finset (ZMod 6)) : Set (ZMod 6)) := by
    ext x
    rw [Set.mem_ofPred_eq, IsIdempotentElem, Finset.mem_coe]
    revert x
    decide
  rw [heq, Set.ncard_coe_finset]
  decide

/-- Non-vacuity witness: the multiplicative semigroup `ZMod 6` has `componentCount = 4 > 1` and
disconnected power hypergraph `Papers.arxiv_2303_00546.powerHypergraph (ZMod 6)`. -/
theorem not_isConnected_powerHypergraph_zmod_six :
    1 < (powerHypergraph (ZMod 6)).componentCount ∧
      ¬ (powerHypergraph (ZMod 6)).IsConnected := by
  rw [Hypergraph.isConnected_iff_componentCount_eq_one, powerHypergraph_zmod_six_componentCount]
  omega

/-- Sharpness witness for `Papers.arxiv_2303_00546.powerHypergraph_isConnected_iff_isMulTorsion`:
the infinite cyclic group `Multiplicative ℤ` is not periodic, so
`Papers.arxiv_2303_00546.powerHypergraph (Multiplicative ℤ)` is disconnected. -/
theorem not_isConnected_powerHypergraph_multiplicative_int :
    ¬ (powerHypergraph (Multiplicative ℤ)).IsConnected := by
  rw [powerHypergraph_isConnected_iff_isMulTorsion]
  intro htor
  obtain ⟨n, hn_pos, hn_eq⟩ := isOfFinOrder_iff_pow_eq_one.mp (htor (Multiplicative.ofAdd (1 : ℤ)))
  have hadd := congrArg Multiplicative.toAdd hn_eq
  rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, toAdd_one] at hadd
  omega

end NonVacuity

end Papers.arxiv_2303_00546
