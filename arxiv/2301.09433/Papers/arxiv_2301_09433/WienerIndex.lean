module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Randhir Singh, S. C. Patekar, "On the Clean
   Graph of a Ring", arXiv:2301.09433, https://arxiv.org/abs/2301.09433v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09433.ZModIdempotentsAndUnits

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Wiener Index of $Cl_2(\mathbb{Z}_n)$

This module formalizes Theorem 3.1, Corollary 3.1, Example 3.1, and the
computational tables (Tables 1 and 2) of Randhir Singh and S. C. Patekar, *On the Clean Graph of
a Ring* (`arXiv:2301.09433`).

## Main declarations

- `Papers.arxiv_2301_09433.wienerIndex_nonzeroCleanGraph_zmod_two`: at $n = 2$ ($k = 1$),
  $W(Cl_2(\mathbb{Z}_2)) = 0$.
- `Papers.arxiv_2301_09433.wienerIndex_nonzeroCleanGraph_zmod_primePow`,
  `Papers.arxiv_2301_09433.wienerIndex_nonzeroCleanGraph_zmod_of_primeFactors_card_eq_one`: for
  prime powers $n = p^\alpha \ge 3$ ($k = 1$), $W(Cl_2(\mathbb{Z}_n)) = \top$ ($\infty$).
- `Papers.arxiv_2301_09433.two_mul_wienerIndex_nonzeroCleanGraph_zmod_int`,
  `Papers.arxiv_2301_09433.wienerIndex_nonzeroCleanGraph_zmod`: Theorem 3.1(2), proving for
  $k = \#(n.\mathrm{primeFactors}) \ge 2$ that
  $$W(Cl_2(\mathbb{Z}_n)) = \frac{1}{2}\Bigl[\phi(n)^2(2 \cdot 2^{2k} - 3^k - 2 \cdot 2^k + 2)
    - \phi(n)(2^{2k} - 3^k + 2 \cdot 2^k) + 2^k r\Bigr],$$
  where $r = |U'(\mathbb{Z}_n)|$, and verifying that for $k = 2$ this coincides identically
  with $\frac{1}{2}[\phi(n)^2(2 \cdot 2^{2k} - 5 \cdot 2^k + 5) - \phi(n)(2^{2k} - 2^k + 3) +
  2^k r]$.
- `Papers.arxiv_2301_09433.wienerIndex_nonzeroCleanGraph_zmod_mul_two_primes`,
  `Papers.arxiv_2301_09433.wienerIndex_nonzeroCleanGraph_zmod_mul_three_primes`: Corollary 3.1
  for $n = pq$ and $n = pqr$.
- `Papers.arxiv_2301_09433.wienerIndex_nonzeroCleanGraph_zmod_fifteen`: Example 3.1,
  showing $W(Cl_2(\mathbb{Z}_{15})) = 492$.
- `Papers.arxiv_2301_09433.wienerIndex_nonzeroCleanGraph_table2_values`: verification of all
  entries of Table 2.
- `Papers.arxiv_2301_09433.nontotient_fourteen`: verification of the Figure 3 remark that no
  $n \in \mathbb{N}$ satisfies $\phi(n) = 14$.

## Source correspondence

- `main.tex`: Theorem 3.1, Corollary 3.1,
  Example 3.1, Table 1, Table 2, and Figure 3.

## Formalization Notes

- In Theorem 3.1(1), the case $k = 1$ gives $W(Cl_2(\mathbb{Z}_n)) = \infty$
  for all prime powers $n = p_1^{\alpha_1} \ge 3$, whereas for $n = 2$ ($p_1 = 2, \alpha_1 = 1$)
  $V(Cl_2(\mathbb{Z}_2)) = \{(1, 1)\}$ has size $1$ and $W(Cl_2(\mathbb{Z}_2)) = 0$.
- In Theorem 3.1(2), the proof of $T_1$ counts only complementary pairs $\{e, 1 - e\}$ of
  nonzero idempotents ($\frac{2^k - 2}{2}$ unordered pairs) rather than all orthogonal pairs
  $ef = 0$ ($\frac{3^k - 2^{k+1} + 1}{2}$ unordered pairs). For $k = 2$ the two counts agree,
  so $k = 2$, Corollary 3.1(1), Example 3.1, and Table 2 are exact; for $k \ge 3$ the exact
  coefficients of $\phi(n)^2$ and $-\phi(n)$ are $2 \cdot 2^{2k} - 3^k - 2 \cdot 2^k + 2$ and
  $2^{2k} - 3^k + 2 \cdot 2^k$ (for instance $87$ and $53$ at $k = 3$ in Corollary 3.1(2),
  rather than $93$ and $59$).
-/

public section

namespace Papers.arxiv_2301_09433

open scoped CleanGraph

section PrimePowerCases

/-- At $n = 2$ ($k = 1$), $W(Cl_2(\mathbb{Z}_2)) = 0$. -/
theorem wienerIndex_nonzeroCleanGraph_zmod_two :
    wienerIndex (nonzeroCleanGraph (ZMod 2)) = 0 := by
  have hcard_u : Fintype.card (ZMod 2)ˣ = 1 := ZMod.card_units_eq_totient 2
  have hsub_u : Subsingleton (ZMod 2)ˣ := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have _ : Subsingleton (NonzeroIdempotent (ZMod 2) × (ZMod 2)ˣ) := by
    refine ⟨fun x y ↦ ?_⟩
    rcases x with ⟨⟨e, _, he0⟩, u⟩
    rcases y with ⟨⟨f, _, hf0⟩, v⟩
    refine Prod.ext (Subtype.ext ?_) (hsub_u.elim u v)
    cases e with | mk ev hev =>
    cases f with | mk fv hfv =>
    change ev < 2 at hev
    change fv < 2 at hfv
    rcases ev with _ | _ | ev <;> rcases fv with _ | _ | fv
    · rfl
    · exact False.elim (he0 rfl)
    · omega
    · exact False.elim (hf0 rfl)
    · rfl
    · omega
    · omega
    · omega
    · omega
  have _ : Nonempty (NonzeroIdempotent (ZMod 2) × (ZMod 2)ˣ) :=
    ⟨(⟨1, IsIdempotentElem.one, one_ne_zero⟩, 1)⟩
  exact wienerIndex_eq_zero_of_subsingleton _

/-- **Theorem 3.1(1) (, general $k = 1$, $n \neq 2$)**: whenever $n \neq 0$ has
$k = 1$ distinct prime divisor and $n \neq 2$, $W(Cl_2(\mathbb{Z}_n)) = \top$. -/
theorem wienerIndex_nonzeroCleanGraph_zmod_of_primeFactors_card_eq_one {n : ℕ} (hn : n ≠ 0)
    (hk : n.primeFactors.card = 1) (hne2 : n ≠ 2) :
    have : NeZero n := ⟨hn⟩
    wienerIndex (nonzeroCleanGraph (ZMod n)) = ⊤ := by
  have h1lt : 1 < n := by
    have hpos : 0 < n := Nat.pos_of_ne_zero hn
    by_contra hle1
    have hn1 : n = 1 := by omega
    subst hn1
    simp at hk
  have _ : Fact (1 < n) := ⟨h1lt⟩
  have _ : Nonempty (NonzeroIdempotent (ZMod n) × (ZMod n)ˣ) :=
    ⟨(⟨1, IsIdempotentElem.one, one_ne_zero⟩, 1)⟩
  have hed := ediam_nonzeroCleanGraph_zmod_of_primeFactors_card_eq_one hn hk hne2
  refine wienerIndex_eq_top_of_not_connected fun hconn ↦ ?_
  have hne_top : (nonzeroCleanGraph (ZMod n)).ediam ≠ ⊤ :=
    (SimpleGraph.connected_iff_ediam_ne_top).mp hconn
  exact hne_top hed

/-- **Theorem 3.1(1) (, prime powers $n = p^\alpha \ge 3$)**: when $k = 1$ and
$n = p^\alpha \neq 2$ ($p$ prime, $\alpha \ge 1$), $W(Cl_2(\mathbb{Z}_n)) = \top$. -/
theorem wienerIndex_nonzeroCleanGraph_zmod_primePow {p α : ℕ} [NeZero (p ^ α)]
    (hp : p.Prime) (hα : 1 ≤ α) (hne2 : p ^ α ≠ 2) :
    wienerIndex (nonzeroCleanGraph (ZMod (p ^ α))) = ⊤ := by
  have hk : (p ^ α).primeFactors.card = 1 := by
    rw [Nat.primeFactors_pow _ (by omega), hp.primeFactors, Finset.card_singleton]
  exact wienerIndex_nonzeroCleanGraph_zmod_of_primeFactors_card_eq_one (NeZero.ne _) hk hne2

end PrimePowerCases

section PairCountingForConnectedZMod

/-- Pointwise integer decomposition of `dist x y` in a connected `Cl₂(C)` ($C$ commutative)
in terms of five indicator predicates. -/
lemma dist_int_indicator_decomp {C : Type*} [CommRing C] [DecidableEq C]
    (hconn : (nonzeroCleanGraph C).Connected) (x y : NonzeroIdempotent C × Cˣ) :
    ((nonzeroCleanGraph C).dist x y : ℤ) =
      2 * (if x ≠ y then 1 else 0)
      - ((if x ≠ y ∧ x.1.1 * y.1.1 = 0 then 1 else 0)
        + (if x ≠ y ∧ x.2 * y.2 = 1 then 1 else 0)
        - (if x ≠ y ∧ x.1.1 * y.1.1 = 0 ∧ x.2 * y.2 = 1 then 1 else 0))
      + (if x ≠ y ∧ x.1.1 = 1 ∧ y.1.1 = 1 ∧ x.2 * y.2 ≠ 1 then 1 else 0) := by
  by_cases hxy : x = y
  · subst hxy
    simp
  · have h10 : (1 : C) ≠ 0 := fun h ↦ x.1.2.2 (by rw [← mul_one x.1.1, h, mul_zero])
    rw [nonzeroCleanGraph_dist_cases hconn hxy]
    by_cases he : x.1.1 * y.1.1 = 0 <;> by_cases hu : x.2 * y.2 = 1
    · have h11 : ¬ (x.1.1 = 1 ∧ y.1.1 = 1) := by
        rintro ⟨hx1, hy1⟩
        rw [hx1, hy1, mul_one] at he
        exact h10 he
      simp [hxy, he, hu]
    · have h11 : ¬ (x.1.1 = 1 ∧ y.1.1 = 1) := by
        rintro ⟨hx1, hy1⟩
        rw [hx1, hy1, mul_one] at he
        exact h10 he
      simp [hxy, he, hu, h11]
    · simp [hxy, he, hu]
    · by_cases h11 : x.1.1 = 1 ∧ y.1.1 = 1
      · simp [hxy, hu, h11, h10]
      · simp [hxy, he, hu, h11]

/-- Count 1: number of distinct vertex pairs `(x, y)` in `Cl₂(ZMod n)`. -/
lemma card_distinct_vertex_pairs_zmod (n : ℕ) [NeZero n] :
    Fintype.card {p : (NonzeroIdempotent (ZMod n) × (ZMod n)ˣ) ×
        (NonzeroIdempotent (ZMod n) × (ZMod n)ˣ) // p.1 ≠ p.2} =
      ((2 ^ n.primeFactors.card - 1) * Nat.totient n) *
        ((2 ^ n.primeFactors.card - 1) * Nat.totient n - 1) := by
  classical
  let V := NonzeroIdempotent (ZMod n) × (ZMod n)ˣ
  have hV : Fintype.card V = (2 ^ n.primeFactors.card - 1) * Nat.totient n := by
    rw [Fintype.card_prod, card_nonzeroIdempotent_zmod n, ZMod.card_units_eq_totient]
  have hcompl : Fintype.card {p : V × V // ¬ (p.1 ≠ p.2)} = Fintype.card V := by
    refine Fintype.card_congr ?_
    exact
      { toFun := fun p ↦ p.1.1
        invFun := fun v ↦ ⟨(v, v), not_not.mpr rfl⟩
        left_inv := fun p ↦ Subtype.ext (Prod.ext rfl (not_not.mp p.2))
        right_inv := fun _ ↦ rfl }
  have htot := Fintype.card_subtype_compl (fun p : V × V ↦ p.1 ≠ p.2)
  rw [hcompl, hV] at htot
  rw [Fintype.card_prod, hV, ← sq] at htot
  have hle : Fintype.card {x : V × V // x.1 ≠ x.2} ≤
      ((2 ^ n.primeFactors.card - 1) * Nat.totient n) ^ 2 := by
    simp [Fintype.card_prod, hV, sq]
  have h2 : Fintype.card {x : V × V // x.1 ≠ x.2} =
      ((2 ^ n.primeFactors.card - 1) * Nat.totient n) ^ 2 -
        (2 ^ n.primeFactors.card - 1) * Nat.totient n := by
    omega
  rw [h2, sq, ← Nat.mul_sub_one]

/-- Count 2: number of vertex pairs `(x, y)` in `Cl₂(ZMod n)` with `x ≠ y` and `e * f = 0`. -/
lemma card_orth_idem_vertex_pairs_zmod (n : ℕ) [NeZero n] :
    Fintype.card {p : (NonzeroIdempotent (ZMod n) × (ZMod n)ˣ) ×
        (NonzeroIdempotent (ZMod n) × (ZMod n)ˣ) //
        p.1 ≠ p.2 ∧ p.1.1.1 * p.2.1.1 = 0} =
      (3 ^ n.primeFactors.card + 1 - 2 ^ (n.primeFactors.card + 1)) * Nat.totient n ^ 2 := by
  let E := NonzeroIdempotent (ZMod n)
  let U := (ZMod n)ˣ
  have heqv : {p : (E × U) × (E × U) // p.1 ≠ p.2 ∧ p.1.1.1 * p.2.1.1 = 0} ≃
      {q : E × E // q.1.1 * q.2.1 = 0} × (U × U) :=
    { toFun := fun p ↦ ⟨⟨(p.1.1.1, p.1.2.1), p.2.2⟩, (p.1.1.2, p.1.2.2)⟩
      invFun := fun q ↦
        ⟨((q.1.1.1, q.2.1), (q.1.1.2, q.2.2)),
          ⟨fun h ↦ by
            have hef_eq : q.1.1.1 = q.1.1.2 := congrArg Prod.fst h
            have h0 : q.1.1.1.1 * q.1.1.1.1 = 0 := by simpa [hef_eq] using q.1.2
            have hidem : q.1.1.1.1 * q.1.1.1.1 = q.1.1.1.1 := q.1.1.1.2.1
            rw [hidem] at h0
            exact q.1.1.1.2.2 h0,
           q.1.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr heqv, Fintype.card_prod, Fintype.card_prod,
    card_orthogonal_nonzeroIdempotent_pairs n, ZMod.card_units_eq_totient, sq]
/-- Count 3: number of distinct vertex pairs `(x, y)` in `Cl₂(ZMod n)` with `u * v = 1`. -/
lemma card_inv_unit_vertex_pairs_zmod (n : ℕ) [NeZero n] :
    Fintype.card {p : (NonzeroIdempotent (ZMod n) × (ZMod n)ˣ) ×
        (NonzeroIdempotent (ZMod n) × (ZMod n)ˣ) //
        p.1 ≠ p.2 ∧ p.1.2 * p.2.2 = 1} =
      (2 ^ n.primeFactors.card - 1) ^ 2 * Nat.totient n -
        (2 ^ n.primeFactors.card - 1) * Fintype.card (SelfInvUnits (ZMod n)) := by
  classical
  let E := NonzeroIdempotent (ZMod n)
  let U := (ZMod n)ˣ
  let AllInv := {p : (E × U) × (E × U) // p.1.2 * p.2.2 = 1}
  have hall_equiv : AllInv ≃ (E × E) × U :=
    { toFun := fun p ↦ ⟨(p.1.1.1, p.1.2.1), p.1.1.2⟩
      invFun := fun q ↦ ⟨((q.1.1, q.2), (q.1.2, q.2⁻¹)), mul_inv_cancel q.2⟩
      left_inv := fun p ↦ Subtype.ext (Prod.ext rfl
        (Prod.ext rfl (eq_inv_of_mul_eq_one_right p.2).symm))
      right_inv := fun _ ↦ rfl }
  have hdiag_equiv : {p : AllInv // p.1.1 = p.1.2} ≃ E × SelfInvUnits (ZMod n) :=
    { toFun := fun p ↦
        ⟨p.1.1.1.1, ⟨p.1.1.1.2, by
          have hu_eq : p.1.1.1.2 = p.1.1.2.2 := congrArg Prod.snd p.2
          simpa [sq, ← hu_eq] using p.1.2⟩⟩
      invFun := fun q ↦
        ⟨⟨((q.1, q.2.1), (q.1, q.2.1)), by simpa [sq] using q.2.2⟩, rfl⟩
      left_inv := fun p ↦ Subtype.ext (Subtype.ext
        (Prod.ext (Prod.ext rfl rfl) ((Prod.ext rfl rfl).trans p.2)))
      right_inv := fun _ ↦ rfl }
  have hsub_equiv : {p : (E × U) × (E × U) // p.1 ≠ p.2 ∧ p.1.2 * p.2.2 = 1} ≃
      {p : AllInv // p.1.1 ≠ p.1.2} :=
    { toFun := fun p ↦ ⟨⟨p.1, p.2.2⟩, p.2.1⟩
      invFun := fun p ↦ ⟨p.1.1, ⟨p.2, p.1.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr hsub_equiv, Fintype.card_subtype_compl,
    Fintype.card_congr hall_equiv, Fintype.card_congr hdiag_equiv,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
    card_nonzeroIdempotent_zmod n, ZMod.card_units_eq_totient, sq]
/-- Count 4: number of vertex pairs `(x, y)` in `Cl₂(ZMod n)` with `x ≠ y`, `e * f = 0`, and
`u * v = 1`. -/
lemma card_orth_and_inv_vertex_pairs_zmod (n : ℕ) [NeZero n] :
    Fintype.card {p : (NonzeroIdempotent (ZMod n) × (ZMod n)ˣ) ×
        (NonzeroIdempotent (ZMod n) × (ZMod n)ˣ) //
        p.1 ≠ p.2 ∧ p.1.1.1 * p.2.1.1 = 0 ∧ p.1.2 * p.2.2 = 1} =
      (3 ^ n.primeFactors.card + 1 - 2 ^ (n.primeFactors.card + 1)) * Nat.totient n := by
  let E := NonzeroIdempotent (ZMod n)
  let U := (ZMod n)ˣ
  have heqv : {p : (E × U) × (E × U) //
      p.1 ≠ p.2 ∧ p.1.1.1 * p.2.1.1 = 0 ∧ p.1.2 * p.2.2 = 1} ≃
      {q : E × E // q.1.1 * q.2.1 = 0} × U :=
    { toFun := fun p ↦ ⟨⟨(p.1.1.1, p.1.2.1), p.2.2.1⟩, p.1.1.2⟩
      invFun := fun q ↦
        ⟨((q.1.1.1, q.2), (q.1.1.2, q.2⁻¹)),
          ⟨fun h ↦ by
            have hef_eq : q.1.1.1 = q.1.1.2 := congrArg Prod.fst h
            have h0 : q.1.1.1.1 * q.1.1.1.1 = 0 := by simpa [hef_eq] using q.1.2
            have hidem : q.1.1.1.1 * q.1.1.1.1 = q.1.1.1.1 := q.1.1.1.2.1
            rw [hidem] at h0
            exact q.1.1.1.2.2 h0,
           q.1.2, mul_inv_cancel q.2⟩⟩
      left_inv := fun p ↦ Subtype.ext (Prod.ext rfl
        (Prod.ext rfl (eq_inv_of_mul_eq_one_right p.2.2.2).symm))
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr heqv, Fintype.card_prod,
    card_orthogonal_nonzeroIdempotent_pairs n, ZMod.card_units_eq_totient]

/-- Count 5: number of distinct vertex pairs `(x, y)` in `Cl₂(ZMod n)` with `e = f = 1` and
`u * v ≠ 1`. -/
lemma card_one_idem_noninv_unit_pairs_zmod (n : ℕ) [NeZero n] (h1 : 1 < n) :
    Fintype.card {p : (NonzeroIdempotent (ZMod n) × (ZMod n)ˣ) ×
        (NonzeroIdempotent (ZMod n) × (ZMod n)ˣ) //
        p.1 ≠ p.2 ∧ p.1.1.1 = 1 ∧ p.2.1.1 = 1 ∧ p.1.2 * p.2.2 ≠ 1} =
      Nat.totient n ^ 2 - (2 * Nat.totient n - Fintype.card (SelfInvUnits (ZMod n))) := by
  classical
  have _ : Fact (1 < n) := ⟨h1⟩
  let E := NonzeroIdempotent (ZMod n)
  let U := (ZMod n)ˣ
  let e₁ : E := ⟨1, IsIdempotentElem.one, one_ne_zero⟩
  have heqv_u : {p : (E × U) × (E × U) //
      p.1 ≠ p.2 ∧ p.1.1.1 = 1 ∧ p.2.1.1 = 1 ∧ p.1.2 * p.2.2 ≠ 1} ≃
      {uv : U × U // uv.1 ≠ uv.2 ∧ uv.1 * uv.2 ≠ 1} :=
    { toFun := fun p ↦ ⟨(p.1.1.2, p.1.2.2), ⟨fun huv ↦ p.2.1 (Prod.ext
        (Subtype.ext (p.2.2.1.trans p.2.2.2.1.symm)) huv), p.2.2.2.2⟩⟩
      invFun := fun uv ↦ ⟨((e₁, uv.1.1), (e₁, uv.1.2)),
        ⟨fun h ↦ uv.2.1 (congrArg Prod.snd h), rfl, rfl, uv.2.2⟩⟩
      left_inv := fun p ↦ Subtype.ext (Prod.ext
        (Prod.ext (Subtype.ext p.2.2.1.symm) rfl)
        (Prod.ext (Subtype.ext p.2.2.2.1.symm) rfl))
      right_inv := fun _ ↦ rfl }
  have hcompl_u : {uv : U × U // ¬ (uv.1 ≠ uv.2 ∧ uv.1 * uv.2 ≠ 1)} ≃
      U ⊕ NonSelfInvUnits (ZMod n) :=
    { toFun := fun uv ↦
        if h : uv.1.1 = uv.1.2 then Sum.inl uv.1.1
        else Sum.inr ⟨uv.1.1, fun hsq ↦ by
          have hmul1 : uv.1.1 * uv.1.2 = 1 :=
            not_not.mp ((not_and_or.mp uv.2).resolve_left (not_not.mpr h))
          exact h ((eq_inv_of_mul_eq_one_right (by simpa [sq] using hsq)).trans
            (eq_inv_of_mul_eq_one_right hmul1).symm)⟩
      invFun := fun s ↦ match s with
        | Sum.inl u => ⟨(u, u), fun h ↦ h.1 rfl⟩
        | Sum.inr u => ⟨(u.1, u.1⁻¹), fun h ↦ h.2 (mul_inv_cancel u.1)⟩
      left_inv := fun uv ↦ by
        by_cases h : uv.1.1 = uv.1.2
        · simp only [h, ↓reduceDIte]; exact Subtype.ext (Prod.ext h.symm rfl)
        · simp only [h, ↓reduceDIte]
          have hmul1 : uv.1.1 * uv.1.2 = 1 :=
            not_not.mp ((not_and_or.mp uv.2).resolve_left (not_not.mpr h))
          exact Subtype.ext (Prod.ext rfl (eq_inv_of_mul_eq_one_right hmul1).symm)
      right_inv := fun s ↦ by
        cases s with
        | inl u => simp
        | inr u =>
          have hne : u.1 ≠ u.1⁻¹ := fun h ↦ u.2 (by
            rw [sq]; nth_rw 2 [h]; exact mul_inv_cancel u.1)
          simp [hne] }
  have hnon_self : Fintype.card (NonSelfInvUnits (ZMod n)) =
      Nat.totient n - Fintype.card (SelfInvUnits (ZMod n)) := by
    have h := Fintype.card_subtype_compl (fun u : U ↦ u ^ 2 = 1)
    rw [ZMod.card_units_eq_totient] at h
    exact h
  have htot := Fintype.card_subtype_compl (fun uv : U × U ↦ uv.1 ≠ uv.2 ∧ uv.1 * uv.2 ≠ 1)
  rw [Fintype.card_congr hcompl_u, Fintype.card_sum, Fintype.card_prod, ZMod.card_units_eq_totient,
    hnon_self, ← sq] at htot
  have hr_le : Fintype.card (SelfInvUnits (ZMod n)) ≤ Nat.totient n := by
    rw [← ZMod.card_units_eq_totient n]
    exact Fintype.card_subtype_le _
  have hle_sq : Fintype.card {uv : U × U // uv.1 ≠ uv.2 ∧ uv.1 * uv.2 ≠ 1} ≤ Nat.totient n ^ 2 := by
    simpa [U, ZMod.card_units_eq_totient, sq] using
      Fintype.card_subtype_le (fun uv : U × U ↦ uv.1 ≠ uv.2 ∧ uv.1 * uv.2 ≠ 1)
  rw [Fintype.card_congr heqv_u]
  omega

private lemma sum_ite_one_zero_eq_card {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] :
    (∑ a : α, if P a then (1 : ℤ) else 0) = (Fintype.card {a : α // P a} : ℤ) := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Fintype.card_subtype]

/-- Twice the Wiener index of $Cl_2(\mathbb{Z}_n)$ in integer form for $k \ge 2$. -/
theorem two_mul_wienerIndex_nonzeroCleanGraph_zmod_int (n : ℕ) [NeZero n]
    (hk : 2 ≤ n.primeFactors.card) :
    ((2 * (wienerIndex (nonzeroCleanGraph (ZMod n))).toNat : ℕ) : ℤ) =
      (Nat.totient n : ℤ) ^ 2 *
          (2 * (2 : ℤ) ^ (2 * n.primeFactors.card) - (3 : ℤ) ^ n.primeFactors.card -
            2 * (2 : ℤ) ^ n.primeFactors.card + 2) -
        (Nat.totient n : ℤ) *
          ((2 : ℤ) ^ (2 * n.primeFactors.card) - (3 : ℤ) ^ n.primeFactors.card +
            2 * (2 : ℤ) ^ n.primeFactors.card) +
        (2 : ℤ) ^ n.primeFactors.card * (Fintype.card (SelfInvUnits (ZMod n)) : ℤ) := by
  classical
  have hn : n ≠ 0 := NeZero.ne n
  have h1lt : 1 < n := by
    have hpos : 0 < n := Nat.pos_of_ne_zero hn
    by_contra hle1
    have hn1 : n = 1 := by omega
    subst hn1
    simp at hk
  have hconn : (nonzeroCleanGraph (ZMod n)).Connected :=
    (nonzeroCleanGraph_ediam_le_three_of_nontrivial_idempotent
      (exists_nontrivial_idempotent_zmod hn hk)).2.2
  have hw := wienerIndex_of_connected hconn
  have htoNat : 2 * (wienerIndex (nonzeroCleanGraph (ZMod n))).toNat =
      ∑ u, ∑ v, (nonzeroCleanGraph (ZMod n)).dist u v := by
    rw [hw, ENat.toNat_natCast, (nonzeroCleanGraph (ZMod n)).two_mul_wienerIndex]
    rfl
  rw [htoNat]
  let V := NonzeroIdempotent (ZMod n) × (ZMod n)ˣ
  have hsum_int : ((∑ u : V, ∑ v : V, (nonzeroCleanGraph (ZMod n)).dist u v : ℕ) : ℤ) =
      ∑ p : V × V, ((nonzeroCleanGraph (ZMod n)).dist p.1 p.2 : ℤ) := by
    rw [← Fintype.sum_prod_type', Nat.cast_sum]
  rw [hsum_int]
  simp_rw [dist_int_indicator_decomp hconn]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp_rw [sum_ite_one_zero_eq_card]
  dsimp only [V]
  rw [card_distinct_vertex_pairs_zmod n, card_orth_idem_vertex_pairs_zmod n,
    card_inv_unit_vertex_pairs_zmod n, card_orth_and_inv_vertex_pairs_zmod n,
    card_one_idem_noninv_unit_pairs_zmod n h1lt]
  set k : ℕ := n.primeFactors.card
  set N : ℕ := Nat.totient n
  set r : ℕ := Fintype.card (SelfInvUnits (ZMod n))
  have hk2 : 4 ≤ 2 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) hk)
  have hN1 : 1 ≤ N := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)
  have hVN1 : 1 ≤ (2 ^ k - 1) * N := Nat.mul_pos (by omega) hN1
  have hrN : r ≤ N := by
    dsimp [r, N]
    rw [← ZMod.card_units_eq_totient n]
    exact Fintype.card_subtype_le _
  have h23 : 2 ^ (k + 1) ≤ 3 ^ k := by
    have h23_aux : ∀ m : ℕ, 2 ≤ m → 2 ^ (m + 1) ≤ 3 ^ m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ d hd ih =>
        calc
          2 ^ (d + 1 + 1) = 2 * 2 ^ (d + 1) := by ring
          _ ≤ 3 * 2 ^ (d + 1) := Nat.mul_le_mul_right _ (by omega)
          _ ≤ 3 * 3 ^ d := Nat.mul_le_mul_left 3 ih
          _ = 3 ^ (d + 1) := by ring
    exact h23_aux k hk
  have hsub3 : (2 ^ k - 1) * r ≤ (2 ^ k - 1) ^ 2 * N := by
    rw [sq, mul_assoc]
    exact Nat.mul_le_mul_left _ (by simpa using Nat.mul_le_mul (by omega : 1 ≤ 2 ^ k - 1) hrN)
  have hsub5 : 2 * N - r ≤ N ^ 2 := by
    have hN2 : 2 ≤ N := by
      have hgt2 : 2 < n := by
        by_contra hle2
        have h12 : n = 1 ∨ n = 2 := by omega
        rcases h12 with rfl | rfl
        · simp [k] at hk
        · dsimp [k] at hk
          rw [Nat.Prime.primeFactors Nat.prime_two, Finset.card_singleton] at hk
          omega
      obtain ⟨t, ht⟩ := Nat.totient_even hgt2
      dsimp [N] at hN1 ⊢
      rw [ht] at hN1 ⊢
      omega
    have hN2_sq : 2 * N ≤ N ^ 2 := by
      calc
        2 * N ≤ N * N := Nat.mul_le_mul_right N hN2
        _ = N ^ 2 := (sq N).symm
    omega
  have hc1 : (((((2 ^ k - 1) * N) * ((2 ^ k - 1) * N - 1) : ℕ)) : ℤ) =
      (((2 : ℤ) ^ k - 1) * (N : ℤ)) * (((2 : ℤ) ^ k - 1) * (N : ℤ) - 1) := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ 2 ^ k), Nat.cast_sub hVN1]; rfl
  have hc2 : ((((3 ^ k + 1 - 2 ^ (k + 1)) * N ^ 2 : ℕ)) : ℤ) =
      ((3 : ℤ) ^ k - (2 : ℤ) ^ (k + 1) + 1) * (N : ℤ) ^ 2 := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ^ (k + 1) ≤ 3 ^ k + 1)]; push_cast; ring
  have hc3 : ((((2 ^ k - 1) ^ 2 * N - (2 ^ k - 1) * r : ℕ)) : ℤ) =
      ((2 : ℤ) ^ k - 1) ^ 2 * (N : ℤ) - ((2 : ℤ) ^ k - 1) * (r : ℤ) := by
    rw [Nat.cast_sub hsub3]; push_cast [Nat.cast_sub (by omega : 1 ≤ 2 ^ k)]; rfl
  have hc4 : ((((3 ^ k + 1 - 2 ^ (k + 1)) * N : ℕ)) : ℤ) =
      ((3 : ℤ) ^ k - (2 : ℤ) ^ (k + 1) + 1) * (N : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ^ (k + 1) ≤ 3 ^ k + 1)]; push_cast; ring
  have hc5 : (((N ^ 2 - (2 * N - r) : ℕ)) : ℤ) =
      (N : ℤ) ^ 2 - (2 * (N : ℤ) - (r : ℤ)) := by
    rw [Nat.cast_sub hsub5, Nat.cast_sub (by omega : r ≤ 2 * N)]; push_cast; rfl
  rw [hc1, hc2, hc3, hc4, hc5]
  have hpow2k : (2 : ℤ) ^ (2 * k) = ((2 : ℤ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm]
  have hpowk1 : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by rw [pow_succ']
  rw [hpow2k, hpowk1]
  ring

/-- **Theorem 3.1(2) (, exact formula for $k \ge 2$)**: for $n \neq 0$ with
$k = \#(n.\mathrm{primeFactors}) \ge 2$ and $r = |U'(\mathbb{Z}_n)|$,
$$W(Cl_2(\mathbb{Z}_n)) = \frac{1}{2}\Bigl[\phi(n)^2(2 \cdot 2^{2k} - 3^k - 2 \cdot 2^k + 2)
  - \phi(n)(2^{2k} - 3^k + 2 \cdot 2^k) + 2^k r\Bigr].$$ -/
theorem wienerIndex_nonzeroCleanGraph_zmod (n : ℕ) [NeZero n] (hk : 2 ≤ n.primeFactors.card) :
    wienerIndex (nonzeroCleanGraph (ZMod n)) =
      Nat.cast ((Nat.totient n ^ 2 *
          (2 * 2 ^ (2 * n.primeFactors.card) - 3 ^ n.primeFactors.card -
            2 * 2 ^ n.primeFactors.card + 2) -
        Nat.totient n *
          (2 ^ (2 * n.primeFactors.card) - 3 ^ n.primeFactors.card +
            2 * 2 ^ n.primeFactors.card) +
        2 ^ n.primeFactors.card * Fintype.card (SelfInvUnits (ZMod n))) / 2) := by
  have hn : n ≠ 0 := NeZero.ne n
  have hconn : (nonzeroCleanGraph (ZMod n)).Connected :=
    (nonzeroCleanGraph_ediam_le_three_of_nontrivial_idempotent
      (exists_nontrivial_idempotent_zmod hn hk)).2.2
  have hw := wienerIndex_of_connected hconn
  have hint := two_mul_wienerIndex_nonzeroCleanGraph_zmod_int n hk
  have haux : ∀ m, 2 ≤ m → 3 ^ m + 2 * 2 ^ m ≤ 2 * 4 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ d hd ih =>
      calc
        3 ^ (d + 1) + 2 * 2 ^ (d + 1) = 3 * 3 ^ d + 2 * (2 * 2 ^ d) := by ring
        _ ≤ 4 * (3 ^ d + 2 * 2 ^ d) := by omega
        _ ≤ 4 * (2 * 4 ^ d) := Nat.mul_le_mul_left 4 ih
        _ = 2 * 4 ^ (d + 1) := by ring
  set k : ℕ := n.primeFactors.card
  set N : ℕ := Nat.totient n
  set r : ℕ := Fintype.card (SelfInvUnits (ZMod n))
  have hk2 : 4 ≤ 2 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) hk)
  have hpow2 : 2 ^ (2 * k) = 4 ^ k := by rw [pow_mul]; norm_num
  have h23_le : 3 ^ k + 2 * 2 ^ k ≤ 2 * 2 ^ (2 * k) := hpow2 ▸ haux k hk
  have h4_le_2k : 4 * 2 ^ k ≤ 2 ^ (2 * k) := by
    rw [two_mul, pow_add]; exact Nat.mul_le_mul_right _ hk2
  have h3_le_2k : 3 ^ k ≤ 2 ^ (2 * k) := hpow2 ▸ Nat.pow_le_pow_left (by norm_num) k
  have hN_le : N * (2 ^ (2 * k) - 3 ^ k + 2 * 2 ^ k) ≤
      N ^ 2 * (2 * 2 ^ (2 * k) - 3 ^ k - 2 * 2 ^ k + 2) := by
    calc
      N * (2 ^ (2 * k) - 3 ^ k + 2 * 2 ^ k)
          ≤ N * (2 * 2 ^ (2 * k) - 3 ^ k - 2 * 2 ^ k + 2) :=
            Nat.mul_le_mul_left N (by omega)
      _ ≤ N * N * (2 * 2 ^ (2 * k) - 3 ^ k - 2 * 2 ^ k + 2) :=
            Nat.mul_le_mul_right _ (Nat.le_mul_self N)
      _ = N ^ 2 * (2 * 2 ^ (2 * k) - 3 ^ k - 2 * 2 ^ k + 2) := by rw [sq]
  have hnat_eq : 2 * (wienerIndex (nonzeroCleanGraph (ZMod n))).toNat =
      N ^ 2 * (2 * 2 ^ (2 * k) - 3 ^ k - 2 * 2 ^ k + 2) -
        N * (2 ^ (2 * k) - 3 ^ k + 2 * 2 ^ k) + 2 ^ k * r := by
    refine Nat.cast_injective (R := ℤ) ?_
    rw [hint, Nat.cast_add, Nat.cast_sub hN_le, Nat.cast_mul, Nat.cast_mul]
    congr 1; congr 1
    · congr 1
      rw [Nat.cast_add, Nat.cast_sub (by omega : 2 * 2 ^ k ≤ 2 * 2 ^ (2 * k) - 3 ^ k),
        Nat.cast_sub (by omega : 3 ^ k ≤ 2 * 2 ^ (2 * k))]
      push_cast; ring
    · congr 1; rw [Nat.cast_add, Nat.cast_sub h3_le_2k]; push_cast; ring
  have hdiv : (wienerIndex (nonzeroCleanGraph (ZMod n))).toNat =
      (N ^ 2 * (2 * 2 ^ (2 * k) - 3 ^ k - 2 * 2 ^ k + 2) -
        N * (2 ^ (2 * k) - 3 ^ k + 2 * 2 ^ k) + 2 ^ k * r) / 2 := by omega
  rw [hw, ENat.toNat_natCast] at hdiv
  rw [hw, hdiv]

/-- At $k = 2$, Theorem 3.1(2) specializes to
$W(Cl_2(\mathbb{Z}_n)) = \frac{1}{2}(17\phi(n)^2 - 15\phi(n) + 4r)$, matching the paper's
expression identically. -/
theorem wienerIndex_nonzeroCleanGraph_zmod_of_two_primeFactors (n : ℕ) [NeZero n]
    (hk : n.primeFactors.card = 2) :
    wienerIndex (nonzeroCleanGraph (ZMod n)) =
      Nat.cast ((17 * Nat.totient n ^ 2 - 15 * Nat.totient n +
        4 * Fintype.card (SelfInvUnits (ZMod n))) / 2) := by
  rw [wienerIndex_nonzeroCleanGraph_zmod n (by omega), hk]
  ring_nf

end PairCountingForConnectedZMod

section CorollariesExamplesAndTables

/-- **Corollary 3.1(1)**: for distinct primes $p \neq q$,
$$W(Cl_2(\mathbb{Z}_{pq})) = \begin{cases}
  \frac{17((p-1)(q-1))^2 - 15(p-1)(q-1) + 16}{2} & \text{if } p \neq 2 \text{ and } q \neq 2, \\
  \frac{17((p-1)(q-1))^2 - 15(p-1)(q-1) + 8}{2} & \text{if } p = 2 \text{ or } q = 2.
\end{cases}$$ -/
theorem wienerIndex_nonzeroCleanGraph_zmod_mul_two_primes {p q : ℕ} [NeZero (p * q)]
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    wienerIndex (nonzeroCleanGraph (ZMod (p * q))) =
      if p ≠ 2 ∧ q ≠ 2 then
        Nat.cast ((17 * ((p - 1) * (q - 1)) ^ 2 - 15 * ((p - 1) * (q - 1)) + 16) / 2)
      else
        Nat.cast ((17 * ((p - 1) * (q - 1)) ^ 2 - 15 * ((p - 1) * (q - 1)) + 8) / 2) := by
  classical
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hpf : (p * q).primeFactors = {p, q} := by
    rw [Nat.Coprime.primeFactors_mul hcop, hp.primeFactors, hq.primeFactors]
    ext x
    simp
  have hk : (p * q).primeFactors.card = 2 := by
    rw [hpf, Finset.card_pair hpq]
  have htot : Nat.totient (p * q) = (p - 1) * (q - 1) := by
    rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.totient_prime hq]
  rw [wienerIndex_nonzeroCleanGraph_zmod_of_two_primeFactors (p * q) hk, htot]
  by_cases h2 : p ≠ 2 ∧ q ≠ 2
  · simp only [ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot h2))]
    have hfac2 : (p * q).factorization 2 = 0 := by
      refine Finsupp.notMem_support_iff.mp ?_
      rw [Nat.support_factorization, hpf]
      simp [h2.1.symm, h2.2.symm]
    have herase : (p * q).primeFactors.erase 2 = {p, q} := by
      rw [hpf]
      refine Finset.erase_eq_of_notMem ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h2.1.symm, h2.2.symm⟩
    have hr : Fintype.card (SelfInvUnits (ZMod (p * q))) = 4 := by
      rw [card_selfInvUnits_zmod (p * q), hfac2, herase, Finset.card_pair hpq]
      norm_num
    rw [hr]
  · simp only [ite_eq_right_iff.mpr (fun hpos ↦ False.elim (h2 hpos))]
    have hfac2 : (p * q).factorization 2 = 1 := by
      rw [Nat.factorization_mul hp.ne_zero hq.ne_zero, Finsupp.add_apply]
      rcases not_and_or.mp h2 with hp2 | hq2
      · push Not at hp2
        subst hp2
        have hq_ne2 : q ≠ 2 := hpq.symm
        rw [Nat.Prime.factorization_self Nat.prime_two,
          Finsupp.notMem_support_iff.mp (by simp [hq.primeFactors, hq_ne2.symm])]
        simp
      · push Not at hq2
        subst hq2
        rw [Finsupp.notMem_support_iff.mp (by simp [hp.primeFactors, hpq.symm]),
          Nat.Prime.factorization_self Nat.prime_two]
    have herase : ((p * q).primeFactors.erase 2).card = 1 := by
      have h2_mem : 2 ∈ ({p, q} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hnot
        push Not at hnot
        exact h2 ⟨hnot.1.symm, hnot.2.symm⟩
      rw [hpf, Finset.card_erase_of_mem h2_mem, Finset.card_pair hpq]
    have hr : Fintype.card (SelfInvUnits (ZMod (p * q))) = 2 := by
      rw [card_selfInvUnits_zmod (p * q), hfac2, herase]
      norm_num
    rw [hr]

/-- **Corollary 3.1(2) (repaired for $k = 3$)**: for pairwise distinct primes $p, q, r$,
$$W(Cl_2(\mathbb{Z}_{pqr})) = \begin{cases}
  \frac{87((p-1)(q-1)(r-1))^2 - 53(p-1)(q-1)(r-1) + 64}{2} & \text{if } 2 \notin \{p, q, r\}, \\
  \frac{87((p-1)(q-1)(r-1))^2 - 53(p-1)(q-1)(r-1) + 32}{2} & \text{if } 2 \in \{p, q, r\}.
\end{cases}$$ -/
theorem wienerIndex_nonzeroCleanGraph_zmod_mul_three_primes {p q r : ℕ} [NeZero (p * q * r)]
    (hp : p.Prime) (hq : q.Prime) (hrp : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    wienerIndex (nonzeroCleanGraph (ZMod (p * q * r))) =
      if p ≠ 2 ∧ q ≠ 2 ∧ r ≠ 2 then
        Nat.cast ((87 * ((p - 1) * (q - 1) * (r - 1)) ^ 2 -
          53 * ((p - 1) * (q - 1) * (r - 1)) + 64) / 2)
      else
        Nat.cast ((87 * ((p - 1) * (q - 1) * (r - 1)) ^ 2 -
          53 * ((p - 1) * (q - 1) * (r - 1)) + 32) / 2) := by
  classical
  have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hcop_pqr : Nat.Coprime (p * q) r :=
    Nat.Coprime.mul_left ((Nat.coprime_primes hp hrp).mpr hpr) ((Nat.coprime_primes hq hrp).mpr hqr)
  have hpf : (p * q * r).primeFactors = {p, q, r} := by
    rw [Nat.Coprime.primeFactors_mul hcop_pqr, Nat.Coprime.primeFactors_mul hcop_pq,
      hp.primeFactors, hq.primeFactors, hrp.primeFactors]
    ext x
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
    tauto
  have hk : (p * q * r).primeFactors.card = 3 := by
    rw [hpf, Finset.card_insert_of_notMem (by simp [hpq, hpr]),
      Finset.card_pair hqr]
  have htot : Nat.totient (p * q * r) = (p - 1) * (q - 1) * (r - 1) := by
    rw [Nat.totient_mul hcop_pqr, Nat.totient_mul hcop_pq, Nat.totient_prime hp,
      Nat.totient_prime hq, Nat.totient_prime hrp]
  rw [wienerIndex_nonzeroCleanGraph_zmod (p * q * r) (by omega), hk, htot]
  by_cases h2 : p ≠ 2 ∧ q ≠ 2 ∧ r ≠ 2
  · simp only [ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot h2))]
    have hfac2 : (p * q * r).factorization 2 = 0 := by
      refine Finsupp.notMem_support_iff.mp ?_
      rw [Nat.support_factorization, hpf]
      simp [h2.1.symm, h2.2.1.symm, h2.2.2.symm]
    have herase : (p * q * r).primeFactors.erase 2 = {p, q, r} := by
      rw [hpf]
      refine Finset.erase_eq_of_notMem ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h2.1.symm, h2.2.1.symm, h2.2.2.symm⟩
    have hcard_r : Fintype.card (SelfInvUnits (ZMod (p * q * r))) = 8 := by
      rw [card_selfInvUnits_zmod (p * q * r), hfac2, herase,
        Finset.card_insert_of_notMem (by simp [hpq, hpr]), Finset.card_pair hqr]
      norm_num
    rw [hcard_r]
    ring_nf
  · simp only [ite_eq_right_iff.mpr (fun hpos ↦ False.elim (h2 hpos))]
    have h2_mem : 2 ∈ ({p, q, r} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hnot
      push Not at hnot
      exact h2 ⟨hnot.1.symm, hnot.2.1.symm, hnot.2.2.symm⟩
    have herase_card : ((p * q * r).primeFactors.erase 2).card = 2 := by
      rw [hpf, Finset.card_erase_of_mem h2_mem,
        Finset.card_insert_of_notMem (by simp [hpq, hpr]), Finset.card_pair hqr]
    have hfac2 : (p * q * r).factorization 2 = 1 := by
      rw [Nat.factorization_mul (mul_ne_zero hp.ne_zero hq.ne_zero) hrp.ne_zero,
        Nat.factorization_mul hp.ne_zero hq.ne_zero, Finsupp.add_apply, Finsupp.add_apply]
      rcases Finset.mem_insert.mp h2_mem with rfl | hqr_mem
      · rw [Nat.Prime.factorization_self Nat.prime_two,
          Finsupp.notMem_support_iff.mp (by simp [hq.primeFactors, hpq]),
          Finsupp.notMem_support_iff.mp (by simp [hrp.primeFactors, hpr])]
        simp
      · rcases Finset.mem_insert.mp hqr_mem with rfl | hr_mem
        · rw [Finsupp.notMem_support_iff.mp (by simp [hp.primeFactors, hpq.symm]),
            Nat.Prime.factorization_self Nat.prime_two,
            Finsupp.notMem_support_iff.mp (by simp [hrp.primeFactors, hqr])]
          simp
        · rw [Finset.mem_singleton] at hr_mem
          subst hr_mem
          rw [Finsupp.notMem_support_iff.mp (by simp [hp.primeFactors, hpr.symm]),
            Finsupp.notMem_support_iff.mp (by simp [hq.primeFactors, hqr.symm]),
            Nat.Prime.factorization_self Nat.prime_two]
          simp
    have hcard_r : Fintype.card (SelfInvUnits (ZMod (p * q * r))) = 4 := by
      rw [card_selfInvUnits_zmod (p * q * r), hfac2, herase_card]
      norm_num
    rw [hcard_r]
    ring_nf

private lemma wienerIndex_nonzeroCleanGraph_zmod_two_pow_mul_odd_primePow
    {a q b : ℕ} [NeZero (2 ^ a * q ^ b)] (ha : 1 ≤ a) (hq : q.Prime) (hq2 : q ≠ 2) (hb : 1 ≤ b) :
    wienerIndex (nonzeroCleanGraph (ZMod (2 ^ a * q ^ b))) =
      Nat.cast ((17 * (2 ^ (a - 1) * q ^ (b - 1) * (q - 1)) ^ 2 -
        15 * (2 ^ (a - 1) * q ^ (b - 1) * (q - 1)) +
        4 * ((if a ≤ 1 then 1 else if a = 2 then 2 else 4) * 2)) / 2) := by
  classical
  have hcop2q : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr hq2.symm
  have hcop : Nat.Coprime (2 ^ a) (q ^ b) := hcop2q.pow a b
  have hpf : (2 ^ a * q ^ b).primeFactors = {2, q} := by
    rw [Nat.Coprime.primeFactors_mul hcop, Nat.primeFactors_pow _ (by omega),
      Nat.primeFactors_pow _ (by omega), Nat.Prime.primeFactors Nat.prime_two, hq.primeFactors]
    ext x; simp
  have hk : (2 ^ a * q ^ b).primeFactors.card = 2 := by rw [hpf, Finset.card_pair hq2.symm]
  have htot : Nat.totient (2 ^ a * q ^ b) = 2 ^ (a - 1) * q ^ (b - 1) * (q - 1) := by
    rw [Nat.totient_mul hcop, Nat.totient_prime_pow Nat.prime_two ha,
      Nat.totient_prime_pow hq hb]; ring
  have hfac2 : (2 ^ a * q ^ b).factorization 2 = a := by
    rw [Nat.factorization_mul (pow_ne_zero a (by norm_num)) (pow_ne_zero b hq.ne_zero),
      Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Finsupp.notMem_support_iff.mp
        (by rw [Nat.support_factorization, Nat.primeFactors_pow _ (by omega), hq.primeFactors]
            simp [hq2.symm]),
      add_zero]
  have herase : ((2 ^ a * q ^ b).primeFactors.erase 2).card = 1 := by
    rw [hpf, Finset.card_erase_of_mem (Finset.mem_insert_self 2 {q}), Finset.card_pair hq2.symm]
  have hr : Fintype.card (SelfInvUnits (ZMod (2 ^ a * q ^ b))) =
      (if a ≤ 1 then 1 else if a = 2 then 2 else 4) * 2 := by
    rw [card_selfInvUnits_zmod (2 ^ a * q ^ b), hfac2, herase, pow_one]
  rw [wienerIndex_nonzeroCleanGraph_zmod_of_two_primeFactors (2 ^ a * q ^ b) hk, htot, hr]

/-- **Example 3.1**: $W(Cl_2(\mathbb{Z}_{15})) = 492$. -/
theorem wienerIndex_nonzeroCleanGraph_zmod_fifteen :
    wienerIndex (nonzeroCleanGraph (ZMod 15)) = 492 := by
  have h := wienerIndex_nonzeroCleanGraph_zmod_mul_two_primes (p := 3) (q := 5)
    (by decide) (by decide) (by decide)
  norm_num at h; exact h

private lemma wienerIndex_nonzeroCleanGraph_table1_row (n : ℕ) [NeZero n] {k m : ℕ}
    (hk : n.primeFactors.card = k) (hk2 : 2 ≤ k) (hfac : n.factorization 2 = m) (hm : m ≤ 1) :
    wienerIndex (nonzeroCleanGraph (ZMod n)) =
      Nat.cast ((Nat.totient n ^ 2 * (2 * 2 ^ (2 * k) - 3 ^ k - 2 * 2 ^ k + 2) -
        Nat.totient n * (2 ^ (2 * k) - 3 ^ k + 2 * 2 ^ k) + 2 ^ k * 2 ^ (k - m)) / 2) := by
  have hr : Fintype.card (SelfInvUnits (ZMod n)) = 2 ^ (k - m) := by
    rw [card_selfInvUnits_zmod n, hfac]
    simp only [hm, ↓reduceIte, one_mul]
    congr 1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
    · have hnot2 : 2 ∉ n.primeFactors :=
        Nat.support_factorization n ▸ Finsupp.notMem_support_iff.mpr hfac
      rw [Finset.erase_eq_of_notMem hnot2, hk, Nat.sub_zero]
    · have h2 : 2 ∈ n.primeFactors :=
        Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr (by rw [hfac]; decide)
      rw [Finset.card_erase_of_mem h2, hk]
  rw [wienerIndex_nonzeroCleanGraph_zmod n (by omega), hk, hr]

/-- **Table 1 (, repaired for $k \ge 3$)**: exact closed-form expressions for
$W(Cl_2(\mathbb{Z}_n))$ across all ten rows ($k \in \{2, 3, 4, 5, 6\}$ for $2^1 \parallel n$ and
$2 \nmid n$), with $x = \phi(n)$. -/
theorem wienerIndex_nonzeroCleanGraph_table1_values (n : ℕ) [NeZero n] :
    (n.factorization 2 = 1 → n.primeFactors.card = 2 →
      wienerIndex (nonzeroCleanGraph (ZMod n)) =
        Nat.cast ((17 * Nat.totient n ^ 2 - 15 * Nat.totient n + 8) / 2)) ∧
    (n.factorization 2 = 1 → n.primeFactors.card = 3 →
      wienerIndex (nonzeroCleanGraph (ZMod n)) =
        Nat.cast ((87 * Nat.totient n ^ 2 - 53 * Nat.totient n + 32) / 2)) ∧
    (n.factorization 2 = 1 → n.primeFactors.card = 4 →
      wienerIndex (nonzeroCleanGraph (ZMod n)) =
        Nat.cast ((401 * Nat.totient n ^ 2 - 207 * Nat.totient n + 128) / 2)) ∧
    (n.factorization 2 = 1 → n.primeFactors.card = 5 →
      wienerIndex (nonzeroCleanGraph (ZMod n)) =
        Nat.cast ((1743 * Nat.totient n ^ 2 - 845 * Nat.totient n + 512) / 2)) ∧
    (n.factorization 2 = 1 → n.primeFactors.card = 6 →
      wienerIndex (nonzeroCleanGraph (ZMod n)) =
        Nat.cast ((7337 * Nat.totient n ^ 2 - 3495 * Nat.totient n + 2048) / 2)) ∧
    (n.factorization 2 = 0 → n.primeFactors.card = 2 →
      wienerIndex (nonzeroCleanGraph (ZMod n)) =
        Nat.cast ((17 * Nat.totient n ^ 2 - 15 * Nat.totient n + 16) / 2)) ∧
    (n.factorization 2 = 0 → n.primeFactors.card = 3 →
      wienerIndex (nonzeroCleanGraph (ZMod n)) =
        Nat.cast ((87 * Nat.totient n ^ 2 - 53 * Nat.totient n + 64) / 2)) ∧
    (n.factorization 2 = 0 → n.primeFactors.card = 4 →
      wienerIndex (nonzeroCleanGraph (ZMod n)) =
        Nat.cast ((401 * Nat.totient n ^ 2 - 207 * Nat.totient n + 256) / 2)) ∧
    (n.factorization 2 = 0 → n.primeFactors.card = 5 →
      wienerIndex (nonzeroCleanGraph (ZMod n)) =
        Nat.cast ((1743 * Nat.totient n ^ 2 - 845 * Nat.totient n + 1024) / 2)) ∧
    (n.factorization 2 = 0 → n.primeFactors.card = 6 →
      wienerIndex (nonzeroCleanGraph (ZMod n)) =
        Nat.cast ((7337 * Nat.totient n ^ 2 - 3495 * Nat.totient n + 4096) / 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hf hk
    have h := wienerIndex_nonzeroCleanGraph_table1_row n hk (by omega) hf (by omega)
    ring_nf at h ⊢; exact h
  · intro hf hk
    have h := wienerIndex_nonzeroCleanGraph_table1_row n hk (by omega) hf (by omega)
    ring_nf at h ⊢; exact h
  · intro hf hk
    have h := wienerIndex_nonzeroCleanGraph_table1_row n hk (by omega) hf (by omega)
    ring_nf at h ⊢; exact h
  · intro hf hk
    have h := wienerIndex_nonzeroCleanGraph_table1_row n hk (by omega) hf (by omega)
    ring_nf at h ⊢; exact h
  · intro hf hk
    have h := wienerIndex_nonzeroCleanGraph_table1_row n hk (by omega) hf (by omega)
    ring_nf at h ⊢; exact h
  · intro hf hk
    have h := wienerIndex_nonzeroCleanGraph_table1_row n hk (by omega) hf (by omega)
    ring_nf at h ⊢; exact h
  · intro hf hk
    have h := wienerIndex_nonzeroCleanGraph_table1_row n hk (by omega) hf (by omega)
    ring_nf at h ⊢; exact h
  · intro hf hk
    have h := wienerIndex_nonzeroCleanGraph_table1_row n hk (by omega) hf (by omega)
    ring_nf at h ⊢; exact h
  · intro hf hk
    have h := wienerIndex_nonzeroCleanGraph_table1_row n hk (by omega) hf (by omega)
    ring_nf at h ⊢; exact h
  · intro hf hk
    have h := wienerIndex_nonzeroCleanGraph_table1_row n hk (by omega) hf (by omega)
    ring_nf at h ⊢; exact h

/-- **Table 2 (, corrected for $4 \mid n$)**: exact Wiener indices of
$Cl_2(\mathbb{Z}_n)$ for $n \in \{6, 10, 12, 14, 18, 20, 22, 24, 26, 36\}$. (Table 2 in the
source erroneously assigns the $2^1 \parallel n$ ($r = 2$) values $110, 488, 488, 1138$ to
$n = 12, 20, 24, 36$, whose true values are $114, 492, 500, 1142$.) -/
theorem wienerIndex_nonzeroCleanGraph_table2_values :
    wienerIndex (nonzeroCleanGraph (ZMod 6)) = 23 ∧
    wienerIndex (nonzeroCleanGraph (ZMod 10)) = 110 ∧
    wienerIndex (nonzeroCleanGraph (ZMod 12)) = 114 ∧
    wienerIndex (nonzeroCleanGraph (ZMod 14)) = 265 ∧
    wienerIndex (nonzeroCleanGraph (ZMod 18)) = 265 ∧
    wienerIndex (nonzeroCleanGraph (ZMod 20)) = 492 ∧
    wienerIndex (nonzeroCleanGraph (ZMod 22)) = 779 ∧
    wienerIndex (nonzeroCleanGraph (ZMod 24)) = 500 ∧
    wienerIndex (nonzeroCleanGraph (ZMod 26)) = 1138 ∧
    wienerIndex (nonzeroCleanGraph (ZMod 36)) = 1142 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := wienerIndex_nonzeroCleanGraph_zmod_mul_two_primes (p := 2) (q := 3)
      (by decide) (by decide) (by decide); norm_num at h; exact h
  · have h := wienerIndex_nonzeroCleanGraph_zmod_mul_two_primes (p := 2) (q := 5)
      (by decide) (by decide) (by decide); norm_num at h; exact h
  · have h := wienerIndex_nonzeroCleanGraph_zmod_two_pow_mul_odd_primePow (a := 2) (q := 3) (b := 1)
      (by decide) (by decide) (by decide) (by decide); norm_num at h; exact h
  · have h := wienerIndex_nonzeroCleanGraph_zmod_mul_two_primes (p := 2) (q := 7)
      (by decide) (by decide) (by decide); norm_num at h; exact h
  · have h := wienerIndex_nonzeroCleanGraph_zmod_two_pow_mul_odd_primePow (a := 1) (q := 3) (b := 2)
      (by decide) (by decide) (by decide) (by decide); norm_num at h; exact h
  · have h := wienerIndex_nonzeroCleanGraph_zmod_two_pow_mul_odd_primePow (a := 2) (q := 5) (b := 1)
      (by decide) (by decide) (by decide) (by decide); norm_num at h; exact h
  · have h := wienerIndex_nonzeroCleanGraph_zmod_mul_two_primes (p := 2) (q := 11)
      (by decide) (by decide) (by decide); norm_num at h; exact h
  · have h := wienerIndex_nonzeroCleanGraph_zmod_two_pow_mul_odd_primePow (a := 3) (q := 3) (b := 1)
      (by decide) (by decide) (by decide) (by decide); norm_num at h; exact h
  · have h := wienerIndex_nonzeroCleanGraph_zmod_mul_two_primes (p := 2) (q := 13)
      (by decide) (by decide) (by decide); norm_num at h; exact h
  · have h := wienerIndex_nonzeroCleanGraph_zmod_two_pow_mul_odd_primePow (a := 2) (q := 3) (b := 2)
      (by decide) (by decide) (by decide) (by decide); norm_num at h; exact h

/-- **Figure 3 remark**: $14$ is a nontotient, i.e. there is no $n \in \mathbb{N}$ with
$\phi(n) = 14$. -/
theorem nontotient_fourteen : ∀ n : ℕ, Nat.totient n ≠ 14 := by
  intro n h
  have hn : n ≠ 0 := fun hn0 ↦ by simp [hn0] at h
  have hp23 : ∀ p ∈ n.primeFactors, p = 2 ∨ p = 3 := by
    intro p hp_mem
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hdvd_tot : p - 1 ∣ Nat.totient n := by
      rw [Nat.totient_eq_prod_factorization hn]
      exact dvd_trans (dvd_mul_left (p - 1) _) (Finset.dvd_prod_of_mem _ hp_mem)
    rw [h] at hdvd_tot
    have hle : p - 1 ≤ 14 := Nat.le_of_dvd (by norm_num) hdvd_tot
    have hp2 : 2 ≤ p := hp.two_le
    have hp15 : p ≤ 15 := by omega
    interval_cases p <;> first
      | exact absurd hp (by decide)
      | exact absurd hdvd_tot (by decide)
      | decide
  have h7_dvd : 7 ∣ n.factorization.prod fun p k ↦ p ^ (k - 1) * (p - 1) := by
    rw [← Nat.totient_eq_prod_factorization hn, h]; norm_num
  have hcop : Nat.Coprime 7 (n.factorization.prod fun p k ↦ p ^ (k - 1) * (p - 1)) :=
    Nat.Coprime.prod_right fun p hp_mem ↦ Nat.prime_seven.coprime_iff_not_dvd.mpr fun hp_dvd ↦ by
      have hp_pf : p ∈ n.primeFactors := Nat.support_factorization n ▸ hp_mem
      rcases Nat.prime_seven.dvd_mul.mp hp_dvd with hp_pow | hp_sub
      · have h7p : 7 ∣ p := Nat.prime_seven.dvd_of_dvd_pow hp_pow
        rcases hp23 p hp_pf with rfl | rfl <;> norm_num at h7p
      · rcases hp23 p hp_pf with rfl | rfl <;> norm_num at hp_sub
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨7, Nat.prime_seven, dvd_rfl, h7_dvd⟩) hcop

end CorollariesExamplesAndTables

end Papers.arxiv_2301_09433
