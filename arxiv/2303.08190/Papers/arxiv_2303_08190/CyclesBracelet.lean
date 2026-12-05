module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. C. Brewster, C. M. Mynhardt, L. E.
   Teshima, "The $i$-Graphs of Paths and Cycles", arXiv:2303.08190,
   https://arxiv.org/abs/2303.08190. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08190.IndepDomNumbers

/-!
# Cycle $i$-Graphs for $n \equiv 1 \pmod 3$ and Bracelet Graphs

Formalization of Section 3.2 of Brewster, Mynhardt, and Teshima,
*The $i$-Graphs of Paths and Cycles* (`arXiv:2303.08190`), proved under standard Lean axioms:

- **Doubly-dominated vertices & Observation 3.4**: characterization of
  `doublyDomVertices X.carrier` for every $i$-set $X$ of $C_{3k+1}$ (`1 ≤ k`), the explicit
  equivalence `indepDomSetCycleEquivBracelet` with `BraceletVertex k`, and distinctness of the
  two doubly-dominated neighbor pairs for `2 ≤ k`.
- **Lemma 3.3**: explicit graph isomorphism
  `cycleModOneIGraphIsoBracelet : iGraph (cycleGraph (3 * k + 1)) ≃g braceletGraph k` (`1 ≤ k`).
- **Lemma 3.5 & Lemma 3.6**: degree `2` or
  `4` for `2 ≤ k`, plus exact Type 1 (`2 ≤ k`) and Type 2 neighbor descriptions.
- **Counterexamples at $k = 1$ ($C_4$) & Figures 6–10 checks**: isomorphism
  $\mathfrak{B}_1 \cong \overline{K_2}$, degree `0` in $\mathscr{I}(C_4)$, refutation of the
  unrestricted degree-`2` / Type 1 neighbor claim at $k = 1$, $C_{13}$ adjacency
  $\langle 0, 2 \rangle \sim \langle 0, 5 \rangle$, and vertex counts of
  $\mathfrak{B}_2, \dots, \mathfrak{B}_5$.

## Formalization Notes

At $k = 1$ ($C_4$), $\mathscr{I}(C_4) \cong \mathfrak{B}_1 \cong \overline{K_2}$ has two
isolated vertices of degree `0`, and $\{j - 1, j + 1\} = \{\ell - 1, \ell + 1\} = \{1, 3\}$
for $j = 0, \ell = 2$, so Lemma 3.5 (`lem:i:Fdegree`), Lemma 3.6(i) (`lem:i:bkNeigh`), and the
distinctness of neighbor pairs in Observation 3.4 (`obs:i:2ver`) require $2 \le k$ (proved
explicitly via `braceletGraph_one_iso_bot`, `iGraph_cycleGraph_four_degree_zero`, and
`cycleGraph_four_type1_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2303_08190

open SimpleGraph

/-! ### 1. Doubly-Dominated Vertices and Bracelet Construction -/

section DoublyDominated

/-- Vertices outside `S` on the `n`-cycle that are adjacent to both `v - 1` and `v + 1` in `S`. -/
def doublyDomVertices {n : ℕ} [NeZero n] (S : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun v ↦ v ∉ S ∧ v - 1 ∈ S ∧ v + 1 ∈ S

/-- Definitional unfolding of `doublyDomVertices`. -/
lemma doublyDomVertices_def {n : ℕ} [NeZero n] (S : Finset (Fin n)) :
    doublyDomVertices S = Finset.univ.filter fun v ↦ v ∉ S ∧ v - 1 ∈ S ∧ v + 1 ∈ S :=
  rfl

/-- Membership characterization for `doublyDomVertices S`. -/
@[simp]
lemma mem_doublyDomVertices {n : ℕ} [NeZero n] {S : Finset (Fin n)} {v : Fin n} :
    v ∈ doublyDomVertices S ↔ v ∉ S ∧ v - 1 ∈ S ∧ v + 1 ∈ S := by
  simp [doublyDomVertices]

private lemma isBraceletPair_iff_exists_step {k : ℕ} {a b : Fin (3 * k + 1)} :
    isBraceletPair k s(a, b) ↔ ∃ s : Fin k, (b - a).val = 3 * s.val + 2 := by
  constructor
  · rintro ⟨j, s, h⟩
    have hs := s.isLt
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨s, ?_⟩
      rw [add_sub_cancel_left]
    · refine ⟨⟨k - 1 - s.val, by omega⟩, ?_⟩
      rw [sub_add_eq_sub_sub, sub_self, zero_sub, Fin.val_neg']
      have hmod : (⟨3 * s.val + 2, by omega⟩ : Fin (3 * k + 1)).val = 3 * s.val + 2 := rfl
      rw [hmod, Nat.mod_eq_of_lt (by omega)]
      dsimp only
      omega
  · rintro ⟨s, hs⟩
    have hlt := s.isLt
    refine ⟨a, s, ?_⟩
    have hsub : b - a = ⟨3 * s.val + 2, by omega⟩ := Fin.ext hs
    rw [← sub_eq_iff_eq_add'.mp hsub]

/-- Underlying `Finset (Fin (3 * k + 1))` associated to a bracelet vertex `p : BraceletVertex k`.
-/
def braceletToFinset (k : ℕ) (p : BraceletVertex k) : Finset (Fin (3 * k + 1)) :=
  let aux (a b : Fin (3 * k + 1)) : Finset (Fin (3 * k + 1)) :=
    Finset.univ.filter fun v ↦
      ((v - a).val < (b - a).val ∧ (v - a).val % 3 = 1) ∨
        ((b - a).val < (v - a).val ∧ (v - a).val % 3 = 0)
  have hsymm (a b : Fin (3 * k + 1)) :
      (if isBraceletPair k s(a, b) then aux a b else ∅) =
        if isBraceletPair k s(b, a) then aux b a else ∅ := by
    have hswap : s(a, b) = s(b, a) := Sym2.eq_swap
    split_ifs with h1 h2 h2
    · obtain ⟨s, hs⟩ := isBraceletPair_iff_exists_step.mp h1
      have hslt := s.isLt
      have hab : (a - b).val = 3 * k + 1 - (3 * s.val + 2) := by
        rw [← neg_sub b a, Fin.val_neg', hs, Nat.mod_eq_of_lt (by omega)]
      ext v
      simp only [aux, Finset.mem_filter, Finset.mem_univ, true_and]
      have hvb : v - b = (v - a) - (b - a) := by rw [sub_sub_sub_cancel_right]
      by_cases hle : b - a ≤ v - a
      · have hval : (v - b).val = (v - a).val - (b - a).val := by
          rw [hvb, Fin.sub_val_of_le hle]
        have hle' : (b - a).val ≤ (v - a).val := hle
        have hlt := (v - a).isLt
        rw [hval, hs, hab]
        omega
      · have hlt : v - a < b - a := lt_of_not_ge hle
        have hval : (v - b).val = 3 * k + 1 + (v - a).val - (b - a).val := by
          rw [hvb, Fin.coe_sub_iff_lt.mpr hlt]
        have hlt' : (v - a).val < (b - a).val := hlt
        rw [hval, hs, hab]
        omega
    · exact absurd (hswap ▸ h1) h2
    · exact absurd (hswap.symm ▸ h2) h1
    · rfl
  Sym2.lift ⟨fun a b ↦ if isBraceletPair k s(a, b) then aux a b else ∅, hsymm⟩ p.1

/-- Membership characterization of `braceletToFinset k p` relative to an ordered representative
`s(j, l)` of `p.1`. -/
lemma mem_braceletToFinset_of_eq {k : ℕ} {p : BraceletVertex k} {j l v : Fin (3 * k + 1)}
    (hp : p.1 = s(j, l)) :
    v ∈ braceletToFinset k p ↔
      ((v - j).val < (l - j).val ∧ (v - j).val % 3 = 1) ∨
        ((l - j).val < (v - j).val ∧ (v - j).val % 3 = 0) := by
  have hmem : isBraceletPair k s(j, l) := hp ▸ p.2
  rw [braceletToFinset, hp, Sym2.lift_mk]
  dsimp only
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem h)]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Explicit union formula for `braceletToFinset k p` when `p.1 = s(j, j + (3 * s + 2))`. -/
theorem braceletToFinset_eq_union {k : ℕ} {p : BraceletVertex k} {j : Fin (3 * k + 1)}
    {s : Fin k} (hp : p.1 = s(j, j + ⟨3 * s.val + 2, by have h := s.isLt; omega⟩)) :
    braceletToFinset k p =
      ((Finset.range (s.val + 1)).image fun t ↦ j + ⟨(1 + 3 * t) % (3 * k + 1),
        Nat.mod_lt _ (Nat.succ_pos _)⟩) ∪
      ((Finset.range (k - s.val)).image fun t ↦ j + ⟨(3 * s.val + 3 + 3 * t) % (3 * k + 1),
        Nat.mod_lt _ (Nat.succ_pos _)⟩) := by
  have hslt := s.isLt
  have hstep : ((j + ⟨3 * s.val + 2, by omega⟩) - j).val = 3 * s.val + 2 := by
    rw [add_sub_cancel_left]
  ext v
  rw [mem_braceletToFinset_of_eq hp, hstep, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  simp only [Finset.mem_range]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · left
      refine ⟨(v - j).val / 3, by omega, ?_⟩
      have hlt : 1 + 3 * ((v - j).val / 3) < 3 * k + 1 := by omega
      have hfin : (⟨(1 + 3 * ((v - j).val / 3)) % (3 * k + 1),
          Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (3 * k + 1)) = v - j := by
        apply Fin.ext; dsimp; rw [Nat.mod_eq_of_lt hlt]; omega
      rw [hfin, add_sub_cancel]
    · right
      have hvlt := (v - j).isLt
      refine ⟨((v - j).val - (3 * s.val + 3)) / 3, by omega, ?_⟩
      have hlt : 3 * s.val + 3 + 3 * (((v - j).val - (3 * s.val + 3)) / 3) < 3 * k + 1 := by
        omega
      have hfin : (⟨(3 * s.val + 3 + 3 * (((v - j).val - (3 * s.val + 3)) / 3)) %
          (3 * k + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (3 * k + 1)) = v - j := by
        apply Fin.ext; dsimp; rw [Nat.mod_eq_of_lt hlt]; omega
      rw [hfin, add_sub_cancel]
  · rintro (⟨t, ht, hvt⟩ | ⟨t, ht, hvt⟩)
    · left
      have hlt : 1 + 3 * t < 3 * k + 1 := by omega
      have hsub : v - j = ⟨1 + 3 * t, hlt⟩ := by
        rw [← hvt, add_sub_cancel_left]
        exact Fin.ext (by dsimp; exact Nat.mod_eq_of_lt hlt)
      rw [hsub]
      dsimp
      omega
    · right
      have hlt : 3 * s.val + 3 + 3 * t < 3 * k + 1 := by omega
      have hsub : v - j = ⟨3 * s.val + 3 + 3 * t, hlt⟩ := by
        rw [← hvt, add_sub_cancel_left]
        exact Fin.ext (by dsimp; exact Nat.mod_eq_of_lt hlt)
      rw [hsub]
      dsimp
      omega

/-- Cardinality of `braceletToFinset k p` equals `k + 1`. -/
theorem card_braceletToFinset {k : ℕ} (p : BraceletVertex k) :
    (braceletToFinset k p).card = k + 1 := by
  obtain ⟨j, s, hp⟩ := p.2
  have hslt := s.isLt
  have hstep : ((j + ⟨3 * s.val + 2, by omega⟩) - j).val = 3 * s.val + 2 := by
    rw [add_sub_cancel_left]
  let e : Fin (k + 1) ≃ {v : Fin (3 * k + 1) // v ∈ braceletToFinset k p} :=
    { toFun := fun t ↦
        ⟨j + ⟨if t.val ≤ s.val then 1 + 3 * t.val else 3 * t.val,
            by have := t.isLt; split_ifs <;> omega⟩, by
          rw [mem_braceletToFinset_of_eq hp, hstep, add_sub_cancel_left]
          dsimp
          split_ifs <;> omega⟩
      invFun := fun v ↦ ⟨(v.1 - j).val / 3, by have := (v.1 - j).isLt; omega⟩
      left_inv := fun t ↦ by
        have htlt := t.isLt
        apply Fin.ext
        dsimp only
        rw [add_sub_cancel_left]
        dsimp only
        split_ifs <;> omega
      right_inv := fun v ↦ by
        have hv := (mem_braceletToFinset_of_eq hp).mp v.2
        rw [hstep] at hv
        apply Subtype.ext
        dsimp only
        have hlt := (v.1 - j).isLt
        have hfin : (⟨if (v.1 - j).val / 3 ≤ s.val then 1 + 3 * ((v.1 - j).val / 3)
            else 3 * ((v.1 - j).val / 3), by split_ifs <;> omega⟩ : Fin (3 * k + 1)) =
            v.1 - j := by
          apply Fin.ext
          dsimp only
          split_ifs <;> omega
        rw [hfin, add_sub_cancel] }
  rw [← Fintype.card_coe (braceletToFinset k p), ← Fintype.card_congr e, Fintype.card_fin]

/-- For `1 ≤ k`, `braceletToFinset k p` is an independent dominating set of
`cycleGraph (3 * k + 1)`. -/
theorem braceletToFinset_isIndepDominating {k : ℕ} (hk : 1 ≤ k) (p : BraceletVertex k) :
    (cycleGraph (3 * k + 1)).IsIndepDominatingSet
      (braceletToFinset k p : Set (Fin (3 * k + 1))) := by
  obtain ⟨j, s, hp⟩ := p.2
  have hslt := s.isLt
  have hstep : ((j + ⟨3 * s.val + 2, by omega⟩) - j).val = 3 * s.val + 2 := by
    rw [add_sub_cancel_left]
  have hmem : ∀ v : Fin (3 * k + 1), v ∈ braceletToFinset k p ↔
      ((v - j).val < 3 * s.val + 2 ∧ (v - j).val % 3 = 1) ∨
        (3 * s.val + 2 < (v - j).val ∧ (v - j).val % 3 = 0) := fun v ↦ by
    rw [mem_braceletToFinset_of_eq hp, hstep]
  refine ⟨fun u hu v hv _ hadj ↦ ?_, fun u hu ↦ ?_⟩
  · rw [Finset.mem_coe, hmem] at hu hv
    rw [cycleGraph_adj'] at hadj
    have h1 : (u - v).val = ((u - j) - (v - j)).val :=
      congrArg Fin.val (sub_sub_sub_cancel_right u v j).symm
    have h2 : (v - u).val = ((v - j) - (u - j)).val :=
      congrArg Fin.val (sub_sub_sub_cancel_right v u j).symm
    have h1mod : ((u - j) - (v - j)).val = 1 →
        (v - j).val + 1 = (u - j).val ∨ ((u - j).val = 0 ∧ (v - j).val = 3 * k) := by
      intro eq1
      by_cases hle : v - j ≤ u - j
      · rw [Fin.sub_val_of_le hle] at eq1; left; omega
      · have hlt := lt_of_not_ge hle
        rw [Fin.coe_sub_iff_lt.mpr hlt] at eq1
        have := (v - j).isLt
        right; omega
    have h2mod : ((v - j) - (u - j)).val = 1 →
        (u - j).val + 1 = (v - j).val ∨ ((v - j).val = 0 ∧ (u - j).val = 3 * k) := by
      intro eq1
      by_cases hle : u - j ≤ v - j
      · rw [Fin.sub_val_of_le hle] at eq1; left; omega
      · have hlt := lt_of_not_ge hle
        rw [Fin.coe_sub_iff_lt.mpr hlt] at eq1
        have := (u - j).isLt
        right; omega
    rcases hadj with ha | ha
    · rw [h1] at ha; rcases h1mod ha with h | h <;> omega
    · rw [h2] at ha; rcases h2mod ha with h | h <;> omega
  · simp only [Finset.mem_coe, hmem, not_or, not_and] at hu
    let r := (u - j).val
    have hrlt : r < 3 * k + 1 := (u - j).isLt
    have h1 : (1 : Fin (3 * k + 1)).val = 1 := by
      rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
    have hsub1 : ((u - 1) - j).val = (r + 3 * k) % (3 * k + 1) := by
      rw [sub_right_comm]
      by_cases hr0 : r = 0
      · have huj : u - j = 0 := Fin.ext hr0
        rw [huj, zero_sub, Fin.val_neg', h1, hr0, zero_add, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
        omega
      · have hle : (1 : Fin (3 * k + 1)) ≤ u - j := by rw [Fin.le_def, h1]; omega
        rw [Fin.sub_val_of_le hle, h1]
        change r - 1 = (r + 3 * k) % (3 * k + 1)
        rw [show r + 3 * k = (3 * k + 1) + (r - 1) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)]
    have hadd1 : ((u + 1) - j).val = (r + 1) % (3 * k + 1) := by
      rw [add_sub_right_comm, Fin.val_add, h1]
    have hadj_sub : (cycleGraph (3 * k + 1)).Adj u (u - 1) := by
      rw [cycleGraph_adj']; left; rw [sub_sub_cancel]; exact h1
    have hadj_add : (cycleGraph (3 * k + 1)).Adj u (u + 1) := by
      rw [cycleGraph_adj']; right; rw [add_sub_cancel_left]; exact h1
    by_cases hlt : r < 3 * s.val + 2
    · have hmod : r % 3 = 0 ∨ r % 3 = 2 := by omega
      rcases hmod with h0 | h2
      · refine ⟨u + 1, (hmem (u + 1)).mpr (Or.inl ?_), hadj_add⟩
        rw [hadd1, Nat.mod_eq_of_lt (by omega)]; omega
      · refine ⟨u - 1, (hmem (u - 1)).mpr (Or.inl ?_), hadj_sub⟩
        rw [hsub1]
        have hrpos : 1 ≤ r := by omega
        rw [show r + 3 * k = (3 * k + 1) + (r - 1) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)]
        omega
    · have hge : 3 * s.val + 2 ≤ r := Nat.le_of_not_lt hlt
      by_cases heq : r = 3 * s.val + 2
      · refine ⟨u - 1, (hmem (u - 1)).mpr (Or.inl ?_), hadj_sub⟩
        rw [hsub1, show r + 3 * k = (3 * k + 1) + (r - 1) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)]
        omega
      · have hgt : 3 * s.val + 2 < r := by omega
        have hmod : r % 3 = 1 ∨ r % 3 = 2 := by omega
        rcases hmod with h1r | h2r
        · refine ⟨u - 1, (hmem (u - 1)).mpr (Or.inr ?_), hadj_sub⟩
          rw [hsub1, show r + 3 * k = (3 * k + 1) + (r - 1) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)]
          omega
        · refine ⟨u + 1, (hmem (u + 1)).mpr (Or.inr ?_), hadj_add⟩
          rw [hadd1, Nat.mod_eq_of_lt (by omega)]
          omega

/-- Canonical `IndepDomSet (cycleGraph (3 * k + 1))` associated to a bracelet vertex `p`
(`1 ≤ k`). -/
def braceletToIndepDomSetCycle {k : ℕ} (hk : 1 ≤ k) (p : BraceletVertex k) :
    IndepDomSet (cycleGraph (3 * k + 1)) where
  carrier := braceletToFinset k p
  isIndepDominating := braceletToFinset_isIndepDominating hk p
  card_eq := by
    rw [card_braceletToFinset, indepDominationNumber_cycleGraph (by omega)]
    omega

/-- Definitional carrier equation for `braceletToIndepDomSetCycle`. -/
@[simp]
lemma braceletToIndepDomSetCycle_carrier {k : ℕ} (hk : 1 ≤ k) (p : BraceletVertex k) :
    (braceletToIndepDomSetCycle hk p).carrier = braceletToFinset k p :=
  rfl

/-- The doubly-dominated vertices of `braceletToIndepDomSetCycle hk p` are precisely the two
elements of `p.1`. -/
theorem doublyDomVertices_braceletToIndepDomSetCycle {k : ℕ} (hk : 1 ≤ k)
    {p : BraceletVertex k} {j l : Fin (3 * k + 1)} (hp : p.1 = s(j, l)) :
    doublyDomVertices (braceletToIndepDomSetCycle hk p).carrier = {j, l} := by
  have hb := hp ▸ p.2
  obtain ⟨s, hs⟩ := isBraceletPair_iff_exists_step.mp hb
  have hslt := s.isLt
  have h1 : (1 : Fin (3 * k + 1)).val = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have hmem : ∀ v : Fin (3 * k + 1), v ∈ braceletToFinset k p ↔
      ((v - j).val < 3 * s.val + 2 ∧ (v - j).val % 3 = 1) ∨
        (3 * s.val + 2 < (v - j).val ∧ (v - j).val % 3 = 0) := fun v ↦ by
    rw [mem_braceletToFinset_of_eq hp, hs]
  ext v
  simp only [braceletToIndepDomSetCycle_carrier, mem_doublyDomVertices, hmem, Finset.mem_insert,
    Finset.mem_singleton]
  let r := (v - j).val
  have hrlt : r < 3 * k + 1 := (v - j).isLt
  have hsub1 : ((v - 1) - j).val = if r = 0 then 3 * k else r - 1 := by
    rw [sub_right_comm]
    by_cases hr0 : r = 0
    · have hvj : v - j = 0 := Fin.ext hr0
      rw [hvj, zero_sub, Fin.val_neg', h1, Nat.mod_eq_of_lt (by omega),
        ite_eq_left_iff.mpr (fun h ↦ absurd hr0 h)]
      omega
    · have hle : (1 : Fin (3 * k + 1)) ≤ v - j := by rw [Fin.le_def, h1]; omega
      rw [Fin.sub_val_of_le hle, h1, ite_eq_right_iff.mpr (fun h ↦ absurd h hr0)]
  have hadd1 : ((v + 1) - j).val = if r = 3 * k then 0 else r + 1 := by
    rw [add_sub_right_comm, Fin.val_add, h1]
    split_ifs with h3k
    · change (r + 1) % (3 * k + 1) = 0; rw [h3k, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have hlj : v = l ↔ r = 3 * s.val + 2 := by
    constructor
    · rintro rfl; exact hs
    · intro hr; exact sub_left_injective (Fin.ext (hr.trans hs.symm))
  have hvj : v = j ↔ r = 0 := by
    constructor
    · rintro rfl; simp [r]
    · intro hr; exact sub_eq_zero.mp (Fin.ext hr)
  rw [hsub1, hadd1, hvj, hlj]
  split_ifs with hr0 hr3k <;> omega

end DoublyDominated

/-! ### 2. Equivalence with `BraceletVertex k` and Observation `obs:i:2ver` -/

section CycleBraceletEquiv

private lemma sum_eq_one_exists_unique {s : Finset ℕ} {g : ℕ → ℕ}
    (hle : ∀ i ∈ s, g i ≤ 1) (hsum : ∑ i ∈ s, g i = 1) :
    ∃ a ∈ s, g a = 1 ∧ ∀ i ∈ s, i ≠ a → g i = 0 := by
  have hex : ∃ a ∈ s, g a ≠ 0 := by
    by_contra h
    push Not at h
    rw [Finset.sum_eq_zero h] at hsum
    omega
  obtain ⟨a, ha, hga⟩ := hex
  have hga1 : g a = 1 := by have := hle a ha; omega
  refine ⟨a, ha, hga1, fun i hi hia ↦ ?_⟩
  have hsum' := Finset.add_sum_erase s g ha
  rw [hsum, hga1] at hsum'
  have h0 : ∑ x ∈ s.erase a, g x = 0 := by omega
  exact Finset.sum_eq_zero_iff.mp h0 i (Finset.mem_erase.mpr ⟨hia, hi⟩)

private lemma sum_eq_two_exists_pair {s : Finset ℕ} {g : ℕ → ℕ}
    (hle : ∀ i ∈ s, g i ≤ 1) (hsum : ∑ i ∈ s, g i = 2) :
    ∃ a ∈ s, ∃ b ∈ s, a < b ∧ g a = 1 ∧ g b = 1 ∧
      ∀ i ∈ s, i ≠ a → i ≠ b → g i = 0 := by
  have hex : ∃ u ∈ s, g u ≠ 0 := by
    by_contra h
    push Not at h
    rw [Finset.sum_eq_zero h] at hsum
    omega
  obtain ⟨u, hu, hgu⟩ := hex
  have hgu1 : g u = 1 := by have := hle u hu; omega
  have hsum' := Finset.add_sum_erase s g hu
  rw [hsum, hgu1] at hsum'
  have hsub1 : ∑ x ∈ s.erase u, g x = 1 := by omega
  obtain ⟨v, hv, hgv1, hrest⟩ :=
    sum_eq_one_exists_unique (fun i hi ↦ hle i (Finset.mem_of_mem_erase hi)) hsub1
  obtain ⟨hvu, hv_mem⟩ := Finset.mem_erase.mp hv
  rcases lt_or_gt_of_ne hvu with hlt | hgt
  · refine ⟨v, hv_mem, u, hu, hlt, hgv1, hgu1, fun i hi hiv hiu ↦ ?_⟩
    exact hrest i (Finset.mem_erase.mpr ⟨hiu, hi⟩) hiv
  · refine ⟨u, hu, v, hv_mem, hgt, hgu1, hgv1, fun i hi hiu hiv ↦ ?_⟩
    exact hrest i (Finset.mem_erase.mpr ⟨hiu, hi⟩) hiv

/-- Every `X : IndepDomSet (cycleGraph (3 * k + 1))` (`1 ≤ k`) arises as
`braceletToIndepDomSetCycle hk p` for some `p : BraceletVertex k`. -/
theorem exists_bracelet_eq_of_indepDomSet {k : ℕ} (hk : 1 ≤ k)
    (X : IndepDomSet (cycleGraph (3 * k + 1))) :
    ∃ p : BraceletVertex k, X = braceletToIndepDomSetCycle hk p := by
  have hcard : X.carrier.card = k + 1 := by
    rw [X.card_eq, indepDominationNumber_cycleGraph (by omega)]
    omega
  obtain ⟨_, hstep_raw, hwrap1_raw, hwrap2_raw⟩ :=
    (isIndepDominatingSet_cycleGraph_iff_sortedVals (by omega) X.carrier).mp X.isIndepDominating
  let L := sortedVals X.carrier
  have hlen : L.length = k + 1 := by rw [sortedVals_length, hcard]
  have hL_lt : ∀ i (hi : i < k + 1), L[i]'(by omega) < 3 * k + 1 := fun i hi ↦
    sortedVals_lt X.carrier (List.getElem_mem (show i < (sortedVals X.carrier).length by
      rw [sortedVals_length, hcard]; exact hi))
  have hstep : ∀ i (hi : i + 1 < k + 1),
      L[i]'(by omega) + 2 ≤ L[i + 1]'(by omega) ∧
        L[i + 1]'(by omega) ≤ L[i]'(by omega) + 3 :=
    fun i hi ↦ hstep_raw i (by rw [sortedVals_length, hcard]; exact hi)
  have hwrap1 : 1 ≤ L[0]'(by omega) + (3 * k - L[k]'(by omega)) := by
    have h := hwrap1_raw
    have hlast : (sortedVals X.carrier)[(sortedVals X.carrier).length - 1] = L[k]'(by omega) := by
      congr 1; rw [sortedVals_length, hcard]; omega
    rw [hlast, show (3 * k + 1) - 1 = 3 * k by omega] at h
    exact h
  have hwrap2 : L[0]'(by omega) + (3 * k - L[k]'(by omega)) ≤ 2 := by
    have h := hwrap2_raw
    have hlast : (sortedVals X.carrier)[(sortedVals X.carrier).length - 1] = L[k]'(by omega) := by
      congr 1; rw [sortedVals_length, hcard]; omega
    rw [hlast, show (3 * k + 1) - 1 = 3 * k by omega] at h
    exact h
  have hlast_lt : L[k]'(by omega) < 3 * k + 1 := hL_lt k (by omega)
  let g : ℕ → ℕ := fun i ↦ if hi : i + 1 < L.length then 3 - (L[i + 1] - L[i]) else 0
  have hg_step : ∀ i (hi : i < k), g i ≤ 1 ∧ L[i]'(by omega) ≤ L[i + 1]'(by omega) ∧
      (L[i + 1]'(by omega) - L[i]'(by omega)) + g i = 3 := fun i hi ↦ by
    have hiL : i + 1 < L.length := by omega
    have hs := hstep i (by omega)
    have hgi : g i = 3 - (L[i + 1]'(by omega) - L[i]'(by omega)) := by
      dsimp only [g]; split_ifs; rfl
    omega
  have htelesc : ∀ m (hm : m ≤ k), L[0]'(by omega) ≤ L[m]'(by omega) ∧
      (∑ i ∈ Finset.range m, g i) + (L[m]'(by omega) - L[0]'(by omega)) = 3 * m := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      obtain ⟨ihle, ihsum⟩ := ih (by omega)
      obtain ⟨_, hmle, hmstep⟩ := hg_step m (by omega)
      rw [Finset.sum_range_succ]
      omega
  obtain ⟨h0k, hsumk⟩ := htelesc k le_rfl
  have hsum_eq : ∑ i ∈ Finset.range k, g i = L[0]'(by omega) + (3 * k - L[k]'(by omega)) := by
    omega
  have hgle : ∀ i ∈ Finset.range k, g i ≤ 1 := fun i hi ↦
    (hg_step i (Finset.mem_range.mp hi)).1
  have hsub_of_mem : ∀ p : BraceletVertex k,
      (∀ i (hi : i < k + 1), (⟨L[i]'(by omega), hL_lt i hi⟩ : Fin (3 * k + 1)) ∈
          braceletToFinset k p) →
      X = braceletToIndepDomSetCycle hk p := by
    intro p hpL
    apply IndepDomSet.ext
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨i, hi, hiv⟩ := List.getElem_of_mem ((mem_sortedVals_val X.carrier v).mpr hv)
      have hi' : i < k + 1 := by rwa [← hlen]
      have hvin : (⟨L[i]'(by omega), hL_lt i hi'⟩ : Fin (3 * k + 1)) = v := Fin.ext hiv
      exact hvin ▸ hpL i hi'
    · rw [braceletToIndepDomSetCycle_carrier, card_braceletToFinset, hcard]
  rcases show L[0]'(by omega) + (3 * k - L[k]'(by omega)) = 1 ∨
      L[0]'(by omega) + (3 * k - L[k]'(by omega)) = 2 by omega with hw1 | hw2
  · rw [hw1] at hsum_eq
    obtain ⟨a, ha, hga1, hrest⟩ := sum_eq_one_exists_unique hgle hsum_eq
    have ha_lt : a < k := Finset.mem_range.mp ha
    have hL_form : ∀ i (hi : i ≤ k), L[i]'(by omega) =
        if i ≤ a then L[0]'(by omega) + 3 * i else L[0]'(by omega) + 3 * i - 1 := by
      intro i hi
      induction i with
      | zero => simp
      | succ i ih =>
        have ih' := ih (by omega)
        obtain ⟨_, _, hst⟩ := hg_step i (by omega)
        by_cases hia : i = a
        · subst hia; rw [hga1] at hst; split_ifs at ih' ⊢ <;> omega
        · have hgi0 : g i = 0 := hrest i (Finset.mem_range.mpr (by omega)) hia
          rw [hgi0] at hst; split_ifs at ih' ⊢ <;> omega
    have hLk := hL_form k le_rfl
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))] at hLk
    have hL0_le : L[0]'(by omega) ≤ 1 := by omega
    let j : Fin (3 * k + 1) :=
      ⟨(L[0]'(by omega) + 3 * k) % (3 * k + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
    let s : Fin k := ⟨a, ha_lt⟩
    let p : BraceletVertex k := ⟨s(j, j + ⟨3 * s.val + 2, by omega⟩), j, s, rfl⟩
    refine ⟨p, hsub_of_mem p fun i hi ↦ ?_⟩
    rw [mem_braceletToFinset_of_eq (j := j) (l := j + ⟨3 * s.val + 2, by omega⟩) rfl]
    have hstepj : ((j + ⟨3 * s.val + 2, by omega⟩) - j).val = 3 * s.val + 2 := by
      rw [add_sub_cancel_left]
    rw [hstepj]
    have hLi := hL_form i (by omega)
    let v : Fin (3 * k + 1) := ⟨L[i]'(by omega), hL_lt i hi⟩
    have hvj : (v - j).val = if i ≤ a then 3 * i + 1 else 3 * i := by
      rw [Fin.val_sub]
      change ((3 * k + 1 - j.val) + L[i]'(by omega)) % (3 * k + 1) = _
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hL0_le with h0 | h1
      · have hjv : j.val = 3 * k := by
          dsimp [j]; rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
        rw [h0] at hLi
        rw [hjv, show 3 * k + 1 - 3 * k = 1 by omega]
        split_ifs at hLi ⊢
        · rw [hLi, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [hLi, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      · have hjv : j.val = 0 := by
          dsimp [j]; rw [h1, show 1 + 3 * k = 3 * k + 1 by omega, Nat.mod_self]
        rw [h1] at hLi
        rw [hjv, Nat.sub_zero]
        split_ifs at hLi ⊢
        · rw [hLi, show 3 * k + 1 + (1 + 3 * i) = (3 * k + 1) + (3 * i + 1) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        · rw [hLi, show 3 * k + 1 + (1 + 3 * i - 1) = (3 * k + 1) + 3 * i by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    change (v - j).val < 3 * s.val + 2 ∧ (v - j).val % 3 = 1 ∨
      3 * s.val + 2 < (v - j).val ∧ (v - j).val % 3 = 0
    rw [hvj]
    dsimp [s]
    split_ifs <;> omega
  · rw [hw2] at hsum_eq
    obtain ⟨a, ha, b, hb, hab, hga1, hgb1, hrest⟩ := sum_eq_two_exists_pair hgle hsum_eq
    have ha_lt : a < k := Finset.mem_range.mp ha
    have hb_lt : b < k := Finset.mem_range.mp hb
    have hL_form : ∀ i (hi : i ≤ k), L[i]'(by omega) =
        if i ≤ a then L[0]'(by omega) + 3 * i
        else if i ≤ b then L[0]'(by omega) + 3 * i - 1
        else L[0]'(by omega) + 3 * i - 2 := by
      intro i hi
      induction i with
      | zero => simp
      | succ i ih =>
        have ih' := ih (by omega)
        obtain ⟨_, _, hst⟩ := hg_step i (by omega)
        by_cases hia : i = a
        · subst hia; rw [hga1] at hst; split_ifs at ih' ⊢ <;> omega
        · by_cases hib : i = b
          · subst hib; rw [hgb1] at hst; split_ifs at ih' ⊢ <;> omega
          · have hgi0 : g i = 0 := hrest i (Finset.mem_range.mpr (by omega)) hia hib
            rw [hgi0] at hst; split_ifs at ih' ⊢ <;> omega
    have hLk := hL_form k le_rfl
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))] at hLk
    have hL0_le : L[0]'(by omega) ≤ 2 := by omega
    have hj_lt : L[0]'(by omega) + 3 * a + 1 < 3 * k + 1 := by omega
    let j : Fin (3 * k + 1) := ⟨L[0]'(by omega) + 3 * a + 1, hj_lt⟩
    let s : Fin k := ⟨b - a - 1, by omega⟩
    let p : BraceletVertex k := ⟨s(j, j + ⟨3 * s.val + 2, by omega⟩), j, s, rfl⟩
    refine ⟨p, hsub_of_mem p fun i hi ↦ ?_⟩
    rw [mem_braceletToFinset_of_eq (j := j) (l := j + ⟨3 * s.val + 2, by omega⟩) rfl]
    have hstepj : ((j + ⟨3 * s.val + 2, by omega⟩) - j).val = 3 * s.val + 2 := by
      rw [add_sub_cancel_left]
    rw [hstepj]
    have hLi := hL_form i (by omega)
    let v : Fin (3 * k + 1) := ⟨L[i]'(by omega), hL_lt i hi⟩
    have hvj : (v - j).val =
        if i ≤ a then 3 * (k + i - a)
        else if i ≤ b then 3 * (i - a - 1) + 1
        else 3 * (i - a - 1) := by
      rw [Fin.val_sub]
      change ((3 * k + 1 - (L[0]'(by omega) + 3 * a + 1)) + L[i]'(by omega)) % (3 * k + 1) = _
      split_ifs at hLi ⊢ with hia hib
      · rw [hLi]
        have heq : 3 * k + 1 - (L[0]'(by omega) + 3 * a + 1) + (L[0]'(by omega) + 3 * i) =
            3 * (k + i - a) := by omega
        rw [heq, Nat.mod_eq_of_lt (by omega)]
      · rw [hLi]
        have heq : 3 * k + 1 - (L[0]'(by omega) + 3 * a + 1) + (L[0]'(by omega) + 3 * i - 1) =
            (3 * k + 1) + (3 * (i - a - 1) + 1) := by omega
        rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      · rw [hLi]
        have heq : 3 * k + 1 - (L[0]'(by omega) + 3 * a + 1) + (L[0]'(by omega) + 3 * i - 2) =
            (3 * k + 1) + 3 * (i - a - 1) := by omega
        rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    change (v - j).val < 3 * s.val + 2 ∧ (v - j).val % 3 = 1 ∨
      3 * s.val + 2 < (v - j).val ∧ (v - j).val % 3 = 0
    rw [hvj]
    dsimp [s]
    split_ifs <;> omega

/-- Every `i`-set of `cycleGraph (3 * k + 1)` (`1 ≤ k`) has a unique unordered pair of
doubly-dominated vertices `{j, l}` that forms a valid bracelet vertex. -/
theorem exists_pair_doublyDomVertices_cycleGraph {k : ℕ} (hk : 1 ≤ k)
    (X : IndepDomSet (cycleGraph (3 * k + 1))) :
    ∃ j l : Fin (3 * k + 1), j ≠ l ∧ doublyDomVertices X.carrier = {j, l} ∧
      isBraceletPair k s(j, l) := by
  obtain ⟨p, rfl⟩ := exists_bracelet_eq_of_indepDomSet hk X
  obtain ⟨j, s, hp⟩ := p.2
  let l := j + ⟨3 * s.val + 2, by have := s.isLt; omega⟩
  have hslt := s.isLt
  have hne : j ≠ l := fun h ↦ by
    have hv := congrArg Fin.val (add_left_cancel (a := j)
      (by simpa [l] using h.symm : j + ⟨3 * s.val + 2, by omega⟩ = j + 0))
    dsimp at hv
    omega
  exact ⟨j, l, hne, doublyDomVertices_braceletToIndepDomSetCycle hk hp, hp ▸ p.2⟩

/-- Every `i`-set of `cycleGraph (3 * k + 1)` (`1 ≤ k`) has exactly `2` doubly-dominated
vertices. -/
theorem card_doublyDomVertices_cycleGraph {k : ℕ} (hk : 1 ≤ k)
    (X : IndepDomSet (cycleGraph (3 * k + 1))) :
    (doublyDomVertices X.carrier).card = 2 := by
  obtain ⟨j, l, hne, hdd, _⟩ := exists_pair_doublyDomVertices_cycleGraph hk X
  rw [hdd, Finset.card_pair hne]

/-- Any two distinct doubly-dominated vertices of an `i`-set of `cycleGraph (3 * k + 1)` (`1 ≤ k`)
form a valid bracelet pair. -/
theorem doublyDomVertices_pair_isBraceletPair {k : ℕ} (hk : 1 ≤ k)
    (X : IndepDomSet (cycleGraph (3 * k + 1))) {j l : Fin (3 * k + 1)}
    (hj : j ∈ doublyDomVertices X.carrier) (hl : l ∈ doublyDomVertices X.carrier)
    (hne : j ≠ l) : isBraceletPair k s(j, l) := by
  obtain ⟨a, b, _, hdd, hpair⟩ := exists_pair_doublyDomVertices_cycleGraph hk X
  rw [hdd, Finset.mem_insert, Finset.mem_singleton] at hj hl
  rcases hj with rfl | rfl <;> rcases hl with rfl | rfl
  · exact absurd rfl hne
  · exact hpair
  · rwa [Sym2.eq_swap]
  · exact absurd rfl hne

/-- Convert a two-element `Finset (Fin n)` into an unordered pair `Sym2 (Fin n)` via sorting.
-/
def sortToSym2 {n : ℕ} (S : Finset (Fin n)) (d : Fin n) : Sym2 (Fin n) :=
  match S.sort (· ≤ ·) with
  | [a, b] => s(a, b)
  | _ => s(d, d)

/-- Helper converting a sorted two-element `Finset (Fin n)` back to `Sym2 (Fin n)`. -/
lemma sortToSym2_eq_of_eq_pair {n : ℕ} {S : Finset (Fin n)} {j l d : Fin n}
    (hne : j ≠ l) (hS : S = {j, l}) : sortToSym2 S d = s(j, l) := by
  dsimp only [sortToSym2]
  have hlen : (S.sort (· ≤ ·)).length = 2 := by
    rw [Finset.length_sort, hS, Finset.card_pair hne]
  match h : S.sort (· ≤ ·) with
  | [a, b] =>
    have hset : ({a, b} : Finset (Fin n)) = {j, l} := Finset.ext fun x ↦ by
      have hx : x ∈ S.sort (· ≤ ·) ↔ x ∈ S := Finset.mem_sort (· ≤ ·)
      rw [h, hS] at hx
      simpa using hx
    have hj : j ∈ ({a, b} : Finset (Fin n)) := hset.symm ▸ Finset.mem_insert_self j _
    have hl : l ∈ ({a, b} : Finset (Fin n)) :=
      hset.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self l)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj hl
    rcases hj with hja | hjb <;> rcases hl with hla | hlb
    · exact absurd (hja.trans hla.symm) hne
    · change s(a, b) = s(j, l); rw [← hja, ← hlb]
    · change s(a, b) = s(j, l); rw [← hjb, ← hla, Sym2.eq_swap]
    · exact absurd (hjb.trans hlb.symm) hne
  | [] => simp [h] at hlen
  | [_] => simp [h] at hlen
  | _ :: _ :: _ :: _ => simp [h] at hlen

/-- Canonical map sending an `i`-set of `cycleGraph (3 * k + 1)` (`1 ≤ k`) to its bracelet
vertex `{j, l}` of doubly-dominated vertices. -/
def indepDomSetCycleToBracelet {k : ℕ} (hk : 1 ≤ k)
    (X : IndepDomSet (cycleGraph (3 * k + 1))) : BraceletVertex k :=
  ⟨sortToSym2 (doublyDomVertices X.carrier) 0, by
    obtain ⟨j, l, hne, hdd, hpair⟩ := exists_pair_doublyDomVertices_cycleGraph hk X
    rwa [sortToSym2_eq_of_eq_pair hne hdd]⟩

/-- Characterization of `indepDomSetCycleToBracelet hk X` in terms of the two doubly-dominated
vertices of `X`. -/
@[simp]
theorem indepDomSetCycleToBracelet_eq_pair {k : ℕ} (hk : 1 ≤ k)
    {X : IndepDomSet (cycleGraph (3 * k + 1))} {j l : Fin (3 * k + 1)} :
    (indepDomSetCycleToBracelet hk X).1 = s(j, l) ↔
      j ≠ l ∧ j ∈ doublyDomVertices X.carrier ∧ l ∈ doublyDomVertices X.carrier := by
  obtain ⟨a, b, hab, hdd, _⟩ := exists_pair_doublyDomVertices_cycleGraph hk X
  have hval : (indepDomSetCycleToBracelet hk X).1 = s(a, b) :=
    sortToSym2_eq_of_eq_pair hab hdd
  rw [hval, Sym2.eq_iff, hdd]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨hab, Or.inl rfl, Or.inr rfl⟩
    · exact ⟨hab.symm, Or.inr rfl, Or.inl rfl⟩
  · rintro ⟨hne, ha | ha, hb | hb⟩ <;> subst ha hb
    · exact absurd rfl hne
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hne

/-- Left-inverse property: `indepDomSetCycleToBracelet hk` inverts
`braceletToIndepDomSetCycle hk`. -/
@[simp]
theorem indepDomSetCycleToBracelet_braceletToIndepDomSetCycle {k : ℕ} (hk : 1 ≤ k)
    (p : BraceletVertex k) :
    indepDomSetCycleToBracelet hk (braceletToIndepDomSetCycle hk p) = p := by
  obtain ⟨j, s, hp⟩ := p.2
  have hslt := s.isLt
  let l := j + ⟨3 * s.val + 2, by omega⟩
  have hne : j ≠ l := fun h ↦ by
    have hv := congrArg Fin.val (add_left_cancel (a := j)
      (by simpa [l] using h.symm : j + ⟨3 * s.val + 2, by omega⟩ = j + 0))
    dsimp at hv
    omega
  apply Subtype.ext
  have h1 : (indepDomSetCycleToBracelet hk (braceletToIndepDomSetCycle hk p)).1 = s(j, l) := by
    rw [indepDomSetCycleToBracelet_eq_pair hk, doublyDomVertices_braceletToIndepDomSetCycle hk hp]
    refine ⟨hne, Finset.mem_insert_self j _,
      Finset.mem_insert_of_mem (Finset.mem_singleton_self l)⟩
  exact h1.trans hp.symm

/-- Right-inverse property: `braceletToIndepDomSetCycle hk` inverts
`indepDomSetCycleToBracelet hk`. -/
@[simp]
theorem braceletToIndepDomSetCycle_indepDomSetCycleToBracelet {k : ℕ} (hk : 1 ≤ k)
    (X : IndepDomSet (cycleGraph (3 * k + 1))) :
    braceletToIndepDomSetCycle hk (indepDomSetCycleToBracelet hk X) = X := by
  obtain ⟨p, rfl⟩ := exists_bracelet_eq_of_indepDomSet hk X
  rw [indepDomSetCycleToBracelet_braceletToIndepDomSetCycle]

/-- Explicit bijection between `IndepDomSet (cycleGraph (3 * k + 1))` and `BraceletVertex k`
(`1 ≤ k`). -/
def indepDomSetCycleEquivBracelet {k : ℕ} (hk : 1 ≤ k) :
    IndepDomSet (cycleGraph (3 * k + 1)) ≃ BraceletVertex k where
  toFun := indepDomSetCycleToBracelet hk
  invFun := braceletToIndepDomSetCycle hk
  left_inv := braceletToIndepDomSetCycle_indepDomSetCycleToBracelet hk
  right_inv := indepDomSetCycleToBracelet_braceletToIndepDomSetCycle hk

/-- Common neighbor characterization: for `1 ≤ k`, two distinct vertices `u, w ∈ X` share a
common neighbor `c` in `cycleGraph (3 * k + 1)` iff `c` is doubly dominated by `X` and
`{u, w} = {c - 1, c + 1}`. -/
theorem obs_i_2ver_common_neighbor {k : ℕ} (hk : 1 ≤ k)
    (X : IndepDomSet (cycleGraph (3 * k + 1))) {u w c : Fin (3 * k + 1)}
    (hu : u ∈ X.carrier) (hw : w ∈ X.carrier) (hne : u ≠ w) :
    ((cycleGraph (3 * k + 1)).Adj c u ∧ (cycleGraph (3 * k + 1)).Adj c w) ↔
      c ∈ doublyDomVertices X.carrier ∧ ({u, w} : Finset (Fin (3 * k + 1))) = {c - 1, c + 1} := by
  have h1 : (1 : Fin (3 * k + 1)).val = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have hadj_iff : ∀ x : Fin (3 * k + 1),
      (cycleGraph (3 * k + 1)).Adj c x ↔ x = c - 1 ∨ x = c + 1 := fun x ↦ by
    rw [cycleGraph_adj']
    have hsub : (c - x).val = 1 ↔ x = c - 1 := by
      constructor
      · intro h
        have hcx : c - x = 1 := Fin.ext (h.trans h1.symm)
        rw [← sub_sub_cancel c x, hcx]
      · rintro rfl; rw [sub_sub_cancel]; exact h1
    have hadd : (x - c).val = 1 ↔ x = c + 1 := by
      constructor
      · intro h; exact sub_eq_iff_eq_add'.mp (Fin.ext (h.trans h1.symm))
      · rintro rfl; rw [add_sub_cancel_left]; exact h1
    rw [hsub, hadd]
  constructor
  · rintro ⟨hcu, hcw⟩
    have hcX : c ∉ X.carrier := fun hc ↦
      X.isIndepDominating.isIndepSet hc hu ((cycleGraph _).ne_of_adj hcu) hcu
    rw [hadj_iff] at hcu hcw
    rcases hcu with rfl | rfl <;> rcases hcw with h | h
    · exact absurd h hne.symm
    · subst h
      exact ⟨mem_doublyDomVertices.mpr ⟨hcX, hu, hw⟩, rfl⟩
    · subst h
      exact ⟨mem_doublyDomVertices.mpr ⟨hcX, hw, hu⟩, Finset.pair_comm _ _⟩
    · exact absurd h hne.symm
  · rintro ⟨hc, hset⟩
    rw [mem_doublyDomVertices] at hc
    have hum : u = c - 1 ∨ u = c + 1 := by
      have := Finset.ext_iff.mp hset u
      simpa using this
    have hwm : w = c - 1 ∨ w = c + 1 := by
      have := Finset.ext_iff.mp hset w
      simpa using this
    exact ⟨(hadj_iff u).mpr hum, (hadj_iff w).mpr hwm⟩

/-- Gap and neighbor-pair structure for `2 ≤ k`: if `j ≠ l` are the two doubly-dominated
vertices of `X : IndepDomSet (cycleGraph (3 * k + 1))`, then `{j - 1, j + 1}` and
`{l - 1, l + 1}` are distinct 2-element subsets of `X.carrier`, while every other consecutive
gap between vertices of `X` around the cycle consists of two non-`X` vertices
(`v + 1, v + 2 ∉ X.carrier` and `v + 3 ∈ X.carrier` whenever `v ∈ X.carrier` and `v ≠ j - 1`,
`v ≠ l - 1`). -/
theorem obs_i_2ver {k : ℕ} (hk : 2 ≤ k)
    (X : IndepDomSet (cycleGraph (3 * k + 1))) {j l : Fin (3 * k + 1)}
    (hne : j ≠ l) (hdd : doublyDomVertices X.carrier = {j, l}) :
    j - 1 ≠ j + 1 ∧ l - 1 ≠ l + 1 ∧
      ({j - 1, j + 1} : Finset (Fin (3 * k + 1))) ⊆ X.carrier ∧
      ({l - 1, l + 1} : Finset (Fin (3 * k + 1))) ⊆ X.carrier ∧
      ({j - 1, j + 1} : Finset (Fin (3 * k + 1))) ≠ {l - 1, l + 1} ∧
      ∀ v ∈ X.carrier, v ≠ j - 1 → v ≠ l - 1 →
        v + 1 ∉ X.carrier ∧ v + 2 ∉ X.carrier ∧ v + 3 ∈ X.carrier := by
  have hj_mem : j ∈ doublyDomVertices X.carrier := hdd ▸ Finset.mem_insert_self j _
  have hl_mem : l ∈ doublyDomVertices X.carrier :=
    hdd ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self l)
  rw [mem_doublyDomVertices] at hj_mem hl_mem
  have h1 : (1 : Fin (3 * k + 1)).val = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have h2 : (2 : Fin (3 * k + 1)).val = 2 := by
    change 2 % (3 * k + 1) = 2; exact Nat.mod_eq_of_lt (by omega)
  have h3 : (3 : Fin (3 * k + 1)).val = 3 := by
    change 3 % (3 * k + 1) = 3; exact Nat.mod_eq_of_lt (by omega)
  have h11 : (1 : Fin (3 * k + 1)) + 1 = 2 := Fin.ext (by
    rw [Fin.val_add, h1, h2, Nat.mod_eq_of_lt (by omega)])
  have hne_pair : ∀ c : Fin (3 * k + 1), c - 1 ≠ c + 1 := fun c h ↦ by
    have hc : c = c + 2 := by
      calc c = (c - 1) + 1 := (sub_add_cancel c 1).symm
        _ = (c + 1) + 1 := by rw [h]
        _ = c + 2 := by rw [add_assoc, h11]
    have hv := congrArg Fin.val (left_eq_add.mp hc)
    rw [Fin.val_zero, h2] at hv
    omega
  have hdistinct : ({j - 1, j + 1} : Finset (Fin (3 * k + 1))) ≠ {l - 1, l + 1} := by
    intro heq
    have hm1 : j - 1 ∈ ({l - 1, l + 1} : Finset (Fin (3 * k + 1))) := by
      rw [← heq]; exact Finset.mem_insert_self _ _
    have hm2 : j + 1 ∈ ({l - 1, l + 1} : Finset (Fin (3 * k + 1))) := by
      rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
    rcases hm1 with h | h
    · have hjl := congrArg (· + 1) h
      rw [sub_add_cancel, sub_add_cancel] at hjl
      exact hne hjl
    · rcases hm2 with h' | h'
      · have hj1 : j = l + 2 := by
          calc j = (j - 1) + 1 := (sub_add_cancel j 1).symm
            _ = (l + 1) + 1 := by rw [h]
            _ = l + 2 := by rw [add_assoc, h11]
        have hl1 : l = j + 2 := by
          calc l = (l - 1) + 1 := (sub_add_cancel l 1).symm
            _ = (j + 1) + 1 := by rw [← h']
            _ = j + 2 := by rw [add_assoc, h11]
        rw [hj1, add_assoc] at hl1
        have hv := congrArg Fin.val (left_eq_add.mp hl1)
        rw [Fin.val_zero, Fin.val_add, h2, Nat.mod_eq_of_lt (by omega)] at hv
        omega
      · exact hne (add_right_cancel h')
  refine ⟨hne_pair j, hne_pair l, ?_, ?_, hdistinct, fun v hv hnj hnl ↦ ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> tauto
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> tauto
  · have hX := braceletToIndepDomSetCycle_indepDomSetCycleToBracelet (by omega : 1 ≤ k) X
    let p := indepDomSetCycleToBracelet (by omega : 1 ≤ k) X
    have hp : p.1 = s(j, l) := (indepDomSetCycleToBracelet_eq_pair (by omega : 1 ≤ k)).mpr
      ⟨hne, hdd ▸ Finset.mem_insert_self j _,
        hdd ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self l)⟩
    obtain ⟨s, hs⟩ := isBraceletPair_iff_exists_step.mp (hp ▸ p.2)
    have hslt := s.isLt
    have hmem : ∀ w : Fin (3 * k + 1), w ∈ X.carrier ↔
        ((w - j).val < 3 * s.val + 2 ∧ (w - j).val % 3 = 1) ∨
          (3 * s.val + 2 < (w - j).val ∧ (w - j).val % 3 = 0) := fun w ↦ by
      rw [← hX, braceletToIndepDomSetCycle_carrier, mem_braceletToFinset_of_eq hp, hs]
    rw [hmem] at hv
    have hne3k : (v - j).val ≠ 3 * k := fun heq ↦ hnj (by
      have hsub : v - j = (-1 : Fin (3 * k + 1)) := Fin.ext (by
        rw [Fin.val_neg', h1, Nat.mod_eq_of_lt (by omega)]; omega)
      rw [← sub_add_cancel v j, hsub, neg_add_eq_sub])
    have hvl : (v - j).val ≠ 3 * s.val + 1 := fun heq ↦ hnl (by
      have hsub : v - j = (l - j) - 1 := Fin.ext (by
        have hle : (1 : Fin (3 * k + 1)) ≤ l - j := by rw [Fin.le_def, h1]; omega
        rw [Fin.sub_val_of_le hle, h1, hs]; exact heq)
      rw [← sub_add_cancel v j, hsub, sub_right_comm, sub_add_cancel])
    have hrlt : (v - j).val < 3 * k + 1 := (v - j).isLt
    have h1_val : ((v + 1) - j).val = ((v - j).val + 1) % (3 * k + 1) := by
      rw [add_sub_right_comm, Fin.val_add, h1]
    have h2_val : ((v + 2) - j).val = ((v - j).val + 2) % (3 * k + 1) := by
      rw [add_sub_right_comm, Fin.val_add, h2]
    have h3_val : ((v + 3) - j).val = ((v - j).val + 3) % (3 * k + 1) := by
      rw [add_sub_right_comm, Fin.val_add, h3]
    rw [hmem, hmem, hmem, h1_val, h2_val, h3_val]
    rcases hv with ⟨h1v, h2v⟩ | ⟨h1v, h2v⟩
    · refine ⟨?_, ?_, Or.inl ?_⟩
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · refine ⟨?_, ?_, Or.inr ?_⟩
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega

end CycleBraceletEquiv

/-! ### 3. Isomorphism $\mathscr{I}(C_{3k+1}) \cong \mathfrak{B}_k$ -/

section BraceletIso

private lemma fin_val_one (k : ℕ) (hk : 1 ≤ k) : (1 : Fin (3 * k + 1)).val = 1 := by
  rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)

private lemma fin_val_two (k : ℕ) (hk : 1 ≤ k) : (2 : Fin (3 * k + 1)).val = 2 := by
  change 2 % (3 * k + 1) = 2; exact Nat.mod_eq_of_lt (by omega)

private lemma fin_val_three (k : ℕ) (hk : 1 ≤ k) : (3 : Fin (3 * k + 1)).val = 3 := by
  change 3 % (3 * k + 1) = 3; exact Nat.mod_eq_of_lt (by omega)

private lemma fin_one_add_one (k : ℕ) (hk : 1 ≤ k) :
    (1 : Fin (3 * k + 1)) + 1 = 2 :=
  Fin.ext (by rw [Fin.val_add, fin_val_one k hk, fin_val_two k hk, Nat.mod_eq_of_lt (by omega)])

private lemma fin_one_add_two (k : ℕ) (hk : 1 ≤ k) :
    (1 : Fin (3 * k + 1)) + 2 = 3 :=
  Fin.ext (by rw [Fin.val_add, fin_val_one k hk, fin_val_two k hk, fin_val_three k hk,
    Nat.mod_eq_of_lt (by omega)])

private lemma iGraph_adj_bracelet_step {k : ℕ} (hk : 1 ≤ k) {p q : BraceletVertex k}
    {a b : Fin (3 * k + 1)} (hp : p.1 = s(a, b)) (hq : q.1 = s(a, b + 3)) :
    (iGraph (cycleGraph (3 * k + 1))).Adj
      (braceletToIndepDomSetCycle hk p) (braceletToIndepDomSetCycle hk q) := by
  obtain ⟨s, hs⟩ := isBraceletPair_iff_exists_step.mp (hp ▸ p.2)
  obtain ⟨s', hs'⟩ := isBraceletPair_iff_exists_step.mp (hq ▸ q.2)
  have hslt := s.isLt
  have hs'lt := s'.isLt
  have h1 := fin_val_one k hk
  have h2 := fin_val_two k hk
  have h3 := fin_val_three k hk
  have h11 := fin_one_add_one k hk
  have hba3 : ((b + 3) - a).val = (3 * s.val + 5) % (3 * k + 1) := by
    rw [add_sub_right_comm, Fin.val_add, hs, h3, show 3 * s.val + 2 + 3 = 3 * s.val + 5 by omega]
  have hs1_lt : s.val + 1 < k := by
    by_contra hge
    have hsk : s.val = k - 1 := by omega
    rw [show 3 * s.val + 5 = (3 * k + 1) + 1 by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)] at hba3
    omega
  have hs'val : ((b + 3) - a).val = 3 * s.val + 5 := by
    rw [hba3, Nat.mod_eq_of_lt (by omega)]
  have hx_val : ((b + 1) - a).val = 3 * s.val + 3 := by
    rw [add_sub_right_comm, Fin.val_add, hs, h1, Nat.mod_eq_of_lt (by omega)]
  have hy_val : ((b + 2) - a).val = 3 * s.val + 4 := by
    rw [add_sub_right_comm, Fin.val_add, hs, h2, Nat.mod_eq_of_lt (by omega)]
  refine ⟨b + 1, b + 2, ?_, ?_, ?_⟩
  · rw [braceletToIndepDomSetCycle_carrier, mem_braceletToFinset_of_eq hp, hs, hx_val]
    exact Or.inr ⟨by omega, by omega⟩
  · rw [cycleGraph_adj']
    right
    rw [← h11, ← add_assoc, add_sub_cancel_left]
    exact h1
  · ext v
    simp only [braceletToIndepDomSetCycle_carrier, Finset.mem_insert, Finset.mem_erase,
      mem_braceletToFinset_of_eq hp, mem_braceletToFinset_of_eq hq, hs, hs'val]
    have hvy : v = b + 2 ↔ (v - a).val = 3 * s.val + 4 :=
      ⟨fun h ↦ h ▸ hy_val, fun h ↦ sub_left_injective (Fin.ext (h.trans hy_val.symm))⟩
    have hvx : v = b + 1 ↔ (v - a).val = 3 * s.val + 3 :=
      ⟨fun h ↦ h ▸ hx_val, fun h ↦ sub_left_injective (Fin.ext (h.trans hx_val.symm))⟩
    rw [hvy, ne_eq, hvx]
    omega

private lemma false_of_notMem_sub_one_sub_two {k : ℕ} (hk : 1 ≤ k) {p q : BraceletVertex k}
    {x : Fin (3 * k + 1)}
    (hSq : (braceletToIndepDomSetCycle hk q).carrier =
      insert (x + 1) ((braceletToIndepDomSetCycle hk p).carrier.erase x))
    (hx1 : x - 1 ∉ (braceletToIndepDomSetCycle hk p).carrier)
    (hx2 : x - 2 ∉ (braceletToIndepDomSetCycle hk p).carrier) : False := by
  have h1 := fin_val_one k hk
  have h2 := fin_val_two k hk
  have h3 := fin_val_three k hk
  have h11 := fin_one_add_one k hk
  have h12 := fin_one_add_two k hk
  have hne01 : x + 1 ≠ x := fun h ↦ by
    have hv := congrArg Fin.val (left_eq_add.mp h.symm)
    rw [Fin.val_zero, h1] at hv
    omega
  have hne11 : x - 1 ≠ x + 1 := fun h ↦ by
    have h20 : (2 : Fin (3 * k + 1)) = 0 := by
      calc (2 : Fin (3 * k + 1)) = 1 + 1 := h11.symm
        _ = (x + 1) - (x - 1) := by abel
        _ = (x - 1) - (x - 1) := by rw [← h]
        _ = 0 := sub_self _
    have hv := congrArg Fin.val h20
    rw [Fin.val_zero, h2] at hv
    omega
  have hne21 : x - 2 ≠ x + 1 := fun h ↦ by
    have h30 : (3 : Fin (3 * k + 1)) = 0 := by
      calc (3 : Fin (3 * k + 1)) = 1 + 2 := h12.symm
        _ = (x + 1) - (x - 2) := by abel
        _ = (x - 2) - (x - 2) := by rw [← h]
        _ = 0 := sub_self _
    have hv := congrArg Fin.val h30
    rw [Fin.val_zero, h3] at hv
    omega
  have hx1_q : x - 1 ∉ (braceletToIndepDomSetCycle hk q).carrier := by
    rw [hSq, Finset.mem_insert, Finset.mem_erase]
    rintro (h | ⟨_, h⟩) <;> [exact hne11 h; exact hx1 h]
  obtain ⟨y, hyq, hadj⟩ :=
    (braceletToIndepDomSetCycle hk q).isIndepDominating.isDominatingSet (x - 1)
      (by simpa only [Finset.mem_coe] using hx1_q)
  rw [Finset.mem_coe, hSq, Finset.mem_insert, Finset.mem_erase] at hyq
  rw [cycleGraph_adj'] at hadj
  rcases hadj with hsub | hadd
  · have hy : y = x - 2 := by
      calc y = (x - 1) - ((x - 1) - y) := (sub_sub_cancel _ _).symm
        _ = (x - 1) - 1 := by rw [Fin.ext (hsub.trans h1.symm)]
        _ = x - 2 := by rw [← h11, sub_add_eq_sub_sub]
    rw [hy] at hyq
    rcases hyq with h | ⟨_, h⟩ <;> [exact hne21 h; exact hx2 h]
  · have hy : y = x := by
      rw [sub_eq_iff_eq_add'.mp (Fin.ext (hadd.trans h1.symm)), sub_add_cancel]
    rw [hy] at hyq
    rcases hyq with h | ⟨hne, _⟩ <;> [exact hne01 h.symm; exact hne rfl]

private lemma bracelet_adj_of_slide_add_one {k : ℕ} (hk : 1 ≤ k) {p q : BraceletVertex k}
    {x : Fin (3 * k + 1)}
    (hslide : SlideEdge (cycleGraph (3 * k + 1))
      (braceletToIndepDomSetCycle hk p) x (x + 1) (braceletToIndepDomSetCycle hk q)) :
    (braceletGraph k).Adj p q := by
  let S := braceletToIndepDomSetCycle hk
  have hx_mem : x ∈ (S p).carrier := hslide.1
  have hSq : (S q).carrier = insert (x + 1) ((S p).carrier.erase x) := hslide.2.2
  obtain ⟨j, s, hp⟩ := p.2
  let l := j + ⟨3 * s.val + 2, by have := s.isLt; omega⟩
  have hp' : p.1 = s(j, l) := hp
  have hslt := s.isLt
  have hs_val : (l - j).val = 3 * s.val + 2 := by dsimp [l]; rw [add_sub_cancel_left]
  have hmemP : ∀ v : Fin (3 * k + 1), v ∈ (S p).carrier ↔
      ((v - j).val < 3 * s.val + 2 ∧ (v - j).val % 3 = 1) ∨
        (3 * s.val + 2 < (v - j).val ∧ (v - j).val % 3 = 0) := fun v ↦ by
    rw [braceletToIndepDomSetCycle_carrier, mem_braceletToFinset_of_eq hp', hs_val]
  have h1 := fin_val_one k hk
  have h2 := fin_val_two k hk
  have h3 := fin_val_three k hk
  have h11 := fin_one_add_one k hk
  have h12 := fin_one_add_two k hk
  let r := (x - j).val
  have hrlt : r < 3 * k + 1 := (x - j).isLt
  have hrx := (hmemP x).mp hx_mem
  change (r < 3 * s.val + 2 ∧ r % 3 = 1) ∨ (3 * s.val + 2 < r ∧ r % 3 = 0) at hrx
  have hbad : 2 ≤ r → (x - 1 ∉ (S p).carrier → x - 2 ∉ (S p).carrier → False) := fun _ ↦
    false_of_notMem_sub_one_sub_two hk hSq
  have hsub_bad : 4 ≤ r → (r < 3 * s.val + 2 ∧ r % 3 = 1) ∨
      (3 * s.val + 6 ≤ r ∧ r % 3 = 0) → False := by
    intro hr4 hcase
    have hle1 : (1 : Fin (3 * k + 1)) ≤ x - j := by rw [Fin.le_def, h1]; omega
    have hle2 : (2 : Fin (3 * k + 1)) ≤ x - j := by rw [Fin.le_def, h2]; omega
    have hx1_val : ((x - 1) - j).val = r - 1 := by
      rw [sub_right_comm, Fin.sub_val_of_le hle1, h1]
    have hx2_val : ((x - 2) - j).val = r - 2 := by
      rw [sub_right_comm, Fin.sub_val_of_le hle2, h2]
    refine hbad (by omega) ?_ ?_ <;> [rw [hmemP, hx1_val]; rw [hmemP, hx2_val]] <;> omega
  rcases hrx with ⟨hr_lt, hr_mod⟩ | ⟨hr_gt, hr_mod⟩
  · by_cases hr1 : r = 1
    · have hxj : x = j + 1 := sub_eq_iff_eq_add'.mp (Fin.ext (hr1.trans h1.symm))
      have hx1j : x + 1 = j + 2 := by rw [hxj, add_assoc, h11]
      have hspos : 1 ≤ s.val := by
        by_contra hs0
        have hs0' : s.val = 0 := by omega
        have hj3 : j + 3 ∈ (S p).carrier := by
          rw [hmemP, add_sub_cancel_left, h3, hs0']; exact Or.inr ⟨by omega, by omega⟩
        have hne31 : j + 3 ≠ x := fun h ↦ by
          rw [hxj] at h; have hv := congrArg Fin.val (add_left_cancel h); rw [h3, h1] at hv; omega
        have hj3q : j + 3 ∈ (S q).carrier := by
          rw [hSq, Finset.mem_insert, Finset.mem_erase]; exact Or.inr ⟨hne31, hj3⟩
        have hj2q : j + 2 ∈ (S q).carrier := by rw [hSq, ← hx1j]; exact Finset.mem_insert_self _ _
        have hne23 : j + 2 ≠ j + 3 := fun h ↦ by
          have hv := congrArg Fin.val (add_left_cancel h); rw [h2, h3] at hv; omega
        have hadj23 : (cycleGraph (3 * k + 1)).Adj (j + 2) (j + 3) := by
          rw [cycleGraph_adj']; right
          rw [show j + 3 = (j + 2) + 1 by rw [← h12]; abel, add_sub_cancel_left]; exact h1
        exact (S q).isIndepDominating.isIndepSet hj2q hj3q hne23 hadj23
      have h4 : (4 : Fin (3 * k + 1)).val = 4 := by
        change 4 % (3 * k + 1) = 4; exact Nat.mod_eq_of_lt (by omega)
      have hne_jl : j + 3 ≠ l := fun h ↦ by
        have hv := congrArg (fun z ↦ (z - j).val) h
        rw [add_sub_cancel_left, hs_val, h3] at hv; omega
      have hj3_dd : j + 3 ∈ doublyDomVertices (S q).carrier := by
        rw [mem_doublyDomVertices, hSq, Finset.mem_insert, Finset.mem_erase,
          Finset.mem_insert, Finset.mem_erase, Finset.mem_insert, Finset.mem_erase]
        refine ⟨?_, ?_, ?_⟩
        · rintro (h | ⟨_, h⟩)
          · rw [hx1j] at h; have hv := congrArg Fin.val (add_left_cancel h); rw [h3, h2] at hv
            omega
          · rw [hmemP, add_sub_cancel_left, h3] at h; omega
        · left; rw [hx1j, show (j + 3) - 1 = j + 2 by rw [← h12]; abel]
        · right
          have h31 : (3 : Fin (3 * k + 1)) + 1 = 4 := Fin.ext (by
            rw [Fin.val_add, h3, h1, h4, Nat.mod_eq_of_lt (by omega)])
          rw [add_assoc, h31]
          refine ⟨fun h ↦ ?_, ?_⟩
          · rw [hxj] at h
            have hv := congrArg Fin.val (add_left_cancel h)
            rw [h4, h1] at hv; omega
          · rw [hmemP, add_sub_cancel_left, h4]; exact Or.inl ⟨by omega, by omega⟩
      have hl_dd : l ∈ doublyDomVertices (S q).carrier := by
        rw [mem_doublyDomVertices, hSq, Finset.mem_insert, Finset.mem_erase,
          Finset.mem_insert, Finset.mem_erase, Finset.mem_insert, Finset.mem_erase]
        have hl1_val : ((l - 1) - j).val = 3 * s.val + 1 := by
          have hle : (1 : Fin (3 * k + 1)) ≤ l - j := by rw [Fin.le_def, h1, hs_val]; omega
          rw [sub_right_comm, Fin.sub_val_of_le hle, hs_val, h1]; omega
        have hl1'_val : ((l + 1) - j).val = 3 * s.val + 3 := by
          rw [add_sub_right_comm, Fin.val_add, hs_val, h1, Nat.mod_eq_of_lt (by omega)]
        refine ⟨?_, ?_, ?_⟩
        · rintro (h | ⟨_, h⟩)
          · have hv := congrArg (fun z ↦ (z - j).val) h
            rw [hs_val, hx1j, add_sub_cancel_left, h2] at hv; omega
          · rw [hmemP, hs_val] at h; omega
        · right
          refine ⟨fun h ↦ ?_, ?_⟩
          · have hv := congrArg (fun z ↦ (z - j).val) h
            rw [hl1_val, hxj, add_sub_cancel_left, h1] at hv; omega
          · rw [hmemP, hl1_val]; exact Or.inl ⟨by omega, by omega⟩
        · right
          refine ⟨fun h ↦ ?_, ?_⟩
          · have hv := congrArg (fun z ↦ (z - j).val) h
            rw [hl1'_val, hxj, add_sub_cancel_left, h1] at hv; omega
          · rw [hmemP, hl1'_val]; exact Or.inr ⟨by omega, by omega⟩
      have hq : q.1 = s(j + 3, l) := by
        rw [← indepDomSetCycleToBracelet_braceletToIndepDomSetCycle hk q]
        exact (indepDomSetCycleToBracelet_eq_pair hk).mpr ⟨hne_jl, hj3_dd, hl_dd⟩
      exact ⟨l, j, j + 3, hp'.trans Sym2.eq_swap, hq.trans Sym2.eq_swap, Or.inl rfl⟩
    · exact False.elim (hsub_bad (by omega) (Or.inl ⟨hr_lt, hr_mod⟩))
  · by_cases hr3 : r = 3 * s.val + 3
    · have hs1_lt : s.val + 1 < k := by
        by_contra hge
        have hsk : s.val = k - 1 := by omega
        have hx1j : x + 1 = j := sub_eq_zero.mp <| Fin.ext (by
          rw [add_sub_right_comm, Fin.val_add, show (x - j).val = 3 * k by omega, h1,
            Nat.mod_self, Fin.val_zero])
        have hjq : j ∈ (S q).carrier := by rw [hSq, ← hx1j]; exact Finset.mem_insert_self _ _
        have hj1p : j + 1 ∈ (S p).carrier := by
          rw [hmemP, add_sub_cancel_left, h1]; exact Or.inl ⟨by omega, by omega⟩
        have hne1x : j + 1 ≠ x := fun h ↦ by
          have hv := congrArg (fun z ↦ (z - j).val) h
          rw [add_sub_cancel_left, h1] at hv; change 1 = r at hv; omega
        have hj1q : j + 1 ∈ (S q).carrier := by
          rw [hSq, Finset.mem_insert, Finset.mem_erase]; exact Or.inr ⟨hne1x, hj1p⟩
        have hne01 : j ≠ j + 1 := fun h ↦ by
          have hv := congrArg Fin.val (left_eq_add.mp h); rw [Fin.val_zero, h1] at hv; omega
        have hadj01 : (cycleGraph (3 * k + 1)).Adj j (j + 1) := by
          rw [cycleGraph_adj']; right; rw [add_sub_cancel_left]; exact h1
        exact (S q).isIndepDominating.isIndepSet hjq hj1q hne01 hadj01
      have hxl1 : x = l + 1 := sub_left_injective (b := j) (Fin.ext (by
        dsimp only
        rw [add_sub_right_comm, Fin.val_add, hs_val, h1, Nat.mod_eq_of_lt (by omega)]
        exact hr3))
      have hxl2 : x + 1 = l + 2 := by rw [hxl1, add_assoc, h11]
      have h4 : (4 : Fin (3 * k + 1)).val = 4 := by
        change 4 % (3 * k + 1) = 4; exact Nat.mod_eq_of_lt (by omega)
      have hl2_val : ((l + 2) - j).val = 3 * s.val + 4 := by
        rw [add_sub_right_comm, Fin.val_add, hs_val, h2, Nat.mod_eq_of_lt (by omega)]
      have hl3_val : ((l + 3) - j).val = 3 * s.val + 5 := by
        rw [add_sub_right_comm, Fin.val_add, hs_val, h3, Nat.mod_eq_of_lt (by omega)]
      have hl4_val : ((l + 4) - j).val = 3 * s.val + 6 := by
        rw [add_sub_right_comm, Fin.val_add, hs_val, h4, Nat.mod_eq_of_lt (by omega)]
      have hne_jl3 : j ≠ l + 3 := fun h ↦ by
        have hv := congrArg (fun z ↦ (z - j).val) h
        rw [sub_self, Fin.val_zero, hl3_val] at hv; omega
      have hj_dd : j ∈ doublyDomVertices (S q).carrier := by
        rw [mem_doublyDomVertices, hSq, Finset.mem_insert, Finset.mem_erase,
          Finset.mem_insert, Finset.mem_erase, Finset.mem_insert, Finset.mem_erase]
        have hjm1_val : ((j - 1) - j).val = 3 * k := by
          rw [sub_sub_cancel_left, Fin.val_neg', h1, Nat.mod_eq_of_lt (by omega)]; omega
        refine ⟨?_, ?_, ?_⟩
        · rintro (h | ⟨_, h⟩)
          · have hv := congrArg (fun z ↦ (z - j).val) h
            rw [sub_self, Fin.val_zero, hxl2, hl2_val] at hv; omega
          · rw [hmemP, sub_self, Fin.val_zero] at h; omega
        · right
          refine ⟨fun h ↦ ?_, ?_⟩
          · have hv := congrArg (fun z ↦ (z - j).val) h
            rw [hjm1_val] at hv; change 3 * k = r at hv; omega
          · rw [hmemP, hjm1_val]; exact Or.inr ⟨by omega, by omega⟩
        · right
          refine ⟨fun h ↦ ?_, ?_⟩
          · have hv := congrArg (fun z ↦ (z - j).val) h
            rw [add_sub_cancel_left, h1] at hv; change 1 = r at hv; omega
          · rw [hmemP, add_sub_cancel_left, h1]; exact Or.inl ⟨by omega, by omega⟩
      have hl3_dd : l + 3 ∈ doublyDomVertices (S q).carrier := by
        rw [mem_doublyDomVertices, hSq, Finset.mem_insert, Finset.mem_erase,
          Finset.mem_insert, Finset.mem_erase, Finset.mem_insert, Finset.mem_erase]
        refine ⟨?_, ?_, ?_⟩
        · rintro (h | ⟨_, h⟩)
          · have hv := congrArg (fun z ↦ (z - j).val) h
            rw [hl3_val, hxl2, hl2_val] at hv; omega
          · rw [hmemP, hl3_val] at h; omega
        · left; rw [hxl2, show (l + 3) - 1 = l + 2 by rw [← h12]; abel]
        · right
          have h31 : (3 : Fin (3 * k + 1)) + 1 = 4 := Fin.ext (by
            rw [Fin.val_add, h3, h1, h4, Nat.mod_eq_of_lt (by omega)])
          rw [add_assoc, h31]
          refine ⟨fun h ↦ ?_, ?_⟩
          · have hv := congrArg (fun z ↦ (z - j).val) h
            rw [hl4_val] at hv; change 3 * s.val + 6 = r at hv; omega
          · rw [hmemP, hl4_val]; exact Or.inr ⟨by omega, by omega⟩
      have hq : q.1 = s(j, l + 3) := by
        rw [← indepDomSetCycleToBracelet_braceletToIndepDomSetCycle hk q]
        exact (indepDomSetCycleToBracelet_eq_pair hk).mpr ⟨hne_jl3, hj_dd, hl3_dd⟩
      exact ⟨j, l, l + 3, hp', hq, Or.inl rfl⟩
    · exact False.elim (hsub_bad (by omega) (Or.inr ⟨by omega, hr_mod⟩))

/-- Explicit graph isomorphism between the $i$-graph of `cycleGraph (3 * k + 1)` and the
bracelet graph `braceletGraph k` for `1 ≤ k`. -/
def cycleModOneIGraphIsoBracelet {k : ℕ} (hk : 1 ≤ k) :
    iGraph (cycleGraph (3 * k + 1)) ≃g braceletGraph k where
  toEquiv := indepDomSetCycleEquivBracelet hk
  map_rel_iff' := by
    intro X Y
    obtain ⟨p, rfl⟩ := exists_bracelet_eq_of_indepDomSet hk X
    obtain ⟨q, rfl⟩ := exists_bracelet_eq_of_indepDomSet hk Y
    change (braceletGraph k).Adj
        (indepDomSetCycleToBracelet hk (braceletToIndepDomSetCycle hk p))
        (indepDomSetCycleToBracelet hk (braceletToIndepDomSetCycle hk q)) ↔
      (iGraph (cycleGraph (3 * k + 1))).Adj
        (braceletToIndepDomSetCycle hk p) (braceletToIndepDomSetCycle hk q)
    rw [indepDomSetCycleToBracelet_braceletToIndepDomSetCycle,
      indepDomSetCycleToBracelet_braceletToIndepDomSetCycle]
    constructor
    · intro hadj
      obtain ⟨a, b, c, hp, hq, hc | hc⟩ := (braceletGraph_adj).mp hadj
      · subst hc; exact iGraph_adj_bracelet_step hk hp hq
      · subst hc; exact (iGraph_adj_bracelet_step hk hq hp).symm
    · intro hadj
      obtain ⟨x, y, hslide⟩ := (iGraph_adj _ _ _).mp hadj
      have h1 := fin_val_one k hk
      rcases cycleGraph_adj'.mp hslide.2.1 with hxy | hyx
      · have hxy' : x = y + 1 := sub_eq_iff_eq_add'.mp (Fin.ext (hxy.trans h1.symm))
        rw [hxy'] at hslide
        exact (bracelet_adj_of_slide_add_one hk hslide.symm).symm
      · have hyx' : y = x + 1 := sub_eq_iff_eq_add'.mp (Fin.ext (hyx.trans h1.symm))
        rw [hyx'] at hslide
        exact bracelet_adj_of_slide_add_one hk hslide

/-- Definitional action of `cycleModOneIGraphIsoBracelet`. -/
lemma cycleModOneIGraphIsoBracelet_apply {k : ℕ} (hk : 1 ≤ k)
    (X : IndepDomSet (cycleGraph (3 * k + 1))) :
    cycleModOneIGraphIsoBracelet hk X = indepDomSetCycleToBracelet hk X :=
  rfl

/-- Pair characterization of the image of `X` under `cycleModOneIGraphIsoBracelet`. -/
@[simp]
lemma cycleModOneIGraphIsoBracelet_apply_pair {k : ℕ} (hk : 1 ≤ k)
    {X : IndepDomSet (cycleGraph (3 * k + 1))} {j l : Fin (3 * k + 1)} :
    (cycleModOneIGraphIsoBracelet hk X).1 = s(j, l) ↔
      j ≠ l ∧ j ∈ doublyDomVertices X.carrier ∧ l ∈ doublyDomVertices X.carrier :=
  indepDomSetCycleToBracelet_eq_pair hk

/-- Inverse image characterization of `cycleModOneIGraphIsoBracelet`. -/
@[simp]
lemma cycleModOneIGraphIsoBracelet_symm_apply {k : ℕ} (hk : 1 ≤ k) (p : BraceletVertex k) :
    (cycleModOneIGraphIsoBracelet hk).symm p = braceletToIndepDomSetCycle hk p :=
  rfl

/-- Existence of a graph isomorphism between `iGraph (cycleGraph (3 * k + 1))` and
`braceletGraph k` for `1 ≤ k`. -/
theorem iGraph_cycleGraph_mod_one_iso_bracelet {k : ℕ} (hk : 1 ≤ k) :
    Nonempty (iGraph (cycleGraph (3 * k + 1)) ≃g braceletGraph k) :=
  ⟨cycleModOneIGraphIsoBracelet hk⟩

end BraceletIso

/-! ### 4. Degrees and Exact Neighborhoods for $2 \le k$ -/

section DegreeAndNeighbors

/-- For `2 ≤ k`, every vertex of `iGraph (cycleGraph (3 * k + 1))` has degree `2` or `4`. -/
theorem iGraph_cycleGraph_mod_one_degree_two_or_four {k : ℕ} (hk : 2 ≤ k)
    (X : IndepDomSet (cycleGraph (3 * k + 1))) :
    (iGraph (cycleGraph (3 * k + 1))).degree X = 2 ∨
      (iGraph (cycleGraph (3 * k + 1))).degree X = 4 := by
  rw [← (cycleModOneIGraphIsoBracelet (Nat.le_of_succ_le hk)).degree_eq X]
  exact braceletGraph_degree_two_or_four hk _

/-- Type 1 neighbor characterization in `iGraph (cycleGraph (3 * k + 1))` for `2 ≤ k`: if `X`
maps to `{j, j + 2}`, then `{j, j + 5}` and `{j - 3, j + 2}` are valid bracelet vertices, are
precisely the neighbors of `X`, and `X` has degree `2`. -/
theorem iGraph_cycleGraph_mod_one_adj_type1 {k : ℕ} (hk : 2 ≤ k)
    {X : IndepDomSet (cycleGraph (3 * k + 1))} {j : Fin (3 * k + 1)}
    (hX : (cycleModOneIGraphIsoBracelet (Nat.le_of_succ_le hk) X).1 = s(j, j + 2)) :
    isBraceletPair k s(j, j + 5) ∧ isBraceletPair k s(j - 3, j + 2) ∧
      (∀ Y : IndepDomSet (cycleGraph (3 * k + 1)),
        (iGraph (cycleGraph (3 * k + 1))).Adj X Y ↔
          (cycleModOneIGraphIsoBracelet (Nat.le_of_succ_le hk) Y).1 = s(j, j + 5) ∨
            (cycleModOneIGraphIsoBracelet (Nat.le_of_succ_le hk) Y).1 = s(j - 3, j + 2)) ∧
      (iGraph (cycleGraph (3 * k + 1))).degree X = 2 := by
  let e := cycleModOneIGraphIsoBracelet (Nat.le_of_succ_le hk)
  obtain ⟨h5, h3, hadj⟩ := braceletGraph_adj_type1 hk hX
  refine ⟨h5, h3, fun Y ↦ ?_, ?_⟩
  · rw [← e.map_rel_iff, hadj (e Y)]
  · rw [← e.degree_eq X]; exact braceletGraph_degree_type1 hk ⟨j, hX⟩

/-- Type 2 neighbor characterization in `iGraph (cycleGraph (3 * k + 1))` for `1 ≤ k`: if `X`
maps to `{j, l}` not of the form `{m, m + 2}`, then `l = j + 3s + 2` for some `1 ≤ s < k - 1`
(forcing `3 ≤ k`), the four neighbors `{j, l + 3}`, `{j, l - 3}`, `{j + 3, l}`, `{j - 3, l}` are
all valid bracelet vertices and are precisely the neighbors of `X`, and `X` has degree `4`. -/
theorem iGraph_cycleGraph_mod_one_adj_type2 {k : ℕ} (hk : 1 ≤ k)
    {X : IndepDomSet (cycleGraph (3 * k + 1))} {j l : Fin (3 * k + 1)}
    (hX : (cycleModOneIGraphIsoBracelet hk X).1 = s(j, l))
    (htype : ¬ ∃ m : Fin (3 * k + 1), s(j, l) = s(m, m + 2)) :
    (∃ s : Fin k, 1 ≤ s.val ∧ s.val + 1 < k ∧
        l = j + ⟨3 * s.val + 2, by have := s.isLt; omega⟩) ∧
      isBraceletPair k s(j, l + 3) ∧ isBraceletPair k s(j, l - 3) ∧
      isBraceletPair k s(j + 3, l) ∧ isBraceletPair k s(j - 3, l) ∧
      (∀ Y : IndepDomSet (cycleGraph (3 * k + 1)),
        (iGraph (cycleGraph (3 * k + 1))).Adj X Y ↔
          (cycleModOneIGraphIsoBracelet hk Y).1 = s(j, l + 3) ∨
            (cycleModOneIGraphIsoBracelet hk Y).1 = s(j, l - 3) ∨
            (cycleModOneIGraphIsoBracelet hk Y).1 = s(j + 3, l) ∨
            (cycleModOneIGraphIsoBracelet hk Y).1 = s(j - 3, l)) ∧
      (iGraph (cycleGraph (3 * k + 1))).degree X = 4 := by
  let e := cycleModOneIGraphIsoBracelet hk
  obtain ⟨s, hs⟩ := isBraceletPair_iff_exists_step.mp (hX ▸ (e X).2)
  have hslt := s.isLt
  have h2 := fin_val_two k hk
  have hs_ne0 : 1 ≤ s.val := by
    by_contra hs0
    have hs0' : s.val = 0 := by omega
    apply htype; refine ⟨j, ?_⟩
    have hl : l = j + 2 := sub_eq_iff_eq_add'.mp (Fin.ext (by rw [hs, hs0', h2]))
    rw [hl]
  have hs1_lt : s.val + 1 < k := by
    by_contra hge
    have hsk : s.val = k - 1 := by omega
    apply htype; refine ⟨l, ?_⟩
    have hjl : (j - l).val = 2 := by
      rw [← neg_sub l j, Fin.val_neg', hs, Nat.mod_eq_of_lt (by omega)]
      omega
    have hj : j = l + 2 := sub_eq_iff_eq_add'.mp (Fin.ext (hjl.trans h2.symm))
    rw [hj, Sym2.eq_swap]
  have hk2 : 2 ≤ k := by omega
  have hl : l = j + ⟨3 * s.val + 2, by omega⟩ := sub_eq_iff_eq_add'.mp (Fin.ext hs)
  have htype' : ¬ ∃ m : Fin (3 * k + 1), (e X).1 = s(m, m + 2) := by rwa [hX]
  obtain ⟨h1, h2p, h3, h4, hadj⟩ := braceletGraph_adj_type2 hk2 htype' hX
  refine ⟨⟨s, hs_ne0, hs1_lt, hl⟩, h1, h2p, h3, h4, fun Y ↦ ?_, ?_⟩
  · rw [← e.map_rel_iff, hadj (e Y)]
  · rw [← e.degree_eq X]; exact braceletGraph_degree_type2 hk2 htype'

end DegreeAndNeighbors

/-! ### 5. Counterexamples at $k = 1$ ($C_4$) and Concrete Checks -/

section CounterexamplesAndChecks

/-- The bracelet graph $\mathfrak{B}_1$ is isomorphic to the edgeless graph on `2` vertices. -/
theorem braceletGraph_one_iso_bot :
    Nonempty (braceletGraph 1 ≃g (⊥ : SimpleGraph (Fin 2))) := by
  have hcard : Fintype.card (BraceletVertex 1) = 2 := by
    rw [card_braceletVertex 1 le_rfl]
  let e : BraceletVertex 1 ≃ Fin 2 := Fintype.equivFinOfCardEq hcard
  refine ⟨{ toEquiv := e, map_rel_iff' := fun {p q} ↦ ?_ }⟩
  rw [bot_adj, false_iff]
  intro hadj
  obtain ⟨a, b, c, hp, hq, hc⟩ := (braceletGraph_adj).mp hadj
  obtain ⟨s, hs⟩ := isBraceletPair_iff_exists_step.mp (hp ▸ p.2)
  obtain ⟨s', hs'⟩ := isBraceletPair_iff_exists_step.mp (hq ▸ q.2)
  have hs0 : s.val = 0 := by omega
  have hs'0 : s'.val = 0 := by omega
  have hba : (b - a).val = 2 := by rw [hs, hs0]
  have hca : (c - a).val = 2 := by rw [hs', hs'0]
  rcases hc with rfl | rfl
  · rw [add_sub_right_comm, Fin.val_add, hba] at hca
    change (2 + 3 % 4) % 4 = 2 at hca; omega
  · rw [add_sub_right_comm, Fin.val_add, hca] at hba
    change (2 + 3 % 4) % 4 = 2 at hba; omega

/-- Every vertex of `iGraph (cycleGraph 4)` has degree `0` (counterexample to unrestricted
degree `2` or `4` at `k = 1`). -/
theorem iGraph_cycleGraph_four_degree_zero (X : IndepDomSet (cycleGraph 4)) :
    (iGraph (cycleGraph 4)).degree X = 0 := by
  obtain ⟨e₂⟩ := braceletGraph_one_iso_bot
  let e : iGraph (cycleGraph 4) ≃g (⊥ : SimpleGraph (Fin 2)) :=
    (cycleModOneIGraphIsoBracelet (k := 1) le_rfl).trans e₂
  rw [← e.degree_eq X, ← card_neighborFinset_eq_degree, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  intro y hy
  rw [mem_neighborFinset, bot_adj] at hy
  exact hy

/-- Explicit $C_4$ (`k = 1`) Type 1 counterexample: `X₀ = {1, 3}` maps to `s(0, 0 + 2)`, yet
neither `s(0, 5)` nor `s(-3, 2)` is a valid bracelet vertex of $\mathfrak{B}_1$, and `X₀` has
degree `0` in `iGraph (cycleGraph 4)`. -/
theorem cycleGraph_four_type1_counterexample :
    ∃ X₀ : IndepDomSet (cycleGraph 4),
      X₀.carrier = {1, 3} ∧
        (cycleModOneIGraphIsoBracelet (k := 1) le_rfl X₀).1 = s(0, 0 + 2) ∧
        ¬ isBraceletPair 1 s(0, 5) ∧
        ¬ isBraceletPair 1 s(-3, 2) ∧
        (iGraph (cycleGraph 4)).degree X₀ = 0 := by
  let p₀ : BraceletVertex 1 := ⟨s(0, 2), 0, ⟨0, by decide⟩, rfl⟩
  let X₀ := braceletToIndepDomSetCycle (k := 1) le_rfl p₀
  have hcar : X₀.carrier = {1, 3} := by
    change braceletToFinset 1 p₀ = {1, 3}
    rw [braceletToFinset_eq_union (j := (0 : Fin 4)) (s := ⟨0, by decide⟩) rfl]; decide
  have hiso : (cycleModOneIGraphIsoBracelet (k := 1) le_rfl X₀).1 = s(0, 0 + 2) := by
    change (indepDomSetCycleToBracelet le_rfl (braceletToIndepDomSetCycle le_rfl p₀)).1 = _
    rw [indepDomSetCycleToBracelet_braceletToIndepDomSetCycle]; decide
  have hnot1 : ¬ isBraceletPair 1 s(0, 5) := by
    rw [isBraceletPair_iff_exists_step]
    rintro ⟨s, hs⟩
    have := s.isLt
    have hv : (5 - 0 : Fin 4).val = 1 := by decide
    rw [hv] at hs; omega
  have hnot2 : ¬ isBraceletPair 1 s(-3, 2) := by
    rw [isBraceletPair_iff_exists_step]
    rintro ⟨s, hs⟩
    have := s.isLt
    have hv : (2 - (-3 : Fin 4)).val = 1 := by decide
    rw [hv] at hs; omega
  exact ⟨X₀, hcar, hiso, hnot1, hnot2, iGraph_cycleGraph_four_degree_zero X₀⟩

/-- Number of $i$-sets of `cycleGraph (3 * k + 1)` derived via the bracelet bijection (`1 ≤ k`).
-/
theorem card_indepDomSet_cycleGraph_mod_one_of_bracelet {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (IndepDomSet (cycleGraph (3 * k + 1))) = k * (3 * k + 1) / 2 := by
  rw [Fintype.card_congr (indepDomSetCycleEquivBracelet hk), card_braceletVertex k hk]

/-- Concrete check of the vertex counts of $\mathfrak{B}_2, \mathfrak{B}_3, \mathfrak{B}_4$, and
$\mathfrak{B}_5$ (`7, 15, 26, 40`). -/
theorem braceletVertex_cards_two_to_five :
    Fintype.card (BraceletVertex 2) = 7 ∧
      Fintype.card (BraceletVertex 3) = 15 ∧
      Fintype.card (BraceletVertex 4) = 26 ∧
      Fintype.card (BraceletVertex 5) = 40 := by
  rw [card_braceletVertex 2 (by omega), card_braceletVertex 3 (by omega),
    card_braceletVertex 4 (by omega), card_braceletVertex 5 (by omega)]
  decide

/-- Concrete check on $C_{13}$ (`k = 4`): the $i$-sets `{1, 3, 6, 9, 12}` and `{1, 4, 6, 9, 12}`
map to `s(0, 2)` and `s(0, 5)` and are adjacent in `iGraph (cycleGraph 13)`. -/
theorem cycleGraph_thirteen_fig_adj :
    ∃ X Y : IndepDomSet (cycleGraph 13),
      X.carrier = {1, 3, 6, 9, 12} ∧
        Y.carrier = {1, 4, 6, 9, 12} ∧
        (cycleModOneIGraphIsoBracelet (k := 4) (by omega) X).1 = s(0, 2) ∧
        (cycleModOneIGraphIsoBracelet (k := 4) (by omega) Y).1 = s(0, 5) ∧
        (iGraph (cycleGraph 13)).Adj X Y := by
  let p : BraceletVertex 4 := ⟨s(0, 2), 0, ⟨0, by decide⟩, rfl⟩
  let q : BraceletVertex 4 := ⟨s(0, 5), 0, ⟨1, by decide⟩, rfl⟩
  let X := braceletToIndepDomSetCycle (k := 4) (by omega) p
  let Y := braceletToIndepDomSetCycle (k := 4) (by omega) q
  have hXcar : X.carrier = {1, 3, 6, 9, 12} := by
    change braceletToFinset 4 p = {1, 3, 6, 9, 12}
    rw [braceletToFinset_eq_union (j := (0 : Fin 13)) (s := ⟨0, by decide⟩) rfl]; decide
  have hYcar : Y.carrier = {1, 4, 6, 9, 12} := by
    change braceletToFinset 4 q = {1, 4, 6, 9, 12}
    rw [braceletToFinset_eq_union (j := (0 : Fin 13)) (s := ⟨1, by decide⟩) rfl]; decide
  have hXp : (cycleModOneIGraphIsoBracelet (k := 4) (by omega) X).1 = s(0, 2) := by
    change (indepDomSetCycleToBracelet (by omega) (braceletToIndepDomSetCycle _ p)).1 = _
    rw [indepDomSetCycleToBracelet_braceletToIndepDomSetCycle]
  have hYq : (cycleModOneIGraphIsoBracelet (k := 4) (by omega) Y).1 = s(0, 5) := by
    change (indepDomSetCycleToBracelet (by omega) (braceletToIndepDomSetCycle _ q)).1 = _
    rw [indepDomSetCycleToBracelet_braceletToIndepDomSetCycle]
  have hadj : (iGraph (cycleGraph 13)).Adj X Y := by
    rw [← (cycleModOneIGraphIsoBracelet (k := 4) (by omega)).map_rel_iff]
    change (braceletGraph 4).Adj
        (indepDomSetCycleToBracelet (by omega) (braceletToIndepDomSetCycle _ p))
        (indepDomSetCycleToBracelet (by omega) (braceletToIndepDomSetCycle _ q))
    rw [indepDomSetCycleToBracelet_braceletToIndepDomSetCycle,
      indepDomSetCycleToBracelet_braceletToIndepDomSetCycle]
    exact ⟨0, 2, 5, rfl, rfl, Or.inl rfl⟩
  exact ⟨X, Y, hXcar, hYcar, hXp, hYq, hadj⟩

end CounterexamplesAndChecks

end Papers.arxiv_2303_08190
