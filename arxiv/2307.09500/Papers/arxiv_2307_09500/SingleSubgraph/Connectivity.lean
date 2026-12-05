module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyung-Su Kim, Hosho Katsura, "Exact
   hole-induced $SU(N)$ flavor-singlets in certain $U=\infty$ $SU(N)$ Hubbard models",
   arXiv:2307.09500 (v1), https://arxiv.org/abs/2307.09500v1, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.013307. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Single-Hole Connectivity Condition and Graph Criteria (Fig. 1(a),(c))

Formalization of the single-hole connectivity condition for an `(N + 1)`-site simple graph `G`
(Section II, , below Eq. (6), and Fig. 1(a),(c), of Kim and Katsura,
`arXiv:2307.09500v1`), together with sufficient graph criteria: any graph containing an
`(N + 1)`-cycle plus a triangle chord (Fig. 1(c)) and the complete graph `⊤` (Fig. 1(a),(b),(d))
satisfy the connectivity condition for `N ≥ 2`.

## Main declarations

* `HopStep`, `hopStep_def`: single nearest-neighbor hole-hopping step between permutations in
  `Equiv.Perm (Fin (N + 1))`.
* `SatisfiesConnectivityCondition`, `satisfiesConnectivityCondition_def`: transitivity of all
  `(N + 1)!` signed permutation configurations under single-hole hops along edges of `G`.
* `satisfiesConnectivityCondition_of_cycle_and_chord`: Fig. 1(c) cycle-plus-triangle-chord
  criterion for `N ≥ 2`.
* `satisfiesConnectivityCondition_top`: Fig. 1(a),(b),(d) complete-graph criterion for `N ≥ 2`.

## Source correspondence

* `main.tex` (`arXiv:2307.09500v1`), Section
  (below Eq. (6)) and Fig. 1(a)–(d).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_09500

section ConnectivityCondition

/-- A single nearest-neighbor hole-hopping step between signed permutation configurations:
the hole at site `e j` (`α j = 0`) swaps with an adjacent occupied site `e i` (`G.Adj (e i) (e j)`),
updating the permutation to `β = α * Equiv.swap i j`. -/
def HopStep {V : Type*} [Preorder V] (G : SimpleGraph V) {N : ℕ}
    (e : Fin (N + 1) ≃o V) (α β : Equiv.Perm (Fin (N + 1))) : Prop :=
  ∃ i j : Fin (N + 1), i ≠ j ∧ G.Adj (e i) (e j) ∧ α j = 0 ∧ β = α * Equiv.swap i j

/-- Definitional expansion of `HopStep`. -/
theorem hopStep_def {V : Type*} [Preorder V] (G : SimpleGraph V) {N : ℕ}
    (e : Fin (N + 1) ≃o V) (α β : Equiv.Perm (Fin (N + 1))) :
    HopStep G e α β ↔
      ∃ i j : Fin (N + 1), i ≠ j ∧ G.Adj (e i) (e j) ∧ α j = 0 ∧ β = α * Equiv.swap i j :=
  Iff.rfl

/-- Single-hole connectivity condition (Section II, below Eq. (6)): every signed permutation
state `|τ⟩` is reachable from every other `|σ⟩` by repeated nearest-neighbor single-hole hops
along edges of `G`. -/
def SatisfiesConnectivityCondition {V : Type*} [Preorder V] (G : SimpleGraph V)
    {N : ℕ} (e : Fin (N + 1) ≃o V) : Prop :=
  ∀ σ τ : Equiv.Perm (Fin (N + 1)), Relation.ReflTransGen (HopStep G e) σ τ

/-- Definitional expansion of `SatisfiesConnectivityCondition`. -/
theorem satisfiesConnectivityCondition_def {V : Type*} [Preorder V] (G : SimpleGraph V)
    {N : ℕ} (e : Fin (N + 1) ≃o V) :
    SatisfiesConnectivityCondition G e ↔
      ∀ σ τ : Equiv.Perm (Fin (N + 1)), Relation.ReflTransGen (HopStep G e) σ τ :=
  Iff.rfl

private lemma hopStep_symm {V : Type*} [Preorder V] {G : SimpleGraph V} {N : ℕ}
    {e : Fin (N + 1) ≃o V} {α β : Equiv.Perm (Fin (N + 1))} (h : HopStep G e α β) :
    HopStep G e β α := by
  obtain ⟨i, j, hij, hadj, hj, rfl⟩ := h
  refine ⟨j, i, hij.symm, hadj.symm, by simp [hj], ?_⟩
  rw [Equiv.swap_comm, mul_assoc, Equiv.swap_mul_self, mul_one]

private lemma reachable_symm {V : Type*} [Preorder V] {G : SimpleGraph V} {N : ℕ}
    {e : Fin (N + 1) ≃o V} {α β : Equiv.Perm (Fin (N + 1))}
    (h : Relation.ReflTransGen (HopStep G e) α β) :
    Relation.ReflTransGen (HopStep G e) β α := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact (Relation.ReflTransGen.single (hopStep_symm hstep)).trans ih

private lemma reachable_mul_left {V : Type*} [Preorder V] {G : SimpleGraph V} {N : ℕ}
    {e : Fin (N + 1) ≃o V} {γ α β : Equiv.Perm (Fin (N + 1))} (hγ0 : γ 0 = 0)
    (h : Relation.ReflTransGen (HopStep G e) α β) :
    Relation.ReflTransGen (HopStep G e) (γ * α) (γ * β) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    obtain ⟨i, j, hij, hadj, hj, rfl⟩ := hstep
    exact ih.trans (Relation.ReflTransGen.single
      ⟨i, j, hij, hadj, by simp [hj, hγ0], by rw [mul_assoc]⟩)

private lemma reachable_one_mul {V : Type*} [Preorder V] {G : SimpleGraph V} {N : ℕ}
    {e : Fin (N + 1) ≃o V} {g ρ : Equiv.Perm (Fin (N + 1))}
    (hg : Relation.ReflTransGen (HopStep G e) 1 g) (hg0 : g 0 = 0)
    (hρ : Relation.ReflTransGen (HopStep G e) 1 ρ) :
    Relation.ReflTransGen (HopStep G e) 1 (g * ρ) := by
  simpa using hg.trans (reachable_mul_left hg0 hρ)

private lemma reachable_one_inv {V : Type*} [Preorder V] {G : SimpleGraph V} {N : ℕ}
    {e : Fin (N + 1) ≃o V} {g : Equiv.Perm (Fin (N + 1))}
    (hg : Relation.ReflTransGen (HopStep G e) 1 g) (hg0 : g 0 = 0) :
    Relation.ReflTransGen (HopStep G e) 1 g⁻¹ := by
  have hinv0 : g⁻¹ 0 = 0 := by rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]; exact hg0.symm
  have h1 := reachable_mul_left hinv0 hg
  rw [mul_one, inv_mul_cancel] at h1
  exact reachable_symm h1

private def finOf (N k : ℕ) (hk : k < N + 1) : Fin (N + 1) := ⟨k, hk⟩

private lemma finOf_ne {N a b : ℕ} {ha : a < N + 1} {hb : b < N + 1} (hab : a ≠ b) :
    finOf N a ha ≠ finOf N b hb := fun h ↦ hab (congr_arg Fin.val h)

private lemma finOf_zero {N : ℕ} : finOf N 0 (Nat.zero_lt_succ N) = 0 := rfl

private noncomputable def walkPrefix {N : ℕ} : ∀ (m : ℕ), m ≤ N → Equiv.Perm (Fin (N + 1))
  | 0, _ => 1
  | m + 1, hm =>
    walkPrefix m (Nat.le_of_succ_le hm) *
      Equiv.swap (finOf N (m + 1) (Nat.lt_succ_of_le hm))
        (finOf N m (Nat.lt_of_le_of_lt (Nat.le_of_succ_le hm) (Nat.lt_succ_self N)))

private lemma walkPrefix_spec {N : ℕ} :
    ∀ {m : ℕ} (hm : m ≤ N),
      walkPrefix m hm (finOf N m (Nat.lt_succ_of_le hm)) = 0 ∧
      (∀ (r : ℕ) (hr : r < m),
        walkPrefix m hm (finOf N r (by omega)) = finOf N (r + 1) (by omega)) ∧
      (∀ (r : ℕ) (_hgt : m < r) (hrN : r ≤ N),
        walkPrefix m hm (finOf N r (by omega)) = finOf N r (by omega))
  | 0, _ => ⟨rfl, fun _ hr ↦ absurd hr (Nat.not_lt_zero _), fun _ _ _ ↦ rfl⟩
  | m + 1, hm => by
    obtain ⟨ih0, ih_lt, ih_gt⟩ := walkPrefix_spec (Nat.le_of_succ_le hm)
    refine ⟨by simp [walkPrefix, ih0], fun r hr ↦ ?_, fun r hgt hrN ↦ ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
      · have hne1 : finOf N r (by omega) ≠ finOf N (m + 1) (Nat.lt_succ_of_le hm) :=
          finOf_ne (by omega)
        have hne2 : finOf N r (by omega) ≠
            finOf N m (Nat.lt_of_le_of_lt (Nat.le_of_succ_le hm) (Nat.lt_succ_self N)) :=
          finOf_ne (by omega)
        simp only [walkPrefix, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2,
          ih_lt r hlt]
      · simp [walkPrefix, ih_gt (r + 1) (Nat.lt_succ_self r) hm]
    · have hne1 : finOf N r (by omega) ≠ finOf N (m + 1) (Nat.lt_succ_of_le hm) :=
        finOf_ne (by omega)
      have hne2 : finOf N r (by omega) ≠
          finOf N m (Nat.lt_of_le_of_lt (Nat.le_of_succ_le hm) (Nat.lt_succ_self N)) :=
        finOf_ne (by omega)
      simp only [walkPrefix, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2,
        ih_gt r (by omega) hrN]

private lemma reachable_walkPrefix {N : ℕ} {G : SimpleGraph (Fin (N + 1))}
    (hcycle : ∀ k : Fin (N + 1), G.Adj k (k + 1)) :
    ∀ {m : ℕ} (hm : m ≤ N),
      Relation.ReflTransGen (HopStep G (OrderIso.refl (Fin (N + 1)))) 1 (walkPrefix m hm)
  | 0, _ => Relation.ReflTransGen.refl
  | m + 1, hm => by
    have hm' := Nat.le_of_succ_le hm
    have hsucc : finOf N m (by omega) + 1 = finOf N (m + 1) (Nat.lt_succ_of_le hm) := by
      ext; simp [Fin.val_add, finOf, Nat.mod_eq_of_lt (by omega : m + 1 < N + 1)]
    have hadj : G.Adj (finOf N (m + 1) (Nat.lt_succ_of_le hm)) (finOf N m (by omega)) :=
      hsucc ▸ (hcycle (finOf N m (by omega))).symm
    exact (reachable_walkPrefix hcycle hm').trans (Relation.ReflTransGen.single
      ⟨_, _, G.ne_of_adj hadj, hadj, (walkPrefix_spec hm').1, rfl⟩)

private lemma reachable_triangle_swap {N : ℕ} (hN : 2 ≤ N) {G : SimpleGraph (Fin (N + 1))}
    (hcycle : ∀ k : Fin (N + 1), G.Adj k (k + 1)) (hchord : G.Adj 0 2) :
    Relation.ReflTransGen (HopStep G (OrderIso.refl (Fin (N + 1)))) 1 (Equiv.swap 1 2) := by
  have h01 : (0 : Fin (N + 1)) + 1 = 1 := by
    ext; simp [Nat.mod_eq_of_lt (by omega : 1 < N + 1)]
  have h12 : (1 : Fin (N + 1)) + 1 = 2 := by
    ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < N + 1),
      Nat.mod_eq_of_lt (by omega : 2 < N + 1)]
  have hadj10 : G.Adj 1 0 := by rw [← h01]; exact (hcycle 0).symm
  have hadj21 : G.Adj 2 1 := by rw [← h12]; exact (hcycle 1).symm
  have hs1 : HopStep G (OrderIso.refl _) 1 (1 * Equiv.swap 1 0) :=
    ⟨1, 0, G.ne_of_adj hadj10, hadj10, rfl, rfl⟩
  have hs2 : HopStep G (OrderIso.refl _) (1 * Equiv.swap 1 0)
      (1 * Equiv.swap 1 0 * Equiv.swap 2 1) :=
    ⟨2, 1, G.ne_of_adj hadj21, hadj21, by simp, rfl⟩
  have hs3 : HopStep G (OrderIso.refl _) (1 * Equiv.swap 1 0 * Equiv.swap 2 1)
      (1 * Equiv.swap 1 0 * Equiv.swap 2 1 * Equiv.swap 0 2) :=
    ⟨0, 2, G.ne_of_adj hchord, hchord, by simp, rfl⟩
  have htri : (1 : Equiv.Perm (Fin (N + 1))) * Equiv.swap 1 0 * Equiv.swap 2 1 * Equiv.swap 0 2 =
      Equiv.swap 1 2 := by
    refine Equiv.ext fun x ↦ ?_
    simp only [one_mul, Equiv.Perm.mul_apply, Equiv.swap_apply_def]; split_ifs <;> simp_all
  exact htri ▸ (Relation.ReflTransGen.single hs1).trans
    ((Relation.ReflTransGen.single hs2).trans (Relation.ReflTransGen.single hs3))

private noncomputable def cyclePerm {N : ℕ} : Equiv.Perm (Fin (N + 1)) :=
  walkPrefix N le_rfl * Equiv.swap (finOf N 0 (Nat.zero_lt_succ N)) (finOf N N (Nat.lt_succ_self N))

private lemma cyclePerm_zero {N : ℕ} : cyclePerm (N := N) 0 = 0 := by
  simp [cyclePerm, finOf_zero, (walkPrefix_spec le_rfl).1]

private lemma cyclePerm_apply_nat {N r : ℕ} (hr1 : 1 ≤ r) (hrN : r < N) :
    cyclePerm (N := N) (finOf N r (by omega)) = finOf N (r + 1) (by omega) := by
  have hne1 : finOf N r (by omega) ≠ finOf N 0 (Nat.zero_lt_succ N) := finOf_ne (by omega)
  have hne2 : finOf N r (by omega) ≠ finOf N N (Nat.lt_succ_self N) := finOf_ne (by omega)
  simp only [cyclePerm, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2,
    (walkPrefix_spec le_rfl).2.1 r hrN]

private lemma reachable_cyclePerm {N : ℕ} {G : SimpleGraph (Fin (N + 1))}
    (hcycle : ∀ k : Fin (N + 1), G.Adj k (k + 1)) :
    Relation.ReflTransGen (HopStep G (OrderIso.refl (Fin (N + 1)))) 1 (cyclePerm (N := N)) := by
  have hlast : finOf N N (Nat.lt_succ_self N) + 1 = 0 := by ext; simp [Fin.val_add, finOf]
  have hadj : G.Adj (finOf N 0 (Nat.zero_lt_succ N)) (finOf N N (Nat.lt_succ_self N)) := by
    rw [finOf_zero, ← hlast]; exact (hcycle (finOf N N (Nat.lt_succ_self N))).symm
  exact (reachable_walkPrefix hcycle le_rfl).trans (Relation.ReflTransGen.single
    ⟨finOf N 0 (Nat.zero_lt_succ N), finOf N N (Nat.lt_succ_self N),
      G.ne_of_adj hadj, hadj, (walkPrefix_spec le_rfl).1, rfl⟩)

/-- **Fig. 1(c) Cycle + Triangle Chord Criterion**: for `N ≥ 2`, any simple graph `G` on
`Fin (N + 1)` containing the `(N + 1)`-cycle `0 - 1 - ... - N - 0` and the triangle chord `0 - 2`
satisfies `SatisfiesConnectivityCondition G (OrderIso.refl (Fin (N + 1)))`. -/
theorem satisfiesConnectivityCondition_of_cycle_and_chord {N : ℕ} (hN : 2 ≤ N)
    {G : SimpleGraph (Fin (N + 1))} (hcycle : ∀ k : Fin (N + 1), G.Adj k (k + 1))
    (hchord : G.Adj 0 2) :
    SatisfiesConnectivityCondition G (OrderIso.refl (Fin (N + 1))) := by
  have hcyc := reachable_cyclePerm hcycle
  have htri := reachable_triangle_swap hN hcycle hchord
  have hadj_swap : ∀ (k : ℕ) (hk : k + 1 < N),
      Relation.ReflTransGen (HopStep G (OrderIso.refl (Fin (N + 1)))) 1
        (Equiv.swap (finOf N (k + 1) (by omega)) (finOf N (k + 2) (by omega))) := by
    intro k hk; induction k with
    | zero =>
      have h1 : finOf N 1 (by omega) = 1 := by
        ext; simp [finOf, Nat.mod_eq_of_lt (by omega : 1 < N + 1)]
      have h2 : finOf N 2 (by omega) = 2 := by
        ext; simp [finOf, Nat.mod_eq_of_lt (by omega : 2 < N + 1)]
      rwa [h1, h2]
    | succ k ih =>
      have hconj : cyclePerm (N := N) *
          Equiv.swap (finOf N (k + 1) (by omega)) (finOf N (k + 2) (by omega)) *
          (cyclePerm (N := N))⁻¹ =
          Equiv.swap (finOf N (k + 2) (by omega)) (finOf N (k + 3) (by omega)) := by
        refine Equiv.ext fun x ↦ ?_
        simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.swap_apply_def]
        by_cases hx1 : x = finOf N (k + 2) (by omega)
        · subst hx1
          have hsym1 : (cyclePerm (N := N)).symm (finOf N (k + 2) (by omega)) =
              finOf N (k + 1) (by omega) :=
            (Equiv.symm_apply_eq _).mpr (cyclePerm_apply_nat (by omega) (by omega)).symm
          rw [hsym1, ite_eq_left rfl, cyclePerm_apply_nat (by omega) (by omega), ite_eq_left rfl]
        · by_cases hx2 : x = finOf N (k + 3) (by omega)
          · subst hx2
            have hsym2 : (cyclePerm (N := N)).symm (finOf N (k + 3) (by omega)) =
                finOf N (k + 2) (by omega) :=
              (Equiv.symm_apply_eq _).mpr (cyclePerm_apply_nat (by omega) (by omega)).symm
            rw [hsym2, ite_eq_right (finOf_ne (by omega)), ite_eq_left rfl,
              cyclePerm_apply_nat (by omega) (by omega), ite_eq_right hx1, ite_eq_left rfl]
          · have hsym_ne1 : (cyclePerm (N := N)).symm x ≠ finOf N (k + 1) (by omega) := fun h ↦
              hx1 (((Equiv.symm_apply_eq _).mp h).trans (cyclePerm_apply_nat (by omega) (by omega)))
            have hsym_ne2 : (cyclePerm (N := N)).symm x ≠ finOf N (k + 2) (by omega) := fun h ↦
              hx2 (((Equiv.symm_apply_eq _).mp h).trans (cyclePerm_apply_nat (by omega) (by omega)))
            rw [ite_eq_right hsym_ne1, ite_eq_right hsym_ne2, Equiv.apply_symm_apply,
              ite_eq_right hx1, ite_eq_right hx2]
      rw [← hconj]
      have hne1 : finOf N 0 (Nat.zero_lt_succ N) ≠ finOf N (k + 1) (by omega) := finOf_ne (by omega)
      have hne2 : finOf N 0 (Nat.zero_lt_succ N) ≠ finOf N (k + 2) (by omega) := finOf_ne (by omega)
      have hs0 : Equiv.swap (finOf N (k + 1) (by omega)) (finOf N (k + 2) (by omega)) 0 = 0 := by
        rw [← finOf_zero]; exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
      exact reachable_one_mul (reachable_one_mul hcyc cyclePerm_zero (ih (by omega)))
        (by simp [cyclePerm_zero, hs0]) (reachable_one_inv hcyc cyclePerm_zero)
  have hany_swap : ∀ (d a b : ℕ) (ha1 : 1 ≤ a) (hab : a < b) (hbN : b ≤ N), b - a = d →
      Relation.ReflTransGen (HopStep G (OrderIso.refl (Fin (N + 1)))) 1
        (Equiv.swap (finOf N a (by omega)) (finOf N b (by omega))) := by
    intro d; induction d with
    | zero => intro _ _ _ hab _ hd; omega
    | succ d ih =>
      intro a b ha1 hab hbN hd
      rcases Nat.eq_zero_or_pos d with rfl | hdpos
      · have h1 : finOf N (a - 1 + 1) (by omega) = finOf N a (by omega) := by
          ext; simp [finOf]; omega
        have h2 : finOf N (a - 1 + 2) (by omega) = finOf N b (by omega) := by
          ext; simp [finOf]; omega
        have hs := hadj_swap (a - 1) (by omega); rwa [h1, h2] at hs
      · have ih1 := ih a (b - 1) ha1 (by omega) (by omega) (by omega)
        have hadj := hadj_swap (b - 2) (by omega)
        have hb1 : finOf N (b - 2 + 1) (by omega) = finOf N (b - 1) (by omega) := by
          ext; simp [finOf]; omega
        have hb2 : finOf N (b - 2 + 2) (by omega) = finOf N b (by omega) := by
          ext; simp [finOf]; omega
        rw [hb1, hb2] at hadj
        have htriple :
            Equiv.swap (finOf N a (by omega)) (finOf N (b - 1) (by omega)) *
              Equiv.swap (finOf N (b - 1) (by omega)) (finOf N b (by omega)) *
              Equiv.swap (finOf N a (by omega)) (finOf N (b - 1) (by omega)) =
            Equiv.swap (finOf N a (by omega)) (finOf N b (by omega)) := by
          refine Equiv.ext fun x ↦ ?_
          have hne1 : finOf N a (by omega) ≠ finOf N (b - 1) (by omega) := finOf_ne (by omega)
          have hne2 : finOf N a (by omega) ≠ finOf N b (by omega) := finOf_ne (by omega)
          have hne3 : finOf N (b - 1) (by omega) ≠ finOf N b (by omega) := finOf_ne (by omega)
          simp only [Equiv.Perm.mul_apply]
          by_cases hx1 : x = finOf N a (by omega)
          · subst hx1
            rw [Equiv.swap_apply_left, Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne hne2.symm hne3.symm, Equiv.swap_apply_left]
          · by_cases hx2 : x = finOf N (b - 1) (by omega)
            · subst hx2
              rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hne1 hne2,
                Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne1.symm hne3]
            · by_cases hx3 : x = finOf N b (by omega)
              · subst hx3
                rw [Equiv.swap_apply_of_ne_of_ne hne2.symm hne3.symm, Equiv.swap_apply_right,
                  Equiv.swap_apply_right, Equiv.swap_apply_right]
              · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2, Equiv.swap_apply_of_ne_of_ne hx2 hx3,
                  Equiv.swap_apply_of_ne_of_ne hx1 hx2, Equiv.swap_apply_of_ne_of_ne hx1 hx3]
        have h0a : finOf N 0 (Nat.zero_lt_succ N) ≠ finOf N a (by omega) := finOf_ne (by omega)
        have h0b1 : finOf N 0 (Nat.zero_lt_succ N) ≠ finOf N (b - 1) (by omega) :=
          finOf_ne (by omega)
        have h0b : finOf N 0 (Nat.zero_lt_succ N) ≠ finOf N b (by omega) := finOf_ne (by omega)
        have h0_1 : Equiv.swap (finOf N a (by omega)) (finOf N (b - 1) (by omega)) 0 = 0 := by
          rw [← finOf_zero]; exact Equiv.swap_apply_of_ne_of_ne h0a h0b1
        have h0_2 : Equiv.swap (finOf N (b - 1) (by omega)) (finOf N b (by omega)) 0 = 0 := by
          rw [← finOf_zero]; exact Equiv.swap_apply_of_ne_of_ne h0b1 h0b
        rw [← htriple]
        exact reachable_one_mul (reachable_one_mul ih1 h0_1 hadj) (by simp [h0_1, h0_2]) ih1
  have hfix0 : ∀ (m : ℕ) (hmN : m ≤ N) (α : Equiv.Perm (Fin (N + 1))),
      α 0 = 0 → (∀ x : Fin (N + 1), m < (x : ℕ) → α x = x) →
      Relation.ReflTransGen (HopStep G (OrderIso.refl (Fin (N + 1)))) 1 α := by
    intro m; induction m with
    | zero =>
      intro _ α hα0 hfix
      obtain rfl : α = 1 := Equiv.ext fun x ↦ by
        by_cases hx0 : x = 0
        · subst hx0; exact hα0
        · exact hfix x (Nat.pos_of_ne_zero fun h ↦ hx0 (Fin.ext h))
      exact Relation.ReflTransGen.refl
    | succ m ih =>
      intro hmN α hα0 hfix
      let mf := finOf N (m + 1) (by omega)
      let bf := α.symm mf
      have hbf0 : bf ≠ 0 := fun h ↦ by
        have h1 := congr_arg α h; simp only [bf, Equiv.apply_symm_apply, hα0] at h1
        have hv := congr_arg Fin.val h1; simp [mf, finOf] at hv
      have hbf_pos : 1 ≤ (bf : ℕ) := Nat.pos_of_ne_zero fun h ↦ hbf0 (Fin.ext h)
      have hbf_le : (bf : ℕ) ≤ m + 1 := by
        by_contra hgt; push Not at hgt
        have h2 := hfix bf hgt ▸ (Equiv.apply_symm_apply α mf)
        have hv := congr_arg Fin.val h2; simp [mf, finOf] at hv; omega
      by_cases hbf_eq : bf = mf
      · refine ih (Nat.le_of_succ_le hmN) α hα0 fun x hx ↦ ?_
        rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hx) with heq | hgt
        · have hxmf : x = mf := Fin.ext (by simp [mf, finOf]; omega)
          have hαmf : α mf = mf :=
            (congr_arg α hbf_eq.symm).trans (Equiv.apply_symm_apply α mf)
          rw [hxmf, hαmf]
        · exact hfix x hgt
      · have hbf_lt : (bf : ℕ) < m + 1 := by
          have hne : (bf : ℕ) ≠ m + 1 := fun h ↦ hbf_eq (Fin.ext (by simp [mf, finOf, h]))
          omega
        let sw := Equiv.swap (finOf N (bf : ℕ) bf.isLt) mf
        have hsw_eq : sw = Equiv.swap bf mf := by simp [sw, finOf, Fin.eta]
        let α' := α * sw
        have h0bf :
            finOf N 0 (Nat.zero_lt_succ N) ≠ finOf N (bf : ℕ) bf.isLt :=
          finOf_ne (by omega)
        have h0mf : finOf N 0 (Nat.zero_lt_succ N) ≠ mf := finOf_ne (by omega)
        have hsw0 : sw 0 = 0 := by
          rw [← finOf_zero]; exact Equiv.swap_apply_of_ne_of_ne h0bf h0mf
        have hα'0 : α' 0 = 0 := by simp [α', hsw0, hα0]
        have hα'_fix : ∀ x : Fin (N + 1), m < (x : ℕ) → α' x = x := fun x hx ↦ by
          rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hx) with heq | hgt
          · have hxmf : x = mf := Fin.ext (by simp [mf, finOf]; omega)
            rw [hxmf]; simp [α', hsw_eq, bf]
          · have h1 : x ≠ bf := fun h ↦ by omega
            have h2 : x ≠ mf := fun h ↦ by rw [h] at hgt; simp [mf, finOf] at hgt
            simp [α', hsw_eq, Equiv.swap_apply_of_ne_of_ne h1 h2, hfix x hgt]
        have hstep := hany_swap ((m + 1) - (bf : ℕ)) (bf : ℕ) (m + 1) hbf_pos hbf_lt hmN rfl
        have hrec := reachable_one_mul (ih (Nat.le_of_succ_le hmN) α' hα'0 hα'_fix) hα'0 hstep
        have hα'sw : α' * sw = α := by
          dsimp only [α', sw]; rw [mul_assoc, Equiv.swap_mul_self, mul_one]
        rwa [hα'sw] at hrec
  have hfrom1 : ∀ τ : Equiv.Perm (Fin (N + 1)),
      Relation.ReflTransGen (HopStep G (OrderIso.refl (Fin (N + 1)))) 1 τ := fun τ ↦ by
    let m : ℕ := (τ.symm 0 : ℕ)
    have hmN : m ≤ N := Nat.le_of_lt_succ (τ.symm 0).isLt
    let α : Equiv.Perm (Fin (N + 1)) := τ * (walkPrefix m hmN)⁻¹
    have hα0 : α 0 = 0 := by
      have hw0 : (walkPrefix m hmN)⁻¹ 0 = finOf N m (Nat.lt_succ_of_le hmN) := by
        rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]; exact (walkPrefix_spec hmN).1.symm
      simp only [α, Equiv.Perm.mul_apply, hw0, m, finOf, Fin.eta, Equiv.apply_symm_apply]
    have r1 := hfix0 N le_rfl α hα0 (fun x hx ↦ absurd hx (not_lt.mpr (Nat.le_of_lt_succ x.isLt)))
    have r2 := reachable_mul_left hα0 (reachable_walkPrefix hcycle hmN)
    rw [mul_one, show α * walkPrefix m hmN = τ by simp [α, mul_assoc]] at r2
    exact r1.trans r2
  intro σ τ; exact (reachable_symm (hfrom1 σ)).trans (hfrom1 τ)

/-- **Fig. 1(a),(b),(d) Complete Graph Criterion**: for `N ≥ 2` and `Fintype.card V = N + 1`, the
complete graph `⊤ : SimpleGraph V` satisfies `SatisfiesConnectivityCondition ⊤ e`. -/
theorem satisfiesConnectivityCondition_top {V : Type*} [LinearOrder V] {N : ℕ}
    (hN : 2 ≤ N) (e : Fin (N + 1) ≃o V) :
    SatisfiesConnectivityCondition (⊤ : SimpleGraph V) e := by
  have h0 : SatisfiesConnectivityCondition (⊤ : SimpleGraph (Fin (N + 1)))
      (OrderIso.refl (Fin (N + 1))) := by
    refine satisfiesConnectivityCondition_of_cycle_and_chord hN (fun k ↦ ?_) ?_
    · change k ≠ k + 1; intro h
      have hv := congr_arg Fin.val h
      simp only [Fin.val_add_one] at hv
      split_ifs at hv with hk
      · subst hk; simp at hv; omega
      · omega
    · change (0 : Fin (N + 1)) ≠ 2; intro h
      have hv := congr_arg Fin.val h
      simp [Nat.mod_eq_of_lt (by omega : 2 < N + 1)] at hv
  intro σ τ; have hrel := h0 σ τ
  induction hrel with
  | refl => exact Relation.ReflTransGen.refl
  | @tail β γ _ hstep ih =>
    refine ih.trans (Relation.ReflTransGen.single ?_)
    obtain ⟨i, j, hij, _, hj, rfl⟩ := hstep
    exact ⟨i, j, hij, fun h ↦ hij (e.injective h), hj, rfl⟩

end ConnectivityCondition

end Papers.arxiv_2307_09500
