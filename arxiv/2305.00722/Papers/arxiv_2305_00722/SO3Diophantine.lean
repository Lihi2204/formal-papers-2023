module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Breuillard, "An exposition of
   Jordan's original proof of his theorem on finite subgroups of $\GL_n(\C)$", arXiv:2305.00722,
   https://arxiv.org/abs/2305.00722. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00722.SO3Axes
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Diophantine Analysis and Non-Icosahedral Branches of Klein's Classification

This module formalizes the finite subgroup families `SO3FiniteType`, the Diophantine solutions to
Klein's Egyptian-fraction equations (`klein_diophantine_one_zero`, `klein_diophantine_one_one`,
`klein_diophantine_zero_three`), and the group-theoretic identifications for all branches except
the icosahedral $A_5$ case (`case_one_zero`, `case_one_one_dihedral`, `case_one_one_tetrahedral`,
`case_zero_three_dihedral`, `case_zero_three_two_three_three_absurd`,
`case_zero_three_octahedral`).

## Source correspondence

- `main.tex` (`\label{sec5}`, lines 496–545).
-/

public section

namespace Papers.arxiv_2305_00722

open scoped BigOperators Matrix

/-! ### Section 1: The Families of Finite Subgroups of $\mathrm{SO}_3(\mathbb{R})$ -/

/-- The isomorphism and $\mathrm{SO}_3(\mathbb{R})$-conjugacy families of finite subgroups of
$\mathrm{SO}_3(\mathbb{R})$ arising from Klein's orbit-type classification (`lines 502–546`),
including the trivial group `cyclic 1`. -/
inductive SO3FiniteType : Type where
  | cyclic (m : ℕ) (hm : 1 ≤ m)
  | dihedralOdd (m : ℕ) (hm : 3 ≤ m) (hodd : Odd m)
  | dihedralEven (m : ℕ) (hm : 2 ≤ m) (heven : Even m)
  | tetrahedral
  | octahedral
  | icosahedral
  deriving DecidableEq

/-- The canonical abstract finite group associated with each family in `SO3FiniteType`. -/
@[expose] def SO3FiniteType.Carrier : SO3FiniteType → Type
  | .cyclic m _ => Multiplicative (ZMod m)
  | .dihedralOdd m _ _ => DihedralGroup m
  | .dihedralEven m _ _ => DihedralGroup m
  | .tetrahedral => alternatingGroup (Fin 4)
  | .octahedral => Equiv.Perm (Fin 4)
  | .icosahedral => alternatingGroup (Fin 5)

/-- Canonical `Group` instance on `t.Carrier` for each `t : SO3FiniteType`. -/
instance instGroupSO3FiniteTypeCarrier (t : SO3FiniteType) : Group t.Carrier := by
  cases t <;> dsimp [SO3FiniteType.Carrier] <;> infer_instance

/-- Canonical `Finite` instance on `t.Carrier` for each `t : SO3FiniteType`. -/
instance instFiniteSO3FiniteTypeCarrier (t : SO3FiniteType) : Finite t.Carrier := by
  cases t with
  | cyclic m hm | dihedralOdd m hm _ | dihedralEven m hm _ =>
    have : NeZero m := ⟨by omega⟩; dsimp [SO3FiniteType.Carrier]; infer_instance
  | tetrahedral | octahedral | icosahedral => dsimp [SO3FiniteType.Carrier]; infer_instance

/-- The cardinality of each family in `SO3FiniteType`. -/
@[expose] def SO3FiniteType.order : SO3FiniteType → ℕ
  | .cyclic m _ => m
  | .dihedralOdd m _ _ => 2 * m
  | .dihedralEven m _ _ => 2 * m
  | .tetrahedral => 12
  | .octahedral => 24
  | .icosahedral => 60

/-- The canonical carrier of `t : SO3FiniteType` has cardinality `t.order`. -/
@[simp]
theorem SO3FiniteType.nat_card_carrier (t : SO3FiniteType) :
    Nat.card t.Carrier = t.order := by
  cases t with
  | cyclic m hm => have : NeZero m := ⟨by omega⟩; simp [SO3FiniteType.Carrier, SO3FiniteType.order]
  | dihedralOdd m _ _ | dihedralEven m _ _ =>
    simp [SO3FiniteType.Carrier, SO3FiniteType.order, DihedralGroup.nat_card]
  | tetrahedral | icosahedral =>
    dsimp [SO3FiniteType.Carrier, SO3FiniteType.order]
    rw [nat_card_alternatingGroup, Nat.card_fin]; norm_num [Nat.factorial]
  | octahedral =>
    dsimp [SO3FiniteType.Carrier, SO3FiniteType.order]
    rw [Nat.card_perm, Nat.card_fin]; norm_num [Nat.factorial]

/-! ### Section 2: Diophantine Classification of Klein's Equation -/

private lemma nat_eq_of_one_div_eq {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : (1 : ℚ) / (a : ℚ) = 1 / (b : ℚ)) : a = b := by
  have ha' : (0 : ℚ) < (a : ℚ) := Nat.cast_pos.mpr ha
  have hb' : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb
  have hmul := congr_arg (fun z : ℚ => z * (a : ℚ) * (b : ℚ)) h
  field_simp at hmul; exact_mod_cast (show (a : ℚ) = (b : ℚ) by linarith)

private lemma one_div_two_mul_le {g : ℕ} {q : ℚ} (hq : 0 < q) (h : q ≤ 2 * (g : ℚ)) :
    1 / (2 * (g : ℚ)) ≤ 1 / q := one_div_le_one_div_of_le hq h

/-- Diophantine solution for orbit type $(r, s) = (1, 0)$ (`line 502`). -/
theorem klein_diophantine_one_zero {N g₀ : ℕ} (hN : 2 ≤ N) (hg₀ : 2 ≤ g₀)
    (heq : (1 : ℚ) = 1 / (N : ℚ) + (1 - 1 / (g₀ : ℚ))) : g₀ = N :=
  (nat_eq_of_one_div_eq (by omega) (by omega) (by linarith)).symm

/-- Diophantine solutions for orbit type $(r, s) = (1, 1)$ (`lines 521–529`). -/
theorem klein_diophantine_one_one {N g₁ g₂ : ℕ} (hN : 2 ≤ N) (hg₁ : 2 ≤ g₁) (hg₂ : 2 ≤ g₂)
    (heq : (1 : ℚ) = 1 / (N : ℚ) + (1 - 1 / (g₁ : ℚ)) + (1 / 2 : ℚ) * (1 - 1 / (g₂ : ℚ))) :
    (g₁ = 2 ∧ N = 2 * g₂) ∨ (g₁ = 3 ∧ g₂ = 2 ∧ N = 12) := by
  have hN_inv : (0 : ℚ) < 1 / (N : ℚ) := one_div_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hg₂_le := one_div_two_mul_le (g := g₂) (q := 4) (by norm_num)
    (by exact_mod_cast (show 4 ≤ 2 * g₂ by omega))
  have hdist : (1 / 2 : ℚ) * (1 - 1 / (g₂ : ℚ)) = 1 / 2 - 1 / (2 * (g₂ : ℚ)) := by ring
  have hsimp : 1 / (N : ℚ) + 1 / 2 = 1 / (g₁ : ℚ) + 1 / (2 * (g₂ : ℚ)) := by linarith
  have hg₁_lt4 : g₁ < 4 := by
    by_contra hge
    have : 1 / (g₁ : ℚ) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 4 ≤ g₁ by omega))
    linarith
  interval_cases g₁
  · left; exact ⟨rfl, nat_eq_of_one_div_eq (by omega) (by omega) (by push_cast; linarith)⟩
  · right
    have hg₂_lt3 : g₂ < 3 := by
      by_contra hge; have := one_div_two_mul_le (g := g₂) (q := 6) (by norm_num)
        (by exact_mod_cast (show 6 ≤ 2 * g₂ by omega)); linarith
    have hg₂_eq : g₂ = 2 := by omega
    subst hg₂_eq; exact ⟨rfl, rfl,
      nat_eq_of_one_div_eq (by omega) (by norm_num) (by norm_num at hsimp ⊢; linarith)⟩

/-- Diophantine solutions for ordered orbit type $(r, s) = (0, 3)$ (`lines 532–548`). -/
theorem klein_diophantine_zero_three {N g₁ g₂ g₃ : ℕ} (hN : 2 ≤ N)
    (hg₁ : 2 ≤ g₁) (h₁₂ : g₁ ≤ g₂) (h₂₃ : g₂ ≤ g₃)
    (heq : (1 : ℚ) = 1 / (N : ℚ) +
      (1 / 2 : ℚ) * ((1 - 1 / (g₁ : ℚ)) + (1 - 1 / (g₂ : ℚ)) + (1 - 1 / (g₃ : ℚ)))) :
    (g₁ = 2 ∧ g₂ = 2 ∧ N = 2 * g₃) ∨ (g₁ = 2 ∧ g₂ = 3 ∧ g₃ = 3 ∧ N = 12) ∨
      (g₁ = 2 ∧ g₂ = 3 ∧ g₃ = 4 ∧ N = 24) ∨ (g₁ = 2 ∧ g₂ = 3 ∧ g₃ = 5 ∧ N = 60) := by
  have hg₁_pos : (0 : ℚ) < 2 * (g₁ : ℚ) := by
    have : (0 : ℚ) < (g₁ : ℚ) := Nat.cast_pos.mpr (by omega); positivity
  have hg₂_pos : (0 : ℚ) < 2 * (g₂ : ℚ) := by
    have : (0 : ℚ) < (g₂ : ℚ) := Nat.cast_pos.mpr (by omega); positivity
  have hN_inv : (0 : ℚ) < 1 / (N : ℚ) := one_div_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hdist : (1 / 2 : ℚ) * ((1 - 1 / (g₁ : ℚ)) + (1 - 1 / (g₂ : ℚ)) + (1 - 1 / (g₃ : ℚ))) =
      3 / 2 - 1 / (2 * (g₁ : ℚ)) - 1 / (2 * (g₂ : ℚ)) - 1 / (2 * (g₃ : ℚ)) := by ring
  have hsimp : 1 / 2 + 1 / (N : ℚ) =
      1 / (2 * (g₁ : ℚ)) + 1 / (2 * (g₂ : ℚ)) + 1 / (2 * (g₃ : ℚ)) := by linarith
  have hle₂ : 1 / (2 * (g₂ : ℚ)) ≤ 1 / (2 * (g₁ : ℚ)) :=
    one_div_le_one_div_of_le hg₁_pos (by exact_mod_cast (show 2 * g₁ ≤ 2 * g₂ by omega))
  have hle₃ : 1 / (2 * (g₃ : ℚ)) ≤ 1 / (2 * (g₁ : ℚ)) :=
    one_div_le_one_div_of_le hg₁_pos (by exact_mod_cast (show 2 * g₁ ≤ 2 * g₃ by omega))
  have hg₁_lt3 : g₁ < 3 := by
    by_contra hge; have := one_div_two_mul_le (g := g₁) (q := 6) (by norm_num)
      (by exact_mod_cast (show 6 ≤ 2 * g₁ by omega)); linarith
  have hg₁_eq : g₁ = 2 := by omega
  subst hg₁_eq
  have hle₂₃ : 1 / (2 * (g₃ : ℚ)) ≤ 1 / (2 * (g₂ : ℚ)) :=
    one_div_le_one_div_of_le hg₂_pos (by exact_mod_cast (show 2 * g₂ ≤ 2 * g₃ by omega))
  have hg₂_lt4 : g₂ < 4 := by
    by_contra hge; have := one_div_two_mul_le (g := g₂) (q := 8) (by norm_num)
      (by exact_mod_cast (show 8 ≤ 2 * g₂ by omega)); linarith
  interval_cases g₂
  · left; exact ⟨rfl, rfl, nat_eq_of_one_div_eq (by omega) (by omega) (by push_cast; linarith)⟩
  · right
    have hg₃_lt6 : g₃ < 6 := by
      by_contra hge; have := one_div_two_mul_le (g := g₃) (q := 12) (by norm_num)
        (by exact_mod_cast (show 12 ≤ 2 * g₃ by omega)); linarith
    interval_cases g₃
    · exact Or.inl ⟨rfl, rfl, rfl,
        nat_eq_of_one_div_eq (by omega) (by norm_num) (by norm_num at hsimp ⊢; linarith)⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl, rfl,
        nat_eq_of_one_div_eq (by omega) (by norm_num) (by norm_num at hsimp ⊢; linarith)⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl, rfl,
        nat_eq_of_one_div_eq (by omega) (by norm_num) (by norm_num at hsimp ⊢; linarith)⟩)

/-! ### Section 3: Group-Theoretic Helpers and Non-Icosahedral Branches -/

/-- Two finite subgroups `H ≤ K` with equal cardinality are equal. -/
theorem subgroup_eq_of_le_of_card_eq {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (hle : H ≤ K) (hcard : Nat.card H = Nat.card K) : H = K := by
  have htop : H.subgroupOf K = ⊤ := Subgroup.eq_top_of_card_eq _
    ((Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv).trans hcard)
  ext x
  exact ⟨fun hx => hle hx, fun hx => by
    have hmem : (⟨x, hx⟩ : K) ∈ H.subgroupOf K := by rw [htop]; trivial
    exact Subgroup.mem_subgroupOf.mp hmem⟩

private lemma subsingleton_of_nat_card_le_one {α : Type*} [Finite α] (h : Nat.card α ≤ 1) :
    Subsingleton α := by
  have : Fintype α := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card] at h; exact Fintype.card_le_one_iff_subsingleton.mp h

private lemma nat_card_le_one_of_subsingleton {α : Type*} [Finite α] (h : Subsingleton α) :
    Nat.card α ≤ 1 := by
  have : Fintype α := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card]; exact Fintype.card_le_one_iff_subsingleton.mpr h

/-- Multiplicative equivalence from a group onto the range of an injective homomorphism. -/
noncomputable def mulEquivRangeOfInjective {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Injective f) : G ≃* f.range :=
  MulEquiv.ofBijective (f.codRestrict f.range (fun x => ⟨x, rfl⟩))
    ⟨fun _ _ h => hf (congr_arg Subtype.val h), fun ⟨_, x, rfl⟩ => ⟨x, rfl⟩⟩

/-- The range of an injective group homomorphism has the same cardinality as its domain. -/
theorem nat_card_range_of_injective {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Injective f) : Nat.card f.range = Nat.card G :=
  (Nat.card_congr (mulEquivRangeOfInjective f hf).toEquiv).symm

private noncomputable def mulEquivOfInjectiveCardEq {G H : Type*} [Group G] [Group H]
    [Finite G] [Finite H] (f : G →* H) (hf : Function.Injective f)
    (hcard : Nat.card G = Nat.card H) : G ≃* H := by
  have : Fintype G := Fintype.ofFinite G; have : Fintype H := Fintype.ofFinite H
  refine MulEquiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, ?_⟩)
  simpa [Nat.card_eq_fintype_card] using hcard

/-- A nontrivial element satisfying `g ^ p = 1` for prime `p` has order `p`. -/
theorem orderOf_eq_prime_of_pow_eq_one {G : Type*} [Group G] {p : ℕ} (hp : Nat.Prime p)
    {g : G} (hpow : g ^ p = 1) (hne1 : g ≠ 1) : orderOf g = p :=
  (Nat.dvd_prime hp).mp (orderOf_dvd_iff_pow_eq_one.mpr hpow) |>.resolve_left
    (orderOf_eq_one_iff.not.mpr hne1)

/-- In a type of cardinality `2`, any two elements distinct from `e` are equal. -/
theorem eq_of_nat_card_eq_two {α : Type*} [Finite α] (hcard : Nat.card α = 2)
    {e u w : α} (hu : u ≠ e) (hw : w ≠ e) : u = w := by
  classical
  have : Fintype α := Fintype.ofFinite α; by_contra hne
  have h3 : ({e, u, w} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne]
    · simp [hu.symm, hw.symm]
  have hle := Finset.card_le_card (Finset.subset_univ ({e, u, w} : Finset α))
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hcard, h3] at hle; omega

/-- Every element of a 4-element type containing distinct `e, a, b, c` equals one of them. -/
theorem mem_four_of_nat_card_eq_four {α : Type*} [Finite α] (hcard : Nat.card α = 4)
    {e a b c : α} (ha : a ≠ e) (hb : b ≠ e) (hc : c ≠ e)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x : α) :
    x = e ∨ x = a ∨ x = b ∨ x = c := by
  classical
  have : Fintype α := Fintype.ofFinite α; by_contra hnone; push Not at hnone
  have h5 : ({e, a, b, c, x} : Finset α).card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hnone.2.2.2.symm]
    · simp [hbc, hnone.2.2.1.symm]
    · simp [hab, hac, hnone.2.1.symm]
    · simp [ha.symm, hb.symm, hc.symm, hnone.1.symm]
  have hle := Finset.card_le_card (Finset.subset_univ ({e, a, b, c, x} : Finset α))
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hcard, h5] at hle; omega

private lemma stabilizer_axisSet_eq_aux (G : Subgroup SO3) [Finite G] (x : axisSet G) :
    MulAction.stabilizer G x = axisStabilizer G x.1 := by
  ext g; simp only [MulAction.mem_stabilizer_iff, Subtype.ext_iff, mem_axisStabilizer_iff]; rfl

private lemma card_axisStabilizer_mul_orbit (G : Subgroup SO3) [Finite G] (x : axisSet G) :
    Nat.card (MulAction.orbit G x) * Nat.card (axisStabilizer G x.1) = Nat.card G := by
  rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G x),
    stabilizer_axisSet_eq_aux, mul_comm]; exact Subgroup.card_mul_index _

/-- Cardinality of `axisStabilizer G x` in terms of the relative index `k` and `axisFixSubgroup`.
-/
theorem card_axisStabilizer_eq_of_relIndex {G : Subgroup SO3} {x : RotationAxis} {k : ℕ}
    (hk : (axisFixSubgroup G x).relIndex (axisStabilizer G x) = k) :
    Nat.card (axisStabilizer G x) = k * Nat.card (axisFixSubgroup G x) := by
  have hmul := Subgroup.relIndex_mul_card (axisFixSubgroup G x) (axisStabilizer G x)
  rw [inf_of_le_left (axisFixSubgroup_le_axisStabilizer G x), hk] at hmul; exact hmul.symm

/-- Orbit size `Nat.card G / (k * d)` from relative index `k` and fix-subgroup order `d`. -/
theorem card_orbit_of_relIndex {G : Subgroup SO3} [Finite G] (x : axisSet G) {k d : ℕ}
    (hk : (axisFixSubgroup G x.1).relIndex (axisStabilizer G x.1) = k)
    (hd : Nat.card (axisFixSubgroup G x.1) = d) (hkd : 0 < k * d) :
    Nat.card (MulAction.orbit G x) = Nat.card G / (k * d) := by
  have hmul := card_axisStabilizer_mul_orbit G x
  rw [card_axisStabilizer_eq_of_relIndex hk, hd] at hmul
  exact (Nat.mul_div_cancel _ hkd).symm.trans (congr_arg (· / (k * d)) hmul)

/-- Every element stabilizing `x` has square fixing `x` pointwise. -/
theorem sq_mem_axisFixSubgroup_of_mem_axisStabilizer {G : Subgroup SO3} [Finite G]
    {x : RotationAxis} {g : G} (hg : g ∈ axisStabilizer G x) : g ^ 2 ∈ axisFixSubgroup G x := by
  have hmem := relIndex_axisFixSubgroup_axisStabilizer G x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  let H := (axisFixSubgroup G x).subgroupOf (axisStabilizer G x)
  let g' : axisStabilizer G x := ⟨g, hg⟩
  have hpow : g' ^ 2 ∈ H := by
    rcases hmem with h1 | h2
    · change g' ^ 2 ∈ (axisFixSubgroup G x).subgroupOf (axisStabilizer G x)
      rw [Subgroup.index_eq_one.mp h1]; trivial
    · by_cases hgH : g' ∈ H
      · exact H.pow_mem hgH 2
      · have hcard2 : Nat.card (axisStabilizer G x ⧸ H) = 2 := by
          rw [← Subgroup.index_eq_card]; exact h2
        let q : axisStabilizer G x → axisStabilizer G x ⧸ H := QuotientGroup.mk
        have hq1 : q g' ≠ q 1 := fun h => hgH (by simpa using H.inv_mem (QuotientGroup.eq.mp h))
        by_cases hq2 : q (g' ^ 2) = q 1
        · simpa using (QuotientGroup.eq.mp hq2)
        · have h1 := eq_of_nat_card_eq_two hcard2 (e := q 1) hq2 hq1
          have hdiff : (g' ^ 2)⁻¹ * g' ∈ H := QuotientGroup.eq.mp h1
          have hinv : g'⁻¹ ∈ H := by
            have : (g' ^ 2)⁻¹ * g' = g'⁻¹ := by rw [sq]; group
            rwa [this] at hdiff
          exact H.pow_mem (inv_inv g' ▸ H.inv_mem hinv) 2
  simpa [H, g', Subgroup.mem_subgroupOf] using hpow

/-- Conjugating an element of `axisFixSubgroup G x` by `g` fixes `g • x`. -/
theorem conj_mem_axisFixSubgroup {G : Subgroup SO3} {x : RotationAxis} {a : G}
    (ha : a ∈ axisFixSubgroup G x) (g : G) :
    g * a * g⁻¹ ∈ axisFixSubgroup G ((g : SO3) • x) := by
  rw [mem_axisFixSubgroup_iff] at ha ⊢; intro v hv; rw [mem_smul_rotationAxis_iff] at hv
  have hfix := ha _ hv; change ((g : SO3) * (a : SO3) * (g : SO3)⁻¹).1 *ᵥ v = v
  simp only [Submonoid.coe_mul]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hfix,
    Matrix.mulVec_mulVec, ← Submonoid.coe_mul, mul_inv_cancel,
    OneMemClass.coe_one, Matrix.one_mulVec]

private lemma card_axisFixSubgroup_smul_aux (G : Subgroup SO3) (g : G) (x : RotationAxis) :
    Nat.card (axisFixSubgroup G ((g : SO3) • x)) = Nat.card (axisFixSubgroup G x) :=
  Nat.card_congr
    { toFun := fun h =>
        ⟨g⁻¹ * h.1 * g, by simpa [inv_smul_smul] using conj_mem_axisFixSubgroup h.2 g⁻¹⟩,
      invFun := fun h => ⟨g * h.1 * g⁻¹, conj_mem_axisFixSubgroup h.2 g⟩,
      left_inv := fun _ => Subtype.ext (by group), right_inv := fun _ => Subtype.ext (by group) }

/-- Points in the same `G`-orbit of `axisSet G` have isomorphic fix subgroups of equal order. -/
theorem card_axisFixSubgroup_of_mem_orbit {G : Subgroup SO3} [Finite G]
    {x y : axisSet G} (hy : y ∈ MulAction.orbit G x) :
    Nat.card (axisFixSubgroup G y.1) = Nat.card (axisFixSubgroup G x.1) := by
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hy
  rw [← congr_arg Subtype.val hg]; exact card_axisFixSubgroup_smul_aux G g x.1

/-- Translation of `axisStabilizer` by `g` preserves cardinality. -/
theorem card_axisStabilizer_smul_aux (G : Subgroup SO3) (g : G) (x : RotationAxis) :
    Nat.card (axisStabilizer G ((g : SO3) • x)) = Nat.card (axisStabilizer G x) :=
  Nat.card_congr
    { toFun := fun h => ⟨g⁻¹ * h.1 * g, by
        have hh := mem_axisStabilizer_iff.mp h.2; rw [mem_axisStabilizer_iff]
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, hh, inv_smul_smul]⟩,
      invFun := fun h => ⟨g * h.1 * g⁻¹, by
        have hh := mem_axisStabilizer_iff.mp h.2; rw [mem_axisStabilizer_iff]
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, inv_smul_smul, hh]⟩,
      left_inv := fun _ => Subtype.ext (by group), right_inv := fun _ => Subtype.ext (by group) }

/-- Two rotation axes fixed by the same nontrivial element `g` are equal. -/
theorem eq_of_mem_axisFixSubgroup_of_ne_one {G : Subgroup SO3} {x y : RotationAxis}
    {g : G} (hg : (g : SO3) ≠ 1) (hx : g ∈ axisFixSubgroup G x) (hy : g ∈ axisFixSubgroup G y) :
    x = y :=
  (eq_rotationAxis_of_fixed hg (mem_axisFixSubgroup_iff.mp hx)).trans
    (eq_rotationAxis_of_fixed hg (mem_axisFixSubgroup_iff.mp hy)).symm

/-- The order of a nontrivial element `g` divides the cardinality of its axis fix subgroup. -/
theorem orderOf_dvd_card_axisFixSubgroup {G : Subgroup SO3} {g : G}
    (hg : (g : SO3) ≠ 1) : orderOf g ∣ Nat.card (axisFixSubgroup G (rotationAxis hg)) := by
  have hmem : g ∈ axisFixSubgroup G (rotationAxis hg) :=
    mem_axisFixSubgroup_iff.mpr fun v hv => (mem_rotationAxis_iff hg v).mp hv
  rw [← Subgroup.orderOf_mk g hmem]; exact orderOf_dvd_natCard _

/-- Two nontrivial elements whose axes lie in the same orbit of fix order `2` are conjugate. -/
theorem exists_conj_eq_of_orbit_two {G : Subgroup SO3} [Finite G] {x₁ : axisSet G}
    (hx₁ : Nat.card (axisFixSubgroup G x₁.1) = 2) {a b : G}
    (ha1 : (a : SO3) ≠ 1) (hb1 : (b : SO3) ≠ 1)
    (ha_orb : (⟨rotationAxis ha1, mem_axisSet_iff.mpr ⟨a, ha1, rfl⟩⟩ : axisSet G) ∈
      MulAction.orbit G x₁)
    (hb_orb : (⟨rotationAxis hb1, mem_axisSet_iff.mpr ⟨b, hb1, rfl⟩⟩ : axisSet G) ∈
      MulAction.orbit G x₁) :
    ∃ g : G, (g : SO3) • rotationAxis ha1 = rotationAxis hb1 ∧ g * a * g⁻¹ = b := by
  obtain ⟨g₁, hg₁⟩ := MulAction.mem_orbit_iff.mp ha_orb
  obtain ⟨g₂, hg₂⟩ := MulAction.mem_orbit_iff.mp hb_orb
  let g : G := g₂ * g₁⁻¹
  have hg_ax : (g : SO3) • rotationAxis ha1 = rotationAxis hb1 := by
    have h1 : (g₁⁻¹ : SO3) • rotationAxis ha1 = x₁.1 :=
      inv_smul_eq_iff.mpr (congr_arg Subtype.val hg₁).symm
    change ((g₂ : SO3) * (g₁⁻¹ : SO3)) • rotationAxis ha1 = rotationAxis hb1
    rw [mul_smul, h1]; exact congr_arg Subtype.val hg₂
  have hyb_card : Nat.card (axisFixSubgroup G (rotationAxis hb1)) = 2 :=
    (card_axisFixSubgroup_of_mem_orbit hb_orb).trans hx₁
  let ca : axisFixSubgroup G (rotationAxis hb1) := ⟨g * a * g⁻¹, hg_ax ▸
    conj_mem_axisFixSubgroup
      (mem_axisFixSubgroup_iff.mpr fun v hv => (mem_rotationAxis_iff ha1 v).mp hv) g⟩
  let b_el : axisFixSubgroup G (rotationAxis hb1) :=
    ⟨b, mem_axisFixSubgroup_iff.mpr fun v hv => (mem_rotationAxis_iff hb1 v).mp hv⟩
  have hca_ne1 : ca ≠ 1 := fun h1 => ha1 (congr_arg Subtype.val (by
    have h1' : g * a * g⁻¹ = 1 := congr_arg Subtype.val h1
    calc a = g⁻¹ * (g * a * g⁻¹) * g := by group
      _ = 1 := by rw [h1']; group))
  exact ⟨g, hg_ax, congr_arg Subtype.val (eq_of_nat_card_eq_two hyb_card (u := ca) (w := b_el)
    hca_ne1 (fun h1 => hb1 (congr_arg Subtype.val (congr_arg Subtype.val h1))))⟩

private lemma central_element_fixes_axis {G : Subgroup SO3} {z : G} (hz : (z : SO3) ≠ 1)
    (hcent : z ∈ Subgroup.center G) (g : G) : g ∈ axisStabilizer G (rotationAxis hz) := by
  rw [mem_axisStabilizer_iff]
  have hgz : g * z * g⁻¹ = z := by
    calc g * z * g⁻¹ = z * g * g⁻¹ := by rw [(Subgroup.mem_center_iff.mp hcent g).symm]
      _ = z := mul_inv_cancel_right z g
  exact (rotationAxis_conj (g : SO3) hz).symm.trans (by congr 1; exact congr_arg Subtype.val hgz)

private lemma absurd_of_central_element {G : Subgroup SO3} [Finite G] {z₀ : G}
    (hz₀_ne1 : z₀ ≠ 1) (hz₀_cent : z₀ ∈ Subgroup.center G)
    (hfix_bound : ∀ y : axisSet G, 2 * Nat.card (axisFixSubgroup G y.1) < Nat.card G) : False := by
  have hz_ne1 : (z₀ : SO3) ≠ 1 := fun h => hz₀_ne1 (Subtype.ext h)
  let y₀ : axisSet G := ⟨rotationAxis hz_ne1, mem_axisSet_iff.mpr ⟨z₀, hz_ne1, rfl⟩⟩
  have hstab_y₀ : axisStabilizer G y₀.1 = ⊤ := by
    ext g; exact ⟨fun _ => trivial, fun _ => central_element_fixes_axis hz_ne1 hz₀_cent g⟩
  have hstab_card : Nat.card (axisStabilizer G y₀.1) = Nat.card G := by
    rw [hstab_y₀, Subgroup.card_top]
  have hrel := relIndex_axisFixSubgroup_axisStabilizer G y₀.1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hrel
  have hb := hfix_bound y₀
  rcases hrel with h1 | h2 <;> [have := card_axisStabilizer_eq_of_relIndex h1;
    have := card_axisStabilizer_eq_of_relIndex h2] <;> omega

private lemma center_mem_of_ker_card_eq_two {G H : Type*} [Group G] [Group H] [Finite G]
    (φ : G →* H) (h2 : Nat.card φ.ker = 2) : ∃ z₀ : G, z₀ ≠ 1 ∧ z₀ ∈ Subgroup.center G := by
  have hfin : Fintype φ.ker := Fintype.ofFinite _
  obtain ⟨z₀, hz₀_ne1⟩ : ∃ z₀ : φ.ker, z₀ ≠ 1 :=
    (@Fintype.one_lt_card_iff_nontrivial _ hfin).mp
      (by rw [← Nat.card_eq_fintype_card, h2]; norm_num) |> fun h => @exists_ne _ h 1
  refine ⟨z₀.1, fun h => hz₀_ne1 (Subtype.ext h), Subgroup.mem_center_iff.mpr fun g => ?_⟩
  let c : φ.ker := ⟨g * z₀.1 * g⁻¹, φ.normal_ker.conj_mem z₀.1 z₀.2 g⟩
  have hc_ne1 : c ≠ 1 := fun h1 => hz₀_ne1 (Subtype.ext (by
    have h1' : g * z₀.1 * g⁻¹ = 1 := congr_arg Subtype.val h1
    calc z₀.1 = g⁻¹ * (g * z₀.1 * g⁻¹) * g := by group
      _ = 1 := by rw [h1']; group))
  have hc_eq' : g * z₀.1 * g⁻¹ = z₀.1 :=
    congr_arg Subtype.val (eq_of_nat_card_eq_two h2 hc_ne1 hz₀_ne1)
  exact eq_of_mul_inv_eq_one (by
    calc g * z₀.1 * (z₀.1 * g)⁻¹ = (g * z₀.1 * g⁻¹) * z₀.1⁻¹ := by group
      _ = 1 := by rw [hc_eq', mul_inv_cancel])

/-- A subgroup of exponent dividing `2` inside a group of order dividing `2 ^ n * 15` has order
dividing `2 ^ n`. -/
theorem isPGroup_two_card_dvd {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    (hsq : ∀ g ∈ H, g ^ 2 = 1) {n : ℕ} (hdvd_card : Nat.card G ∣ 2 ^ n * 15) :
    Nat.card H ∣ 2 ^ n := by
  have hdvd_prod : Nat.card H ∣ 2 ^ n * 15 :=
    (Subgroup.card_subgroup_dvd_card H).trans hdvd_card
  have hnot_dvd : ∀ p : ℕ, Nat.Prime p → p ≠ 2 → ¬ p ∣ Nat.card H := fun p hp hp2 hdvd => by
    have : Fact (Nat.Prime p) := ⟨hp⟩
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := H) p hdvd
    have hg2 : orderOf g ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr (Subtype.ext (hsq g.1 g.2))
    rw [hg] at hg2; exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hg2 |>.resolve_left hp.ne_one)
  have hcop3 : Nat.Coprime (Nat.card H) 3 :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr
      (hnot_dvd 3 Nat.prime_three (by decide))).symm
  have hcop5 : Nat.Coprime (Nat.card H) 5 :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr
      (hnot_dvd 5 Nat.prime_five (by decide))).symm
  exact (hcop3.mul_right hcop5).dvd_of_dvd_mul_right hdvd_prod

private lemma ker_sq_eq_one_of_orbit_action {G : Subgroup SO3} [Finite G]
    (x : axisSet G) (hcard4 : Nat.card (MulAction.orbit G x) = 4) (e : MulAction.orbit G x ≃ Fin 4)
    {g : G} (hg : g ∈ (e.permCongrHom.toMonoidHom.comp
      (MulAction.toPermHom G (MulAction.orbit G x))).ker) : g ^ 2 = 1 := by
  by_contra hg2; have hg2' : ((g ^ 2 : G) : SO3) ≠ 1 := fun h => hg2 (Subtype.ext h)
  have hfix : ∀ y : MulAction.orbit G x, g ^ 2 ∈ axisFixSubgroup G y.1.1 := fun y => by
    have hperm := Equiv.ext_iff.mp (e.permCongrHom.injective (hg.trans (map_one _).symm)) y
    simp only [MulAction.toPermHom_apply, Equiv.Perm.coe_one, id_eq, Subtype.ext_iff] at hperm
    exact sq_mem_axisFixSubgroup_of_mem_axisStabilizer hperm
  have hle1 := nat_card_le_one_of_subsingleton ⟨fun y z => Subtype.ext (Subtype.ext
    (eq_of_mem_axisFixSubgroup_of_ne_one hg2' (hfix y) (hfix z)))⟩
  rw [hcard4] at hle1; omega

/-- Group homomorphism from `DihedralGroup m` built from generators `ρ, σ : G`. -/
def dihedralHomOfGenerators {G : Type*} [Group G] {m : ℕ} (hm : 2 ≤ m)
    (ρ σ : G) (hρ_ord : orderOf ρ = m) (hσ_sq : σ ^ 2 = 1) (hconj : σ * ρ * σ⁻¹ = ρ⁻¹) :
    DihedralGroup m →* G :=
  have : NeZero m := ⟨by omega⟩
  have hσ_inv : σ⁻¹ = σ := inv_eq_of_mul_eq_one_right (by simpa [sq] using hσ_sq)
  have hconj_pow : ∀ k : ℕ, σ * ρ ^ k * σ⁻¹ = (ρ ^ k)⁻¹ := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      calc σ * ρ ^ (k + 1) * σ⁻¹ = (σ * ρ ^ k * σ⁻¹) * (σ * ρ * σ⁻¹) := by rw [pow_succ]; group
        _ = (ρ ^ k)⁻¹ * ρ⁻¹ := by rw [ih, hconj]
        _ = (ρ ^ (k + 1))⁻¹ := by rw [← mul_inv_rev, ← pow_succ']
  have hpow_eq : ∀ a b : ℕ, a % m = b % m → ρ ^ a = ρ ^ b := fun a b hab => by
    rw [← Nat.mod_add_div a m, ← Nat.mod_add_div b m, hab, pow_add, pow_add, pow_mul, pow_mul,
      ← hρ_ord, pow_orderOf_eq_one, one_pow, one_pow, mul_one]
  have hpow_add : ∀ i j : ZMod m, ρ ^ (i + j).val = ρ ^ i.val * ρ ^ j.val := fun i j => by
    rw [← pow_add]; exact hpow_eq _ _ (by rw [ZMod.val_add, Nat.mod_mod])
  have hpow_neg : ∀ i : ZMod m, ρ ^ (-i).val = (ρ ^ i.val)⁻¹ := fun i =>
    eq_inv_of_mul_eq_one_left (by rw [← hpow_add, neg_add_cancel, ZMod.val_zero, pow_zero])
  have hpow_sub : ∀ i j : ZMod m, ρ ^ (j - i).val = ρ ^ j.val * (ρ ^ i.val)⁻¹ := fun i j => by
    rw [sub_eq_add_neg, hpow_add, hpow_neg]
  { toFun := fun | .r i => ρ ^ i.val | .sr i => σ * ρ ^ i.val,
    map_one' := by change ρ ^ (0 : ZMod m).val = 1; simp,
    map_mul' := fun x y => by
      rcases x with i | i <;> rcases y with j | j
      · simp only [DihedralGroup.r_mul_r]; exact hpow_add i j
      · simp only [DihedralGroup.r_mul_sr]
        have hcomm : ρ ^ j.val * (ρ ^ i.val)⁻¹ = (ρ ^ i.val)⁻¹ * ρ ^ j.val := by
          rw [← hpow_neg, ← hpow_add, add_comm j (-i), hpow_add, hpow_neg]
        have hc : σ * (ρ ^ i.val)⁻¹ * σ⁻¹ = ρ ^ i.val := by
          calc σ * (ρ ^ i.val)⁻¹ * σ⁻¹ = (σ * ρ ^ i.val * σ⁻¹)⁻¹ := by group
            _ = ρ ^ i.val := by rw [hconj_pow, inv_inv]
        calc σ * ρ ^ (j - i).val = (σ * (ρ ^ i.val)⁻¹ * σ⁻¹) * (σ * ρ ^ j.val) := by
              rw [hpow_sub, hcomm]; group
          _ = ρ ^ i.val * (σ * ρ ^ j.val) := by rw [hc]
      · simp only [DihedralGroup.sr_mul_r]; rw [hpow_add, mul_assoc]
      · simp only [DihedralGroup.sr_mul_sr]
        calc ρ ^ (j - i).val = (σ * ρ ^ i.val * σ⁻¹) * ρ ^ j.val := by
              rw [hpow_sub, ← hpow_neg, ← hpow_add, add_comm j (-i), hpow_add, hpow_neg, hconj_pow]
          _ = (σ * ρ ^ i.val) * (σ * ρ ^ j.val) := by rw [hσ_inv]; group }

/-- Image of `DihedralGroup.r i` under `dihedralHomOfGenerators`. -/
@[simp]
theorem dihedralHomOfGenerators_r {G : Type*} [Group G] {m : ℕ} (hm : 2 ≤ m)
    (ρ σ : G) (hρ_ord : orderOf ρ = m) (hσ_sq : σ ^ 2 = 1) (hconj : σ * ρ * σ⁻¹ = ρ⁻¹)
    (i : ZMod m) :
    dihedralHomOfGenerators hm ρ σ hρ_ord hσ_sq hconj (.r i) = ρ ^ i.val := by rfl

/-- Image of `DihedralGroup.sr i` under `dihedralHomOfGenerators`. -/
@[simp]
theorem dihedralHomOfGenerators_sr {G : Type*} [Group G] {m : ℕ} (hm : 2 ≤ m)
    (ρ σ : G) (hρ_ord : orderOf ρ = m) (hσ_sq : σ ^ 2 = 1) (hconj : σ * ρ * σ⁻¹ = ρ⁻¹)
    (i : ZMod m) :
    dihedralHomOfGenerators hm ρ σ hρ_ord hσ_sq hconj (.sr i) = σ * ρ ^ i.val := by rfl

/-- Injectivity criterion for `dihedralHomOfGenerators`. -/
theorem dihedralHomOfGenerators_injective {G : Type*} [Group G] {m : ℕ} (hm : 2 ≤ m)
    (ρ σ : G) (hρ_ord : orderOf ρ = m) (hσ_sq : σ ^ 2 = 1) (hconj : σ * ρ * σ⁻¹ = ρ⁻¹)
    (hσ_not : ∀ i : ZMod m, σ * ρ ^ i.val ≠ 1) :
    Function.Injective (dihedralHomOfGenerators hm ρ σ hρ_ord hσ_sq hconj) := by
  have : NeZero m := ⟨by omega⟩; rw [injective_iff_map_eq_one]; rintro (i | i) hi
  · simp only [dihedralHomOfGenerators_r] at hi
    have hdvd : orderOf ρ ∣ i.val := orderOf_dvd_iff_pow_eq_one.mpr hi; rw [hρ_ord] at hdvd
    exact congr_arg DihedralGroup.r (ZMod.val_injective m
      (by simpa using Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt i)))
  · exact absurd (dihedralHomOfGenerators_sr hm ρ σ hρ_ord hσ_sq hconj i ▸ hi) (hσ_not i)

private noncomputable def dihedralMulEquivOfIndexTwoRotations {G : Subgroup SO3} [Finite G]
    {m : ℕ} (hm : 2 ≤ m) (hcard : Nat.card G = 2 * m) (x₀ : RotationAxis)
    (hx₀ : Nat.card (axisFixSubgroup G x₀) = m)
    (hother : ∀ y ∈ axisSet G, y ≠ x₀ → Nat.card (axisFixSubgroup G y) = 2) :
    G ≃* DihedralGroup m := by
  have : NeZero m := ⟨by omega⟩
  have hcyc : IsCyclic (axisFixSubgroup G x₀) := isCyclic_axisFixSubgroup G x₀
  let ρ₀ : axisFixSubgroup G x₀ := Classical.choose (@IsCyclic.exists_generator _ _ hcyc)
  have hρ₀ : ∀ x : axisFixSubgroup G x₀, x ∈ Subgroup.zpowers ρ₀ :=
    Classical.choose_spec (@IsCyclic.exists_generator _ _ hcyc)
  let ρ : G := ρ₀.1
  have hρ_ord : orderOf ρ = m := by
    have := orderOf_eq_card_of_forall_mem_zpowers hρ₀
    rw [Subgroup.orderOf_mk] at this; exact this.trans hx₀
  have hnot_top : axisFixSubgroup G x₀ ≠ ⊤ := fun htop => by
    have : Nat.card (axisFixSubgroup G x₀) = Nat.card G := by rw [htop]; exact Subgroup.card_top
    omega
  have hex_σ : ∃ σ : G, σ ∉ axisFixSubgroup G x₀ := by
    by_contra hall; push Not at hall
    apply hnot_top; ext g; exact ⟨fun _ => trivial, fun _ => hall g⟩
  let σ : G := Classical.choose hex_σ
  have hσ_not_mem : σ ∉ axisFixSubgroup G x₀ := Classical.choose_spec hex_σ
  have hflip_sq : ∀ τ : G, τ ∉ axisFixSubgroup G x₀ → τ ^ 2 = 1 := fun τ hτ_not => by
    have hτ_ne1 : (τ : SO3) ≠ 1 := fun h1 =>
      hτ_not ((Subtype.ext h1 : τ = 1) ▸ (axisFixSubgroup G x₀).one_mem)
    have hy_ne : rotationAxis hτ_ne1 ≠ x₀ := fun hyx => hτ_not (hyx ▸
      mem_axisFixSubgroup_iff.mpr fun v hv => (mem_rotationAxis_iff hτ_ne1 v).mp hv)
    exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_eq_prime_of_pow_eq_one Nat.prime_two
      (orderOf_dvd_iff_pow_eq_one.mp ((hother _ (mem_axisSet_iff.mpr ⟨τ, hτ_ne1, rfl⟩) hy_ne) ▸
        orderOf_dvd_card_axisFixSubgroup hτ_ne1))
      (fun h1 => hτ_ne1 (congr_arg Subtype.val h1))) ▸ dvd_rfl)
  have hσ_sq : σ ^ 2 = 1 := hflip_sq σ hσ_not_mem
  have hσρ_sq : (σ * ρ) ^ 2 = 1 := hflip_sq (σ * ρ) fun hmem =>
    hσ_not_mem (by
      have hm_inv := (axisFixSubgroup G x₀).mul_mem hmem ((axisFixSubgroup G x₀).inv_mem ρ₀.2)
      simpa [ρ] using hm_inv)
  have hconj : σ * ρ * σ⁻¹ = ρ⁻¹ := by
    rw [inv_eq_of_mul_eq_one_right (by simpa [sq] using hσ_sq)]
    calc σ * ρ * σ = (σ * ρ) ^ 2 * ρ⁻¹ := by rw [sq]; group
      _ = ρ⁻¹ := by rw [hσρ_sq, one_mul]
  let φ := dihedralHomOfGenerators hm ρ σ hρ_ord hσ_sq hconj
  have hφ_inj : Function.Injective φ :=
    dihedralHomOfGenerators_injective hm ρ σ hρ_ord hσ_sq hconj fun i hi =>
      hσ_not_mem ((eq_inv_of_mul_eq_one_left hi) ▸
        (axisFixSubgroup G x₀).inv_mem (Subgroup.pow_mem _ ρ₀.2 i.val))
  exact (mulEquivOfInjectiveCardEq φ hφ_inj (by rw [DihedralGroup.nat_card, hcard])).symm

private lemma exists_sr_of_not_mem_axisFixSubgroup {G : Subgroup SO3} [Finite G] {m : ℕ}
    (hm : 2 ≤ m) (hodd : Odd m) {x₀ : RotationAxis} (hx₀ : Nat.card (axisFixSubgroup G x₀) = m)
    (φ : G ≃* DihedralGroup m) {g : G} (hg_not : g ∉ axisFixSubgroup G x₀) :
    ∃ i : ZMod m, φ g = DihedralGroup.sr i := by
  have : NeZero m := ⟨by omega⟩
  have : IsCyclic (axisFixSubgroup G x₀) := isCyclic_axisFixSubgroup G x₀
  rcases hφg : φ g with i | i
  · exfalso; obtain ⟨c, hc⟩ := IsCyclic.exists_generator (α := axisFixSubgroup G x₀)
    have hc_ord : orderOf c.1 = m := by
      have := orderOf_eq_card_of_forall_mem_zpowers hc
      rw [Subgroup.orderOf_mk] at this; exact this.trans hx₀
    have hφc_ord : orderOf (φ c.1) = m := by rw [φ.orderOf_eq, hc_ord]
    rcases hφc : φ c.1 with j | j
    · have hsub : Subgroup.zpowers (DihedralGroup.r j) =
          Subgroup.zpowers (DihedralGroup.r (1 : ZMod m)) := by
        apply Subgroup.eq_of_le_of_card_ge
        · rw [Subgroup.zpowers_le]; exact ⟨j.val, by simp⟩
        · rw [Nat.card_zpowers, Nat.card_zpowers, ← hφc, hφc_ord, DihedralGroup.orderOf_r_one]
      have hmem1 : DihedralGroup.r i ∈ Subgroup.zpowers (DihedralGroup.r (1 : ZMod m)) :=
        ⟨i.val, by simp⟩
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hsub ▸ hmem1)
      have hgk : g = c.1 ^ k := φ.injective (by rw [hφg, map_zpow, hφc, hk])
      exact hg_not (hgk ▸ (axisFixSubgroup G x₀).zpow_mem c.2 k)
    · rw [hφc, DihedralGroup.orderOf_sr] at hφc_ord; subst hφc_ord; exact absurd hodd (by decide)
  · exact ⟨i, rfl⟩

private lemma not_isConj_sr_zero_one_of_even {m : ℕ} (hm : 2 ≤ m) (heven : Even m) :
    ¬ IsConj (DihedralGroup.sr (0 : ZMod m)) (DihedralGroup.sr (1 : ZMod m)) := by
  have : NeZero m := ⟨by omega⟩; rw [isConj_iff]; rintro ⟨g, hg⟩
  have h2dvd : 2 ∣ m := even_iff_two_dvd.mp heven
  have hval1 : (1 : ZMod m).val = 1 := by
    simpa using (ZMod.val_natCast_of_lt (by omega : 1 < m) : ((1 : ℕ) : ZMod m).val = 1)
  rcases g with k | k
  · simp only [DihedralGroup.inv_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
      DihedralGroup.sr.injEq] at hg
    have hval := congr_arg ZMod.val hg; rw [hval1] at hval
    have hmod : ((0 - k + -k : ZMod m)).val % 2 = 0 := by
      have : (0 : ZMod m) - k + -k = ((2 * (-k).val : ℕ) : ZMod m) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]; ring
      rw [this, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h2dvd]; omega
    omega
  · simp only [DihedralGroup.inv_sr, DihedralGroup.sr_mul_sr, DihedralGroup.r_mul_sr,
      DihedralGroup.sr.injEq] at hg
    have hval := congr_arg ZMod.val hg; rw [hval1] at hval
    have hmod : ((k - (0 - k) : ZMod m)).val % 2 = 0 := by
      have : k - ((0 : ZMod m) - k) = ((2 * k.val : ℕ) : ZMod m) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]; ring
      rw [this, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h2dvd]; omega
    omega

private lemma isConj_sr_of_odd {m : ℕ} (hodd : Odd m) (i : ZMod m) :
    IsConj (DihedralGroup.sr (0 : ZMod m)) (DihedralGroup.sr i) := by
  let u := ZMod.unitOfCoprime 2 (Nat.prime_two.coprime_iff_not_dvd.mpr hodd.not_two_dvd_nat)
  rw [isConj_iff]; refine ⟨DihedralGroup.sr (u⁻¹ * i), ?_⟩
  simp only [DihedralGroup.inv_sr, DihedralGroup.sr_mul_sr, zero_sub, DihedralGroup.r_mul_sr,
    sub_neg_eq_add, DihedralGroup.sr.injEq, ← two_mul]; exact u.mul_inv_cancel_left i

/-- Case $(r, s) = (1, 0)$ (`line 502`): $G$ is cyclic of order $m = |G| \ge 2$. -/
theorem case_one_zero (G : Subgroup SO3) [Finite G]
    (x₀ : axisSet G) (hx₀ : Nat.card (axisFixSubgroup G x₀.1) = Nat.card G) :
    Nonempty (G ≃* Multiplicative (ZMod (Nat.card G))) := by
  have : IsCyclic (axisFixSubgroup G x₀.1) := isCyclic_axisFixSubgroup G x₀.1
  let e : axisFixSubgroup G x₀.1 ≃* G :=
    (MulEquiv.subgroupCongr (Subgroup.eq_top_of_card_eq (axisFixSubgroup G x₀.1) hx₀)).trans
      Subgroup.topEquiv
  exact ⟨(@zmodCyclicMulEquiv G _ (isCyclic_of_surjective e e.surjective)).symm⟩

private lemma eq_of_card_orbit_eq_one {G : Subgroup SO3} [Finite G] {m : ℕ} (hm : 2 ≤ m)
    (hcard : Nat.card G = 2 * m) (x : axisSet G)
    (hx_idx : (axisFixSubgroup G x.1).relIndex (axisStabilizer G x.1) = 2)
    (hx_card : Nat.card (axisFixSubgroup G x.1) = m) :
    ∀ y ∈ MulAction.orbit G x, y = x := by
  have horb_card : Nat.card (MulAction.orbit G x) = 1 := by
    rw [card_orbit_of_relIndex x hx_idx hx_card (by omega), hcard]; exact Nat.div_self (by omega)
  have hsub := subsingleton_of_nat_card_le_one (le_of_eq horb_card)
  exact fun y hy => congr_arg Subtype.val (hsub.elim ⟨y, hy⟩ ⟨x, MulAction.mem_orbit_self x⟩)

/-- Case $(r, s) = (1, 1)$ with $(g_1, g_2) = (2, m)$ (`line 526`). -/
theorem case_one_one_dihedral (G : Subgroup SO3) [Finite G] {m : ℕ} (hm : 2 ≤ m)
    (hcard : Nat.card G = 2 * m) (x₁ x₂ : axisSet G)
    (hx₁_idx : (axisFixSubgroup G x₁.1).relIndex (axisStabilizer G x₁.1) = 1)
    (hx₁_card : Nat.card (axisFixSubgroup G x₁.1) = 2)
    (hx₂_idx : (axisFixSubgroup G x₂.1).relIndex (axisStabilizer G x₂.1) = 2)
    (hx₂_card : Nat.card (axisFixSubgroup G x₂.1) = m)
    (horb_cover : ∀ y : axisSet G, y ∈ MulAction.orbit G x₁ ∨ y ∈ MulAction.orbit G x₂) :
    3 ≤ m ∧ Odd m ∧ Nonempty (G ≃* DihedralGroup m) := by
  have : NeZero m := ⟨by omega⟩
  have horb₂_eq := eq_of_card_orbit_eq_one hm hcard x₂ hx₂_idx hx₂_card
  have hother : ∀ y ∈ axisSet G, y ≠ x₂.1 → Nat.card (axisFixSubgroup G y) = 2 :=
    fun y hy hy_ne => by
      rcases horb_cover ⟨y, hy⟩ with h1 | h2
      · exact (card_axisFixSubgroup_of_mem_orbit h1).trans hx₁_card
      · exact absurd (congr_arg Subtype.val (horb₂_eq ⟨y, hy⟩ h2)) hy_ne
  let φ : G ≃* DihedralGroup m := dihedralMulEquivOfIndexTwoRotations hm hcard x₂.1 hx₂_card hother
  have hm3 : 3 ≤ m := by
    by_contra hlt; have hm2 : m = 2 := by omega
    subst hm2
    have hcomm_D2 : ∀ u v : DihedralGroup 2, u * v = v * u := by
      rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> decide
    have hcomm_G : ∀ a b : G, a * b = b * a := fun a b => φ.injective (by simp [hcomm_D2])
    obtain ⟨g₁, hg₁_ne1, hg₁_ax⟩ := mem_axisSet_iff.mp x₁.2
    have hcent : g₁ ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr fun g => hcomm_G g g₁
    have hstab₁_top : axisStabilizer G x₁.1 = ⊤ := by
      ext g; exact ⟨fun _ => trivial, fun _ => hg₁_ax ▸ central_element_fixes_axis hg₁_ne1 hcent g⟩
    have := card_axisStabilizer_eq_of_relIndex hx₁_idx
    rw [hstab₁_top, Subgroup.card_top, hcard, hx₁_card] at this; omega
  have hodd : Odd m := by
    by_contra hnot_odd; have heven : Even m := Nat.not_odd_iff_even.mp hnot_odd
    let a : G := φ.symm (DihedralGroup.sr (0 : ZMod m))
    let b : G := φ.symm (DihedralGroup.sr (1 : ZMod m))
    have hsr_ne1 : ∀ i : ZMod m, (φ.symm (DihedralGroup.sr i) : SO3) ≠ 1 := fun i h1 => by
      have hsr : DihedralGroup.sr i = 1 := by
        simpa using congr_arg φ (Subtype.ext h1 : φ.symm (.sr i) = 1)
      cases hsr
    have ha_ne1 := hsr_ne1 0; have hb_ne1 := hsr_ne1 1
    have hsr_not_x₂ : ∀ (i : ZMod m) (hne1 : (φ.symm (DihedralGroup.sr i) : SO3) ≠ 1),
        (⟨rotationAxis hne1, mem_axisSet_iff.mpr ⟨φ.symm (DihedralGroup.sr i), hne1, rfl⟩⟩ :
          axisSet G) ≠ x₂ := by
      intro i hne1 heq
      have hfix : φ.symm (DihedralGroup.sr i) ∈ axisFixSubgroup G x₂.1 :=
        (congr_arg Subtype.val heq) ▸
          mem_axisFixSubgroup_iff.mpr fun v hv => (mem_rotationAxis_iff hne1 v).mp hv
      have hcyc2 : IsCyclic (axisFixSubgroup G x₂.1) := isCyclic_axisFixSubgroup G x₂.1
      obtain ⟨c, hc⟩ := IsCyclic.exists_generator (α := axisFixSubgroup G x₂.1)
      have hc_ord : orderOf c.1 = m := by
        have := orderOf_eq_card_of_forall_mem_zpowers hc
        rw [Subgroup.orderOf_mk] at this; exact this.trans hx₂_card
      have hφc_comm : DihedralGroup.sr i * φ c.1 = φ c.1 * DihedralGroup.sr i := by
        simpa using congr_arg φ
          (congr_arg Subtype.val (hcyc2.isMulCommutative.is_comm.comm ⟨_, hfix⟩ c))
      have hφc_ord : orderOf (φ c.1) = m := by rw [φ.orderOf_eq, hc_ord]
      rcases hφc : φ c.1 with j | j
      · rw [hφc, DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr.injEq] at hφc_comm
        have hj2 : j * (2 : ZMod m) = 0 := by
          calc j * (2 : ZMod m) = (i + j) - (i - j) := by ring
            _ = 0 := by rw [hφc_comm, sub_self]
        have hdvd2 : orderOf (DihedralGroup.r j) ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr
          (by rw [DihedralGroup.r_pow, Nat.cast_ofNat, hj2, DihedralGroup.r_zero])
        rw [← hφc, hφc_ord] at hdvd2; have := Nat.le_of_dvd (by norm_num) hdvd2; omega
      · rw [hφc, DihedralGroup.orderOf_sr] at hφc_ord; omega
    obtain ⟨g, _, hconj_ab⟩ := exists_conj_eq_of_orbit_two hx₁_card ha_ne1 hb_ne1
      ((horb_cover _).resolve_right fun h2 => hsr_not_x₂ 0 ha_ne1 (horb₂_eq _ h2))
      ((horb_cover _).resolve_right fun h2 => hsr_not_x₂ 1 hb_ne1 (horb₂_eq _ h2))
    exact not_isConj_sr_zero_one_of_even hm heven
      (isConj_iff.mpr ⟨φ g, by simpa [a, b] using congr_arg φ hconj_ab⟩)
  exact ⟨hm3, hodd, ⟨φ⟩⟩

/-- Case $(r, s) = (1, 1)$ with $(g_1, g_2) = (3, 2)$ and $|G| = 12$ (`line 528`). -/
theorem case_one_one_tetrahedral (G : Subgroup SO3) [Finite G] (hcard : Nat.card G = 12)
    (x₁ : axisSet G)
    (hx₁_idx : (axisFixSubgroup G x₁.1).relIndex (axisStabilizer G x₁.1) = 1)
    (hx₁_card : Nat.card (axisFixSubgroup G x₁.1) = 3) :
    Nonempty (G ≃* alternatingGroup (Fin 4)) := by
  have horb_card : Nat.card (MulAction.orbit G x₁) = 4 := by
    rw [card_orbit_of_relIndex x₁ hx₁_idx hx₁_card (by omega), hcard]
  have : Fintype (MulAction.orbit G x₁) := Fintype.ofFinite _
  let e : MulAction.orbit G x₁ ≃ Fin 4 :=
    Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, horb_card])
  let φ : G →* Equiv.Perm (Fin 4) :=
    e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G (MulAction.orbit G x₁))
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]; intro g hg; by_contra hg1
    have hsq1 : g ^ 2 = 1 := ker_sq_eq_one_of_orbit_action x₁ horb_card e hg
    have hstab_x₁ : g ∈ axisStabilizer G x₁.1 := by
      have hperm := Equiv.ext_iff.mp
        (e.permCongrHom.injective (hg.trans (map_one _).symm)) ⟨x₁, MulAction.mem_orbit_self x₁⟩
      simp only [MulAction.toPermHom_apply, Equiv.Perm.coe_one, id_eq, Subtype.ext_iff] at hperm
      exact hperm
    have hord_dvd : orderOf g ∣ 3 := by
      have hdvd := orderOf_dvd_natCard (⟨g, hstab_x₁⟩ : axisStabilizer G x₁.1)
      rw [Subgroup.orderOf_mk, card_axisStabilizer_eq_of_relIndex hx₁_idx, hx₁_card,
        one_mul] at hdvd
      exact hdvd
    have hord3 : orderOf g = 3 :=
      orderOf_eq_prime_of_pow_eq_one Nat.prime_three (orderOf_dvd_iff_pow_eq_one.mp hord_dvd) hg1
    have hord_dvd2 : orderOf g ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr hsq1
    rw [hord3] at hord_dvd2; norm_num at hord_dvd2
  have hrange_idx : φ.range.index = 2 := by
    have hmul := φ.range.card_mul_index
    rw [(nat_card_range_of_injective φ hφ_inj).trans hcard, Nat.card_perm, Nat.card_fin] at hmul
    norm_num [Nat.factorial] at hmul; omega
  exact ⟨(mulEquivRangeOfInjective φ hφ_inj).trans
    (MulEquiv.subgroupCongr (Equiv.Perm.eq_alternatingGroup_of_index_eq_two hrange_idx))⟩

/-- Case $(r, s) = (0, 3)$ with $(g_1, g_2, g_3) = (2, 2, m)$ (`line 537`). -/
theorem case_zero_three_dihedral (G : Subgroup SO3) [Finite G] {m : ℕ} (hm : 2 ≤ m)
    (hcard : Nat.card G = 2 * m) (x₁ x₂ x₃ : axisSet G)
    (hx₁_card : Nat.card (axisFixSubgroup G x₁.1) = 2)
    (hx₂_card : Nat.card (axisFixSubgroup G x₂.1) = 2)
    (hx₃_idx : (axisFixSubgroup G x₃.1).relIndex (axisStabilizer G x₃.1) = 2)
    (hx₃_card : Nat.card (axisFixSubgroup G x₃.1) = m)
    (horb_cover : ∀ y : axisSet G,
      y ∈ MulAction.orbit G x₁ ∨ y ∈ MulAction.orbit G x₂ ∨ y ∈ MulAction.orbit G x₃)
    (hdisj₁₂ : Disjoint (MulAction.orbit G x₁) (MulAction.orbit G x₂)) :
    Even m ∧ Nonempty (G ≃* DihedralGroup m) := by
  have : NeZero m := ⟨by omega⟩
  have horb₃_eq := eq_of_card_orbit_eq_one hm hcard x₃ hx₃_idx hx₃_card
  have hother : ∀ y ∈ axisSet G, y ≠ x₃.1 → Nat.card (axisFixSubgroup G y) = 2 :=
    fun y hy hy_ne => by
      rcases horb_cover ⟨y, hy⟩ with h1 | h2 | h3
      · exact (card_axisFixSubgroup_of_mem_orbit h1).trans hx₁_card
      · exact (card_axisFixSubgroup_of_mem_orbit h2).trans hx₂_card
      · exact absurd (congr_arg Subtype.val (horb₃_eq ⟨y, hy⟩ h3)) hy_ne
  let φ : G ≃* DihedralGroup m := dihedralMulEquivOfIndexTwoRotations hm hcard x₃.1 hx₃_card hother
  have heven : Even m := by
    by_contra hnot_even; have hodd : Odd m := Nat.not_even_iff_odd.mp hnot_even
    obtain ⟨g₁, hg₁_ne1, hg₁_ax⟩ := mem_axisSet_iff.mp x₁.2
    obtain ⟨g₂, hg₂_ne1, hg₂_ax⟩ := mem_axisSet_iff.mp x₂.2
    have hnot_x₃ : ∀ g : G, (hg : (g : SO3) ≠ 1) →
        rotationAxis hg ≠ x₃.1 → g ∉ axisFixSubgroup G x₃.1 := fun g hg hne hfix =>
      hne (eq_of_mem_axisFixSubgroup_of_ne_one hg
        (mem_axisFixSubgroup_iff.mpr fun v hv => (mem_rotationAxis_iff hg v).mp hv) hfix)
    have hne_x₃ : ∀ x : axisSet G, Nat.card (axisFixSubgroup G x.1) = 2 → x ≠ x₃ :=
      fun x hx heq => by
        have : m = 2 := by rw [← hx₃_card, ← heq, hx]
        subst this; exact absurd hodd (by decide)
    obtain ⟨i₁, hi₁⟩ := exists_sr_of_not_mem_axisFixSubgroup hm hodd hx₃_card φ
      (hnot_x₃ g₁ hg₁_ne1 (hg₁_ax ▸ Subtype.coe_ne_coe.mpr (hne_x₃ x₁ hx₁_card)))
    obtain ⟨i₂, hi₂⟩ := exists_sr_of_not_mem_axisFixSubgroup hm hodd hx₃_card φ
      (hnot_x₃ g₂ hg₂_ne1 (hg₂_ax ▸ Subtype.coe_ne_coe.mpr (hne_x₃ x₂ hx₂_card)))
    obtain ⟨k_D, hk_D⟩ :=
      isConj_iff.mp ((isConj_sr_of_odd hodd i₁).symm.trans (isConj_sr_of_odd hodd i₂))
    let k : G := φ.symm k_D
    have hk_conj : k * g₁ * k⁻¹ = g₂ := φ.injective (by
      simp only [map_mul, map_inv, k, MulEquiv.apply_symm_apply, hi₁, hi₂]; exact hk_D)
    have hk_ax : (k : SO3) • x₁.1 = x₂.1 := by
      rw [← hg₁_ax, ← hg₂_ax, ← rotationAxis_conj (k : SO3) hg₁_ne1]; congr 1
      exact congr_arg Subtype.val hk_conj
    exact Set.disjoint_left.mp hdisj₁₂ (MulAction.mem_orbit_self x₁)
      ⟨k⁻¹, Subtype.ext (inv_smul_eq_iff.mpr hk_ax.symm)⟩
  exact ⟨heven, ⟨φ⟩⟩

/-- Case $(r, s) = (0, 3)$ with $(g_1, g_2, g_3) = (2, 3, 3)$ and $|G| = 12$ (`line 541`) is
impossible. -/
theorem case_zero_three_two_three_three_absurd (G : Subgroup SO3) [Finite G]
    (hcard : Nat.card G = 12) (x₁ x₂ x₃ : axisSet G)
    (hx₁_card : Nat.card (axisFixSubgroup G x₁.1) = 2)
    (hx₂_idx : (axisFixSubgroup G x₂.1).relIndex (axisStabilizer G x₂.1) = 2)
    (hx₂_card : Nat.card (axisFixSubgroup G x₂.1) = 3)
    (hx₃_idx : (axisFixSubgroup G x₃.1).relIndex (axisStabilizer G x₃.1) = 2)
    (hx₃_card : Nat.card (axisFixSubgroup G x₃.1) = 3)
    (horb_cover : ∀ y : axisSet G,
      y ∈ MulAction.orbit G x₁ ∨ y ∈ MulAction.orbit G x₂ ∨ y ∈ MulAction.orbit G x₃)
    (hdisj₂₃ : Disjoint (MulAction.orbit G x₂) (MulAction.orbit G x₃)) :
    False := by
  classical
  have horb₂_card : Nat.card (MulAction.orbit G x₂) = 2 := by
    rw [card_orbit_of_relIndex x₂ hx₂_idx hx₂_card (by omega), hcard]
  have horb₃_card : Nat.card (MulAction.orbit G x₃) = 2 := by
    rw [card_orbit_of_relIndex x₃ hx₃_idx hx₃_card (by omega), hcard]
  let S : Set (axisSet G) := MulAction.orbit G x₂ ∪ MulAction.orbit G x₃
  have hS_inv : ∀ (g : G) (y : S), g • y.1 ∈ S := by
    rintro g ⟨y, hy | hy⟩
    · left; obtain ⟨h, rfl⟩ := MulAction.mem_orbit_iff.mp hy; exact ⟨g * h, mul_smul g h x₂⟩
    · right; obtain ⟨h, rfl⟩ := MulAction.mem_orbit_iff.mp hy; exact ⟨g * h, mul_smul g h x₃⟩
  let actS : MulAction G S :=
    { smul := fun g y => ⟨g • y.1, hS_inv g y⟩,
      one_smul := fun y => Subtype.ext (one_smul G y.1),
      mul_smul := fun g h y => Subtype.ext (mul_smul g h y.1) }
  have hS_card : Nat.card S = 4 := by
    rw [Nat.card_congr (Equiv.Set.union hdisj₂₃), Nat.card_sum, horb₂_card, horb₃_card]
  have : Fintype S := Fintype.ofFinite S
  let e : S ≃ Fin 4 := Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, hS_card])
  let φ : G →* Equiv.Perm (Fin 4) :=
    e.permCongrHom.toMonoidHom.comp (@MulAction.toPermHom G S _ actS)
  have hker_sq : ∀ g ∈ φ.ker, g ^ 2 = 1 := fun g hg => by
    by_contra hg2; have hg2' : ((g ^ 2 : G) : SO3) ≠ 1 := fun h => hg2 (Subtype.ext h)
    have hfix_S : ∀ y : S, g ^ 2 ∈ axisFixSubgroup G y.1.1 := fun y => by
      have hperm := Equiv.ext_iff.mp (e.permCongrHom.injective (hg.trans (map_one _).symm)) y
      simp only [MulAction.toPermHom_apply, Equiv.Perm.coe_one, id_eq, Subtype.ext_iff] at hperm
      exact sq_mem_axisFixSubgroup_of_mem_axisStabilizer hperm
    have hle1 := nat_card_le_one_of_subsingleton ⟨fun y z => Subtype.ext (Subtype.ext
      (eq_of_mem_axisFixSubgroup_of_ne_one hg2' (hfix_S y) (hfix_S z)))⟩
    rw [hS_card] at hle1; omega
  have hker_dvd_four : Nat.card φ.ker ∣ 4 :=
    isPGroup_two_card_dvd φ.ker hker_sq (n := 2) (by rw [hcard]; norm_num)
  have hker_cases : Nat.card φ.ker = 1 ∨ Nat.card φ.ker = 2 ∨ Nat.card φ.ker = 4 := by
    have hle := Nat.le_of_dvd (by norm_num) hker_dvd_four
    have hpos : 0 < Nat.card φ.ker := Nat.card_pos
    interval_cases Nat.card φ.ker <;> simp at hker_dvd_four ⊢
  rcases hker_cases with h1 | h2 | h4
  · have hφ_inj : Function.Injective φ :=
      (MonoidHom.ker_eq_bot_iff φ).mp (Subgroup.eq_bot_of_card_eq _ h1)
    have hrange_idx : φ.range.index = 2 := by
      have hmul := φ.range.card_mul_index
      rw [(nat_card_range_of_injective φ hφ_inj).trans hcard, Nat.card_perm, Nat.card_fin] at hmul
      norm_num [Nat.factorial] at hmul; omega
    let ψ : G ≃* alternatingGroup (Fin 4) := (mulEquivRangeOfInjective φ hφ_inj).trans
      (MulEquiv.subgroupCongr (Equiv.Perm.eq_alternatingGroup_of_index_eq_two hrange_idx))
    let H : Subgroup (alternatingGroup (Fin 4)) := (axisStabilizer G x₂.1).map ψ.toMonoidHom
    have hH_idx : H.index = 2 := by
      have hmul := H.card_mul_index
      have hH_card : Nat.card H = 6 := by
        rw [← Nat.card_congr (Subgroup.equivMapOfInjective _ ψ.toMonoidHom ψ.injective).toEquiv,
          card_axisStabilizer_eq_of_relIndex hx₂_idx, hx₂_card]
      rw [hH_card, nat_card_alternatingGroup, Nat.card_fin] at hmul
      norm_num [Nat.factorial] at hmul; omega
    have hH_top : H = ⊤ := by
      rw [eq_top_iff, ← alternatingGroup.closure_isThreeCycles_eq_top, Subgroup.closure_le]
      rintro σ hσ3
      have hord3 : orderOf σ = 3 := by rw [← Subgroup.orderOf_coe]; exact hσ3.orderOf
      have hpow2 : σ ^ 2 ∈ H := by rw [sq, Subgroup.mul_mem_iff_of_index_two hH_idx]
      have hpow4 : (σ ^ 2) ^ 2 ∈ H := H.pow_mem hpow2 2
      have hσ3_eq : σ ^ 3 = 1 := hord3 ▸ pow_orderOf_eq_one σ
      have h4_eq : (σ ^ 2) ^ 2 = σ := by calc (σ ^ 2) ^ 2 = σ ^ 3 * σ := by group
        _ = σ := by rw [hσ3_eq, one_mul]
      rwa [h4_eq] at hpow4
    rw [hH_top, Subgroup.index_top] at hH_idx; omega
  · obtain ⟨z₀, hz₀_ne1, hz₀_cent⟩ := center_mem_of_ker_card_eq_two φ h2
    refine absurd_of_central_element hz₀_ne1 hz₀_cent fun y => ?_
    rcases horb_cover y with h1 | h2' | h3
    · rw [(card_axisFixSubgroup_of_mem_orbit h1).trans hx₁_card, hcard]; omega
    · rw [(card_axisFixSubgroup_of_mem_orbit h2').trans hx₂_card, hcard]; omega
    · rw [(card_axisFixSubgroup_of_mem_orbit h3).trans hx₃_card, hcard]; omega
  · have hrange_card : Nat.card φ.range = 3 := by
      have hmul := φ.ker.card_mul_index
      rw [h4, hcard, Subgroup.index_eq_card,
        Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv] at hmul; omega
    let _ : MulAction φ.range S :=
      MulAction.compHom S (e.permCongrHom.symm.toMonoidHom.comp φ.range.subtype)
    let y₀ : S := ⟨x₂, Or.inl (MulAction.mem_orbit_self x₂)⟩
    let injOrb : MulAction.orbit G x₂ → MulAction.orbit φ.range y₀ := fun z =>
      ⟨⟨z.1, Or.inl z.2⟩, by
        obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp z.2
        refine ⟨⟨φ g, g, rfl⟩, Subtype.ext ?_⟩
        change (e.symm (φ g (e y₀))).1 = z.1
        have hact : (e.symm (φ g (e y₀))).1 = g • x₂ := by simp [φ, y₀]; rfl
        exact hact.trans hg⟩
    have hinj : Function.Injective injOrb := fun a b hab => by
      cases a; cases b; cases hab; rfl
    let toOrb : MulAction.orbit φ.range y₀ → MulAction.orbit G x₂ := fun z =>
      ⟨z.1.1, by
        obtain ⟨⟨_, g, rfl⟩, hz⟩ := MulAction.mem_orbit_iff.mp z.2
        refine ⟨g, ?_⟩
        have hz1 := congr_arg Subtype.val hz
        change (e.symm (φ g (e y₀))).1 = z.1.1 at hz1
        have hact : (e.symm (φ g (e y₀))).1 = g • x₂ := by simp [φ, y₀]; rfl
        exact hact.symm.trans hz1⟩
    have hto_inj : Function.Injective toOrb := fun _ _ hab =>
      Subtype.ext (Subtype.ext (Subtype.mk.inj hab))
    have hfin1 : Fintype (MulAction.orbit G x₂) := Fintype.ofFinite _
    have hfin2 : Fintype (MulAction.orbit φ.range y₀) := Fintype.ofFinite _
    have horb_eq2 : Nat.card (MulAction.orbit φ.range y₀) = 2 := by
      rw [Nat.card_eq_fintype_card]; rw [Nat.card_eq_fintype_card] at horb₂_card
      exact le_antisymm (horb₂_card ▸ Fintype.card_le_of_injective toOrb hto_inj)
        (horb₂_card ▸ Fintype.card_le_of_injective injOrb hinj)
    have hmul := (MulAction.stabilizer φ.range y₀).card_mul_index
    rw [Subgroup.index_eq_card,
      ← Nat.card_congr (MulAction.orbitEquivQuotientStabilizer φ.range y₀),
      hrange_card, horb_eq2] at hmul
    omega

/-- Case $(r, s) = (0, 3)$ with $(g_1, g_2, g_3) = (2, 3, 4)$ and $|G| = 24$ (`line 543`). -/
theorem case_zero_three_octahedral (G : Subgroup SO3) [Finite G] (hcard : Nat.card G = 24)
    (x₁ x₂ x₃ : axisSet G)
    (hx₁_card : Nat.card (axisFixSubgroup G x₁.1) = 2)
    (hx₂_idx : (axisFixSubgroup G x₂.1).relIndex (axisStabilizer G x₂.1) = 2)
    (hx₂_card : Nat.card (axisFixSubgroup G x₂.1) = 3)
    (hx₃_card : Nat.card (axisFixSubgroup G x₃.1) = 4)
    (horb_cover : ∀ y : axisSet G,
      y ∈ MulAction.orbit G x₁ ∨ y ∈ MulAction.orbit G x₂ ∨ y ∈ MulAction.orbit G x₃) :
    Nonempty (G ≃* Equiv.Perm (Fin 4)) := by
  have horb₂_card : Nat.card (MulAction.orbit G x₂) = 4 := by
    rw [card_orbit_of_relIndex x₂ hx₂_idx hx₂_card (by omega), hcard]
  have : Fintype (MulAction.orbit G x₂) := Fintype.ofFinite _
  let e : MulAction.orbit G x₂ ≃ Fin 4 :=
    Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, horb₂_card])
  let φ : G →* Equiv.Perm (Fin 4) :=
    e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G (MulAction.orbit G x₂))
  have hker_dvd_eight : Nat.card φ.ker ∣ 8 := isPGroup_two_card_dvd φ.ker
    (fun _ hg => ker_sq_eq_one_of_orbit_action x₂ horb₂_card e hg)
    (n := 3) (by rw [hcard]; norm_num)
  have hfour_dvd_range : 4 ∣ Nat.card φ.range := by
    let _ : MulAction φ.range (MulAction.orbit G x₂) :=
      MulAction.compHom (MulAction.orbit G x₂)
        (e.permCongrHom.symm.toMonoidHom.comp φ.range.subtype)
    let y₀ : MulAction.orbit G x₂ := ⟨x₂, MulAction.mem_orbit_self x₂⟩
    have horb_univ : MulAction.orbit φ.range y₀ = Set.univ :=
      Set.eq_univ_of_forall fun z => by
        obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G y₀ z
        exact ⟨⟨φ g, g, rfl⟩, by change e.symm (φ g (e y₀)) = z; simpa [φ] using hg⟩
    have hmul := Nat.card_congr (MulAction.orbitEquivQuotientStabilizer φ.range y₀)
    rw [horb_univ, Nat.card_congr (Equiv.Set.univ _), horb₂_card] at hmul
    have hstab := (MulAction.stabilizer φ.range y₀).card_mul_index
    rw [Subgroup.index_eq_card, ← hmul] at hstab
    exact ⟨Nat.card (MulAction.stabilizer φ.range y₀), by linarith⟩
  have hker_dvd_six : Nat.card φ.ker ∣ 6 := by
    obtain ⟨q, hq⟩ := hfour_dvd_range; have hmul := φ.ker.card_mul_index
    rw [hcard, Subgroup.index_eq_card,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv, hq] at hmul
    exact ⟨q, by linarith⟩
  have hker_cases : Nat.card φ.ker = 1 ∨ Nat.card φ.ker = 2 := by
    have hdvd2 : Nat.card φ.ker ∣ 2 := (Nat.dvd_gcd hker_dvd_eight hker_dvd_six).trans (by decide)
    have hle := Nat.le_of_dvd (by norm_num) hdvd2; have hpos : 0 < Nat.card φ.ker := Nat.card_pos
    omega
  rcases hker_cases with h1 | h2
  · have hφ_inj : Function.Injective φ :=
      (MonoidHom.ker_eq_bot_iff φ).mp (Subgroup.eq_bot_of_card_eq _ h1)
    exact ⟨mulEquivOfInjectiveCardEq φ hφ_inj (by rw [hcard, Nat.card_perm, Nat.card_fin]; decide)⟩
  · exfalso; obtain ⟨z₀, hz₀_ne1, hz₀_cent⟩ := center_mem_of_ker_card_eq_two φ h2
    refine absurd_of_central_element hz₀_ne1 hz₀_cent fun y => ?_
    rcases horb_cover y with h1 | h2' | h3
    · rw [(card_axisFixSubgroup_of_mem_orbit h1).trans hx₁_card, hcard]; omega
    · rw [(card_axisFixSubgroup_of_mem_orbit h2').trans hx₂_card, hcard]; omega
    · rw [(card_axisFixSubgroup_of_mem_orbit h3).trans hx₃_card, hcard]; omega

end Papers.arxiv_2305_00722
