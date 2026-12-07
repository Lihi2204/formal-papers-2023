module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphael Steiner, "Hadwiger’s conjecture and
   topological bounds", arXiv:2312.17130 (v2), https://arxiv.org/abs/2312.17130, DOI:
   https://doi.org/10.1016/j.ejc.2024.104033. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Schrijver.Defs

/-!
# Odd-Cycle Parameterization and Special Sets for `S(2k - 1, k - 1)`

This module formalizes the odd-cycle parameterization of the boundary Schrijver graph
$S(2k - 1, k - 1) \cong C_{2k - 1}$ ($k \ge 2$), together with the two special cyclically stable
endpoint sets $A_0, A_1$ and the vertex $2$-coloring used in Section 3 of Raphael Steiner,
*"Hadwiger's conjecture and topological bounds"* (`arXiv:2312.17130v2`).

## Main declarations

* `mod_eq_mod_iff_of_lt`, `cycleGraph_fin_adj_iff`: modular arithmetic and adjacency
  characterizations on `Fin M` for `SimpleGraph.cycleGraph M`.
* `oddCycleFinset`, `schrijverOddCycleIso`, `schrijverOddCycleIso_apply_val`: cyclic arithmetic
  progression `{t, t + 2, ..., t + 2(k - 2)}` in `Fin (2 * k - 1)` and canonical graph isomorphism
  `SimpleGraph.cycleGraph (2 * k - 1) ≃g SimpleGraph.schrijverGraph (2 * k - 1) (k - 1)` for
  `2 ≤ k`.
* `schrijverSpecialOddSet`, `schrijverSpecialEvenSet`, `schrijverSpecialOddSet_eq_oddCycle`,
  `schrijverSpecialEvenSet_eq_oddCycle`, `disjoint_schrijverSpecialOddSet_evenSet`: the disjoint
  special cyclically stable sets $A_0 = \{1, 3, \dots, 2k - 3\}$ and
  $A_1 = \{0, 2, \dots, 2k - 4\}$ in `Fin (2 * k - 1)`.
* `schrijverCycleColoring`, `schrijverCycleColoring_eq_decide`,
  `schrijverCycleColoring_eq_true_iff`, `schrijverCycleColoring_oddCycle`: the $2$-coloring
  $c \colon \mathcal{A} \to \mathrm{Bool}$ on `SimpleGraph.schrijverGraph (2 * k - 1) (k - 1)` and
  its parity alternation along `schrijverOddCycleIso`.

## Source correspondence

Corresponds to `main.tex`, Section 3 (the
$S(2k - 1, k - 1) \cong C_{2k - 1}$ isomorphism, special sets, and $2$-coloring in the proof of
`\label{thm:schrijver}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_17130

open SimpleGraph Finset

/-! ### 1. Odd-Cycle Parameterization of `S(2k - 1, k - 1)` -/

section OddCycle

/-- Two natural numbers strictly below `2 * M` are congruent modulo `M` iff they are equal or
differ by `M`. -/
lemma mod_eq_mod_iff_of_lt {M a b : ℕ} (ha : a < 2 * M) (hb : b < 2 * M) :
    a % M = b % M ↔ a = b ∨ a + M = b ∨ b + M = a := by
  by_cases haM : a < M <;> by_cases hbM : b < M
  · rw [Nat.mod_eq_of_lt haM, Nat.mod_eq_of_lt hbM]; omega
  · have hbM' : b - M < M := by omega
    rw [Nat.mod_eq_of_lt haM, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hbM']; omega
  · have haM' : a - M < M := by omega
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt haM', Nat.mod_eq_of_lt hbM]; omega
  · have haM' : a - M < M := by omega
    have hbM' : b - M < M := by omega
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt haM',
      Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hbM']; omega

/-- Adjacency in `SimpleGraph.cycleGraph M` (`3 ≤ M`) holds iff one vertex is the modular
successor of the other. -/
lemma cycleGraph_fin_adj_iff {M : ℕ} (hM : 3 ≤ M) (a b : Fin M) :
    (cycleGraph M).Adj a b ↔ (a.val + 1) % M = b.val ∨ (b.val + 1) % M = a.val := by
  have hsub : ∀ x y : Fin M, (x - y).val = 1 ↔ (y.val + 1) % M = x.val := by
    intro x y; have hxlt := x.isLt; have hylt := y.isLt
    have hmod : (y.val + 1) % M = x.val % M ↔
        y.val + 1 = x.val ∨ y.val + 1 + M = x.val ∨ x.val + M = y.val + 1 :=
      mod_eq_mod_iff_of_lt (by omega) (by omega)
    rw [← Nat.mod_eq_of_lt hxlt, hmod]
    by_cases hyx : y ≤ x
    · rw [Fin.coe_sub_iff_le.mpr hyx]; omega
    · push Not at hyx; rw [Fin.coe_sub_iff_lt.mpr hyx]; omega
  rw [cycleGraph_adj', hsub b a, hsub a b, or_comm]

/-- Cyclic arithmetic progression `{t, t + 2, ..., t + 2(k - 2)}` in `Fin (2 * k - 1)`. -/
@[expose] def oddCycleFinset {k : ℕ} (hk : 2 ≤ k) (t : Fin (2 * k - 1)) :
    Finset (Fin (2 * k - 1)) :=
  (Finset.univ : Finset (Fin (k - 1))).image fun j ↦
    ⟨(t.val + 2 * j.val) % (2 * k - 1), Nat.mod_lt _ (by omega)⟩

private lemma mem_oddCycleFinset {k : ℕ} {hk : 2 ≤ k} {t x : Fin (2 * k - 1)} :
    x ∈ oddCycleFinset hk t ↔ ∃ j : Fin (k - 1), (t.val + 2 * j.val) % (2 * k - 1) = x.val := by
  simp [oddCycleFinset, Fin.ext_iff]

private lemma card_oddCycleFinset {k : ℕ} (hk : 2 ≤ k) (t : Fin (2 * k - 1)) :
    (oddCycleFinset hk t).card = k - 1 := by
  rw [oddCycleFinset, Finset.card_image_of_injective, Finset.card_fin]
  intro j₁ j₂ h; have hval := Fin.mk.inj h
  have ht := t.isLt; have hj₁ := j₁.isLt; have hj₂ := j₂.isLt
  rw [mod_eq_mod_iff_of_lt (by omega) (by omega)] at hval; exact Fin.ext (by omega)

private lemma isCyclicallyStable_oddCycleFinset {k : ℕ} (hk : 2 ≤ k) (t : Fin (2 * k - 1)) :
    (oddCycleFinset hk t).IsCyclicallyStable := by
  intro x hx y hy _ hadj
  obtain ⟨j₁, hj₁⟩ := mem_oddCycleFinset.mp hx; obtain ⟨j₂, hj₂⟩ := mem_oddCycleFinset.mp hy
  have ht := t.isLt
  have hstep : ∀ u v : Fin (2 * k - 1), (v.val + 1) % (2 * k - 1) = u.val →
      ∀ i₁ i₂ : Fin (k - 1), (t.val + 2 * i₁.val) % (2 * k - 1) = u.val →
      (t.val + 2 * i₂.val) % (2 * k - 1) = v.val → False := by
    intro u v huv i₁ i₂ hi₁ hi₂; have hi₁lt := i₁.isLt; have hi₂lt := i₂.isLt
    rw [← hi₂, Nat.mod_add_mod, ← hi₁, mod_eq_mod_iff_of_lt (by omega) (by omega)] at huv; omega
  rcases (cycleGraph_fin_adj_iff (by omega) x y).mp hadj with h | h
  · exact hstep y x h j₂ j₁ hj₂ hj₁
  · exact hstep x y h j₁ j₂ hj₁ hj₂

private lemma mem_cyclicallyStableFinsets_oddCycleFinset {k : ℕ} (hk : 2 ≤ k)
    (t : Fin (2 * k - 1)) :
    oddCycleFinset hk t ∈ Finset.cyclicallyStableFinsets (2 * k - 1) (k - 1) :=
  Finset.mem_cyclicallyStableFinsets.mpr
    ⟨card_oddCycleFinset hk t, isCyclicallyStable_oddCycleFinset hk t⟩

private lemma disjoint_oddCycleFinset_iff {k : ℕ} (hk : 2 ≤ k) (t₁ t₂ : Fin (2 * k - 1)) :
    Disjoint (oddCycleFinset hk t₁) (oddCycleFinset hk t₂) ↔
      (cycleGraph (2 * k - 1)).Adj t₁ t₂ := by
  have ht₁ := t₁.isLt; have ht₂ := t₂.isLt
  have hnot : ¬ Disjoint (oddCycleFinset hk t₁) (oddCycleFinset hk t₂) ↔
      ∃ j₁ j₂ : Fin (k - 1),
        t₁.val + 2 * j₁.val = t₂.val + 2 * j₂.val ∨
        t₁.val + 2 * j₁.val + (2 * k - 1) = t₂.val + 2 * j₂.val ∨
        t₂.val + 2 * j₂.val + (2 * k - 1) = t₁.val + 2 * j₁.val := by
    rw [Finset.not_disjoint_iff]
    constructor
    · rintro ⟨x, hx₁, hx₂⟩
      obtain ⟨j₁, hj₁⟩ := mem_oddCycleFinset.mp hx₁; obtain ⟨j₂, hj₂⟩ := mem_oddCycleFinset.mp hx₂
      have hj₁lt := j₁.isLt; have hj₂lt := j₂.isLt
      exact ⟨j₁, j₂, (mod_eq_mod_iff_of_lt (by omega) (by omega)).mp (hj₁.trans hj₂.symm)⟩
    · rintro ⟨j₁, j₂, h⟩; have hj₁lt := j₁.isLt; have hj₂lt := j₂.isLt
      exact ⟨⟨(t₁.val + 2 * j₁.val) % (2 * k - 1), Nat.mod_lt _ (by omega)⟩,
        mem_oddCycleFinset.mpr ⟨j₁, rfl⟩,
        mem_oddCycleFinset.mpr ⟨j₂, ((mod_eq_mod_iff_of_lt (by omega) (by omega)).mpr h).symm⟩⟩
  rw [← not_iff_not, hnot, cycleGraph_fin_adj_iff (by omega)]; clear hnot
  constructor
  · rintro ⟨j₁, j₂, h⟩ hadj; have hj₁lt := j₁.isLt; have hj₂lt := j₂.isLt
    rcases hadj with h1 | h2
    · rw [← Nat.mod_eq_of_lt ht₂, mod_eq_mod_iff_of_lt (by omega) (by omega)] at h1; omega
    · rw [← Nat.mod_eq_of_lt ht₁, mod_eq_mod_iff_of_lt (by omega) (by omega)] at h2; omega
  · intro hnotadj; push Not at hnotadj
    have hne1 : t₁.val + 1 ≠ t₂.val := fun h1 ↦ hnotadj.1 (by rw [h1, Nat.mod_eq_of_lt ht₂])
    have hne2 : t₂.val + 1 ≠ t₁.val := fun h2 ↦ hnotadj.2 (by rw [h2, Nat.mod_eq_of_lt ht₁])
    have hneM1 : ¬ (t₁.val = 2 * k - 2 ∧ t₂.val = 0) := fun ⟨h1, h2⟩ ↦
      hnotadj.1 (by
        have heq : t₁.val + 1 = 2 * k - 1 := by omega
        rw [heq, Nat.mod_self, h2])
    have hneM2 : ¬ (t₂.val = 2 * k - 2 ∧ t₁.val = 0) := fun ⟨h2, h1⟩ ↦
      hnotadj.2 (by
        have heq : t₂.val + 1 = 2 * k - 1 := by omega
        rw [heq, Nat.mod_self, h1])
    rcases lt_trichotomy t₁.val t₂.val with hlt | heq | hgt
    · set d := t₂.val - t₁.val
      rcases Nat.mod_two_eq_zero_or_one d with heven | hodd
      · exact ⟨⟨d / 2, by omega⟩, ⟨0, by omega⟩, Or.inl (by dsimp; omega)⟩
      · exact ⟨⟨0, by omega⟩, ⟨((2 * k - 1) - d) / 2, by omega⟩, Or.inr (Or.inl (by dsimp; omega))⟩
    · exact ⟨⟨0, by omega⟩, ⟨0, by omega⟩, Or.inl (by dsimp; omega)⟩
    · set d := t₁.val - t₂.val
      rcases Nat.mod_two_eq_zero_or_one d with heven | hodd
      · exact ⟨⟨0, by omega⟩, ⟨d / 2, by omega⟩, Or.inl (by dsimp; omega)⟩
      · exact ⟨⟨((2 * k - 1) - d) / 2, by omega⟩, ⟨0, by omega⟩, Or.inr (Or.inr (by dsimp; omega))⟩

private lemma oddCycleFinset_injective {k : ℕ} (hk : 2 ≤ k) :
    Function.Injective (oddCycleFinset hk) := by
  intro t₁ t₂ h; have ht₁ := t₁.isLt; have ht₂ := t₂.isLt
  have hmem₁ : t₁ ∈ oddCycleFinset hk t₂ := by
    rw [← h]; exact mem_oddCycleFinset.mpr ⟨⟨0, by omega⟩, by simp [Nat.mod_eq_of_lt ht₁]⟩
  obtain ⟨j₁, hj₁⟩ := mem_oddCycleFinset.mp hmem₁; have hj₁lt := j₁.isLt
  by_cases hj₁0 : j₁.val = 0
  · rw [hj₁0, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt ht₂] at hj₁; exact Fin.ext hj₁.symm
  · let y : Fin (2 * k - 1) :=
      ⟨(t₁.val + 2 * (k - 1 - j₁.val)) % (2 * k - 1), Nat.mod_lt _ (by omega)⟩
    have hy : y ∈ oddCycleFinset hk t₂ := by
      rw [← h]; exact mem_oddCycleFinset.mpr ⟨⟨k - 1 - j₁.val, by omega⟩, rfl⟩
    obtain ⟨j₂, hj₂⟩ := mem_oddCycleFinset.mp hy; have hj₂lt := j₂.isLt
    have h1 : ((t₂.val + 2 * j₁.val) % (2 * k - 1) + 2 * (k - 1 - j₁.val)) % (2 * k - 1) =
        (t₂.val + (2 * k - 2)) % (2 * k - 1) := by rw [Nat.mod_add_mod]; congr 1; omega
    have hmod : (t₂.val + 2 * j₂.val) % (2 * k - 1) =
        (t₂.val + (2 * k - 2)) % (2 * k - 1) := by rw [hj₂]; dsimp only [y]; rw [← hj₁, h1]
    rw [mod_eq_mod_iff_of_lt (by omega) (by omega)] at hmod; omega

private lemma oddCycleFinset_surjective {k : ℕ} (hk : 2 ≤ k)
    {A : Finset (Fin (2 * k - 1))}
    (hA : A ∈ Finset.cyclicallyStableFinsets (2 * k - 1) (k - 1)) :
    ∃ t : Fin (2 * k - 1), oddCycleFinset hk t = A := by
  rw [Finset.mem_cyclicallyStableFinsets] at hA
  let shift : Fin (2 * k - 1) → Fin (2 * k - 1) :=
    fun x ↦ ⟨(x.val + 1) % (2 * k - 1), Nat.mod_lt _ (by omega)⟩
  have hshift_inj : Function.Injective shift := by
    intro a b hab; have ha := a.isLt; have hb := b.isLt; have hval := Fin.mk.inj hab
    rw [mod_eq_mod_iff_of_lt (by omega) (by omega)] at hval; exact Fin.ext (by omega)
  have hadj_shift : ∀ x : Fin (2 * k - 1), (cycleGraph (2 * k - 1)).Adj x (shift x) :=
    fun x ↦ (cycleGraph_fin_adj_iff (by omega) x (shift x)).mpr (Or.inl rfl)
  have hdisj : Disjoint A (A.image shift) := by
    rw [Finset.disjoint_left]; intro y hyA hyim
    obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp hyim
    exact hA.2 hxA hyA ((cycleGraph (2 * k - 1)).ne_of_adj (hadj_shift x)) (hadj_shift x)
  have hcomp_card : (Finset.univ \ (A ∪ A.image shift)).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective A hshift_inj, hA.1]; omega
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcomp_card; have hult := u.isLt
  have hu_mem : u ∈ Finset.univ \ (A ∪ A.image shift) := hu ▸ Finset.mem_singleton_self u
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, not_or, true_and] at hu_mem
  have hmem_of_ne : ∀ z : Fin (2 * k - 1), z ≠ u → z ∉ A.image shift → z ∈ A := by
    intro z hzu hzim
    by_cases h : z ∈ A ∪ A.image shift
    · exact (Finset.mem_union.mp h).resolve_right hzim
    · have hz : z ∈ Finset.univ \ (A ∪ A.image shift) := by simp [h]
      rw [hu, Finset.mem_singleton] at hz; exact False.elim (hzu hz)
  let t : Fin (2 * k - 1) := shift u; have htlt := t.isLt
  have hstep : ∀ j : ℕ, j < k - 1 →
      (⟨(t.val + 2 * j) % (2 * k - 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k - 1)) ∈ A ∧
      (⟨(t.val + 2 * j + 1) % (2 * k - 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k - 1)) ∉ A := by
    intro j
    induction j with
    | zero =>
      intro _
      have hx0 : (⟨(t.val + 2 * 0) % (2 * k - 1), Nat.mod_lt _ (by omega)⟩ :
          Fin (2 * k - 1)) = t := by ext; simp [Nat.mod_eq_of_lt htlt]
      have htu : t ≠ u := by
        intro htu; have hval : (u.val + 1) % (2 * k - 1) = u.val % (2 * k - 1) :=
          (Fin.mk.inj htu).trans (Nat.mod_eq_of_lt hult).symm
        rw [mod_eq_mod_iff_of_lt (by omega) (by omega)] at hval; omega
      have htim : t ∉ A.image shift := by
        intro htim; obtain ⟨a, haA, ha⟩ := Finset.mem_image.mp htim
        exact hu_mem.1 (hshift_inj ha ▸ haA)
      have hx0A : (⟨(t.val + 2 * 0) % (2 * k - 1), Nat.mod_lt _ (by omega)⟩ :
          Fin (2 * k - 1)) ∈ A := by rw [hx0]; exact hmem_of_ne t htu htim
      refine ⟨hx0A, fun hy0A ↦ ?_⟩
      have hy0_eq : (⟨(t.val + 2 * 0 + 1) % (2 * k - 1), Nat.mod_lt _ (by omega)⟩ :
          Fin (2 * k - 1)) = shift ⟨(t.val + 2 * 0) % (2 * k - 1), Nat.mod_lt _ (by omega)⟩ := by
        ext; simp [shift]
      rw [hy0_eq] at hy0A
      exact hA.2 hx0A hy0A ((cycleGraph (2 * k - 1)).ne_of_adj (hadj_shift _)) (hadj_shift _)
    | succ j ih =>
      intro hj; obtain ⟨_, hyj⟩ := ih (by omega)
      let xj1 : Fin (2 * k - 1) := ⟨(t.val + 2 * (j + 1)) % (2 * k - 1), Nat.mod_lt _ (by omega)⟩
      let yj : Fin (2 * k - 1) := ⟨(t.val + 2 * j + 1) % (2 * k - 1), Nat.mod_lt _ (by omega)⟩
      have hxj1_eq : xj1 = shift yj := by
        apply Fin.ext
        change (t.val + 2 * (j + 1)) % (2 * k - 1) =
          ((t.val + 2 * j + 1) % (2 * k - 1) + 1) % (2 * k - 1)
        symm; rw [Nat.mod_add_mod]; congr 1
      have hxj1_ne_u : xj1 ≠ u := by
        intro heq; have hval : ((u.val + 1) % (2 * k - 1) + 2 * (j + 1)) % (2 * k - 1) =
            u.val % (2 * k - 1) := (Fin.mk.inj heq).trans (Nat.mod_eq_of_lt hult).symm
        rw [Nat.mod_add_mod, mod_eq_mod_iff_of_lt (by omega) (by omega)] at hval; omega
      have hxj1_nim : xj1 ∉ A.image shift := by
        intro him; obtain ⟨a, haA, ha⟩ := Finset.mem_image.mp him
        rw [hxj1_eq] at ha; exact hyj (show yj ∈ A from hshift_inj ha ▸ haA)
      have hxj1A : xj1 ∈ A := hmem_of_ne xj1 hxj1_ne_u hxj1_nim
      refine ⟨hxj1A, fun hyj1A ↦ ?_⟩
      have hyj1_eq : (⟨(t.val + 2 * (j + 1) + 1) % (2 * k - 1), Nat.mod_lt _ (by omega)⟩ :
          Fin (2 * k - 1)) = shift xj1 := by ext; simp [xj1, shift]
      rw [hyj1_eq] at hyj1A
      exact hA.2 hxj1A hyj1A ((cycleGraph (2 * k - 1)).ne_of_adj (hadj_shift xj1))
        (hadj_shift xj1)
  refine ⟨t, Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_⟩
  · obtain ⟨j, hj⟩ := mem_oddCycleFinset.mp hx
    exact (Fin.ext hj.symm :
      x = ⟨(t.val + 2 * j.val) % (2 * k - 1), Nat.mod_lt _ (by omega)⟩) ▸ (hstep j.val j.isLt).1
  · rw [hA.1, card_oddCycleFinset hk t]

/-- Canonical graph isomorphism between `SimpleGraph.cycleGraph (2 * k - 1)` and
`SimpleGraph.schrijverGraph (2 * k - 1) (k - 1)` for `2 ≤ k`, sending `t : Fin (2 * k - 1)` to
the cyclic arithmetic progression `{t, t + 2, ..., t + 2(k - 2)}`. -/
noncomputable def schrijverOddCycleIso {k : ℕ} (hk : 2 ≤ k) :
    cycleGraph (2 * k - 1) ≃g schrijverGraph (2 * k - 1) (k - 1) where
  toEquiv := Equiv.ofBijective
    (fun t ↦ ⟨oddCycleFinset hk t, mem_cyclicallyStableFinsets_oddCycleFinset hk t⟩)
    ⟨fun _ _ h ↦ oddCycleFinset_injective hk (Subtype.mk.inj h),
     fun A ↦ by obtain ⟨t, ht⟩ := oddCycleFinset_surjective hk A.2; exact ⟨t, Subtype.ext ht⟩⟩
  map_rel_iff' {t₁ t₂} := by
    rw [schrijverGraph_adj_iff_disjoint (by omega)]; exact disjoint_oddCycleFinset_iff hk t₁ t₂

/-- The underlying `Finset` of `schrijverOddCycleIso hk t` is `oddCycleFinset hk t`. -/
lemma schrijverOddCycleIso_apply_val {k : ℕ} (hk : 2 ≤ k) (t : Fin (2 * k - 1)) :
    (schrijverOddCycleIso hk t).1 = oddCycleFinset hk t := by rfl

end OddCycle

/-! ### 2. Special Sets and $2$-Coloring on `S(2k - 1, k - 1)` -/

section SpecialSetsAndColoring

/-- The special cyclically stable set $A_0 = \{1, 3, \dots, 2k - 3\} \subseteq \mathrm{Fin}(2k - 1)$
containing neither $0$ nor $2k - 2$. -/
@[expose] def schrijverSpecialOddSet (k : ℕ) : Finset (Fin (2 * k - 1)) :=
  (Finset.univ : Finset (Fin (k - 1))).image fun j ↦ ⟨2 * j.val + 1, by omega⟩

/-- The special cyclically stable set $A_1 = \{0, 2, \dots, 2k - 4\} \subseteq \mathrm{Fin}(2k - 1)$
disjoint from `schrijverSpecialOddSet k`. -/
@[expose] def schrijverSpecialEvenSet (k : ℕ) : Finset (Fin (2 * k - 1)) :=
  (Finset.univ : Finset (Fin (k - 1))).image fun j ↦ ⟨2 * j.val, by omega⟩

/-- The $2$-coloring $c \colon \mathcal{A} \to \mathrm{Bool}$ on vertices of
`SimpleGraph.schrijverGraph (2 * k - 1) (k - 1)`, assigning `true` iff `2k - 2 ∈ A`. -/
@[expose] def schrijverCycleColoring (k : ℕ)
    (A : Finset.cyclicallyStableFinsets (2 * k - 1) (k - 1)) : Bool :=
  decide (∃ x ∈ A.1, x.val = 2 * k - 2)

/-- Membership in `schrijverSpecialOddSet k` holds iff the element has odd value `2 * j + 1`
for some `j : Fin (k - 1)`. -/
@[simp] lemma mem_schrijverSpecialOddSet_iff {k : ℕ} {x : Fin (2 * k - 1)} :
    x ∈ schrijverSpecialOddSet k ↔ ∃ j : Fin (k - 1), 2 * j.val + 1 = x.val := by
  simp [schrijverSpecialOddSet, Fin.ext_iff]

/-- Membership in `schrijverSpecialEvenSet k` holds iff the element has even value `2 * j`
for some `j : Fin (k - 1)`. -/
@[simp] lemma mem_schrijverSpecialEvenSet_iff {k : ℕ} {x : Fin (2 * k - 1)} :
    x ∈ schrijverSpecialEvenSet k ↔ ∃ j : Fin (k - 1), 2 * j.val = x.val := by
  simp [schrijverSpecialEvenSet, Fin.ext_iff]

/-- Explicit `Bool` formula for `schrijverCycleColoring k A`. -/
lemma schrijverCycleColoring_eq_decide (k : ℕ)
    (A : Finset.cyclicallyStableFinsets (2 * k - 1) (k - 1)) :
    schrijverCycleColoring k A = decide (∃ x ∈ A.1, x.val = 2 * k - 2) := rfl

/-- `schrijverCycleColoring k A` is `true` iff `A` contains `2 * k - 2`. -/
@[simp] lemma schrijverCycleColoring_eq_true_iff {k : ℕ}
    {A : Finset.cyclicallyStableFinsets (2 * k - 1) (k - 1)} :
    schrijverCycleColoring k A = true ↔ ∃ x ∈ A.1, x.val = 2 * k - 2 := by
  simp [schrijverCycleColoring]

/-- `schrijverSpecialOddSet k` is the image of `1` under `schrijverOddCycleIso hk`. -/
lemma schrijverSpecialOddSet_eq_oddCycle {k : ℕ} (hk : 2 ≤ k) :
    schrijverSpecialOddSet k = (schrijverOddCycleIso hk ⟨1, by omega⟩).1 := by
  ext x; simp only [mem_schrijverSpecialOddSet_iff, schrijverOddCycleIso_apply_val,
    mem_oddCycleFinset]
  constructor
  · rintro ⟨j, hj⟩; have := j.isLt; exact ⟨j, by rw [Nat.mod_eq_of_lt (by omega)]; omega⟩
  · rintro ⟨j, hj⟩; have := j.isLt; rw [Nat.mod_eq_of_lt (by omega)] at hj; exact ⟨j, by omega⟩

/-- `schrijverSpecialEvenSet k` is the image of `0` under `schrijverOddCycleIso hk`. -/
lemma schrijverSpecialEvenSet_eq_oddCycle {k : ℕ} (hk : 2 ≤ k) :
    schrijverSpecialEvenSet k = (schrijverOddCycleIso hk ⟨0, by omega⟩).1 := by
  ext x; simp only [mem_schrijverSpecialEvenSet_iff, schrijverOddCycleIso_apply_val,
    mem_oddCycleFinset]
  constructor
  · rintro ⟨j, hj⟩; have := j.isLt; exact ⟨j, by rw [Nat.mod_eq_of_lt (by omega)]; omega⟩
  · rintro ⟨j, hj⟩; have := j.isLt; rw [Nat.mod_eq_of_lt (by omega)] at hj; exact ⟨j, by omega⟩

/-- The special sets `schrijverSpecialOddSet k` and `schrijverSpecialEvenSet k` are disjoint. -/
lemma disjoint_schrijverSpecialOddSet_evenSet (k : ℕ) :
    Disjoint (schrijverSpecialOddSet k) (schrijverSpecialEvenSet k) := by
  rw [Finset.disjoint_left]; intro x hx₁ hx₂
  rw [mem_schrijverSpecialOddSet_iff] at hx₁; rw [mem_schrijverSpecialEvenSet_iff] at hx₂; omega

/-- Along the shifted cycle vertex `(s + 1) mod (2k - 1)`, `schrijverCycleColoring` alternates
according to the parity of `s`. -/
lemma schrijverCycleColoring_oddCycle {k : ℕ} (hk : 2 ≤ k) (s : Fin (2 * k - 1)) :
    schrijverCycleColoring k (schrijverOddCycleIso hk ⟨(s.val + 1) % (2 * k - 1),
      Nat.mod_lt _ (by omega)⟩) = decide (s.val % 2 = 1) := by
  have hslt := s.isLt
  simp only [schrijverCycleColoring, schrijverOddCycleIso_apply_val, mem_oddCycleFinset,
    decide_eq_decide]
  constructor
  · rintro ⟨x, ⟨j, hj⟩, hx⟩; have hjlt := j.isLt
    rw [hx, Nat.mod_add_mod, ← Nat.mod_eq_of_lt (show 2 * k - 2 < 2 * k - 1 by omega),
      mod_eq_mod_iff_of_lt (by omega) (by omega)] at hj; omega
  · intro hs; have hsle : s.val ≤ 2 * k - 3 := by omega
    refine ⟨⟨2 * k - 2, by omega⟩, ⟨⟨(2 * k - 3 - s.val) / 2, by omega⟩, ?_⟩, rfl⟩
    dsimp only; rw [Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega)]; omega

end SpecialSetsAndColoring

end Papers.arxiv_2312_17130
