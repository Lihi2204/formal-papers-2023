module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Manoussakis, "Efficient maximal
   cliques enumeration in weakly closed graphs", arXiv:2303.02390,
   https://arxiv.org/abs/2303.02390. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02390.DoubleScanComplexity
public import Papers.arxiv_2303_02390.RefutationsCore

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Complexity Refutations and Non-Vacuity Witnesses (`arXiv:2303.02390`)

Unconditionally refutes the asymptotic complexity claims of Lemma 7's literal statement
(`main.tex:330`) and Theorem 9's charging identity (`main.tex:364`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), and establishes joint standing-hypothesis
non-vacuity:

- **Lemma 7 (`\label{lemsens}`, `main.tex:328-338`) literal bound**: `refute_lemma_lemsens_literal`
  on the weakly `(3t + 1)`-closed family `graphWeaklyClosedFamily`, showing no polynomial
  `C * (c + 1) ^ d` bounds `∑_{u ∈ A_0} β_u` (or `(doubleScanTimeM ...).time`) by
  `α_0 * poly(c) + poly(c) * n`.
- **Theorem 9 charging identity (`main.tex:364`)**:
  `refute_algosens_sum_alpha_identity` on the `3`-closed family `graphSumAlphaFamily r` (`r + 6`
  vertices, `α = 4`, `∑ α_i ≥ r`), refuting `α = ∑ α_i` and any `O(α)` bound.
- **Standing-hypothesis non-vacuity**: `nonvacuity_standing_hypotheses`.
-/

public section

namespace Papers.arxiv_2303_02390

/-! ### Refutation 5: Literal Lemma 7 Bound (`main.tex:330`) via Weakly `(3t + 1)`-Closed Family -/

section RefuteLemSensLiteral

/-- The weakly `(3t + 1)`-closed graph `G(k, t)` on `1 + k + 3 * t` vertices:
- vertex `0` is `v`,
- vertices `1 .. k` are an independent set `U` of size `k`,
- vertices `1 + k .. k + 3 * t` form the Moon–Moser complete `t`-partite graph `T(3t, t)`,
- `v` and every `u ∈ U` are adjacent to every vertex of the Moon–Moser block `M`. -/
@[expose] def graphWeaklyClosedFamily (k t : ℕ) : SimpleGraph (Fin (1 + k + 3 * t)) where
  Adj x y :=
    (x.val = 0 ∧ 1 + k ≤ y.val) ∨
    (y.val = 0 ∧ 1 + k ≤ x.val) ∨
    (1 ≤ x.val ∧ x.val < 1 + k ∧ 1 + k ≤ y.val) ∨
    (1 ≤ y.val ∧ y.val < 1 + k ∧ 1 + k ≤ x.val) ∨
    (1 + k ≤ x.val ∧ 1 + k ≤ y.val ∧ (x.val - (1 + k)) / 3 ≠ (y.val - (1 + k)) / 3)
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | h | h | h | ⟨h1, h2, h3⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1, h3.symm⟩)))⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, h2, h3⟩ | ⟨_, h2, h3⟩ | ⟨_, _, h3⟩
    · omega
    · omega
    · omega
    · omega
    · exact h3 rfl⟩

/-- Decidability of adjacency for `graphWeaklyClosedFamily`. -/
instance instDecidableRelWeaklyClosedFamily (k t : ℕ) :
    DecidableRel (graphWeaklyClosedFamily k t).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (
    (x.val = 0 ∧ 1 + k ≤ y.val) ∨
    (y.val = 0 ∧ 1 + k ≤ x.val) ∨
    (1 ≤ x.val ∧ x.val < 1 + k ∧ 1 + k ≤ y.val) ∨
    (1 ≤ y.val ∧ y.val < 1 + k ∧ 1 + k ≤ x.val) ∨
    (1 + k ≤ x.val ∧ 1 + k ≤ y.val ∧ (x.val - (1 + k)) / 3 ≠ (y.val - (1 + k)) / 3)))

/-- `graphWeaklyClosedFamily k t` is weakly `(3 * t + 1)`-closed under the identity ordering. -/
theorem isWeaklyCClosedOrdering_weaklyClosedFamily (k t : ℕ) :
    IsWeaklyCClosedOrdering (graphWeaklyClosedFamily k t) (3 * t + 1) (Equiv.refl _) := by
  rw [isWeaklyCClosedOrdering_iff_no_badPair]
  intro i x ⟨hne, hna, hcn⟩
  have hM_card : (Finset.univ.filter fun w : Fin (1 + k + 3 * t) ↦ 1 + k ≤ w.val).card = 3 * t := by
    let e : Fin (3 * t) ↪ Fin (1 + k + 3 * t) :=
      ⟨fun j ↦ ⟨1 + k + j.val, by omega⟩, by
        intro a b h
        simp only [Fin.mk.injEq] at h
        exact Fin.ext (by omega)⟩
    have he : ∀ j, e j = ⟨1 + k + j.val, by omega⟩ := fun _ ↦ rfl
    have heq : Finset.univ.filter (fun w : Fin (1 + k + 3 * t) ↦ 1 + k ≤ w.val) =
        Finset.univ.map e := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, he]
      constructor
      · intro hw
        exact ⟨⟨w.val - (1 + k), by omega⟩, Fin.ext (by dsimp only; omega)⟩
      · rintro ⟨j, rfl⟩
        dsimp only; omega
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hsub_M : Subtype.val '' (((graphWeaklyClosedFamily k t).induce
      (suffixSet (Equiv.refl _) i)).commonNeighbors
      ⟨i, mem_suffixSet_self _ i⟩ x) ⊆
      ((Finset.univ.filter fun w : Fin (1 + k + 3 * t) ↦ 1 + k ≤ w.val :
        Finset (Fin (1 + k + 3 * t))) : Set (Fin (1 + k + 3 * t))) := by
    rintro _ ⟨w, ⟨hw1, _⟩, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    have hi_le_w : i.val ≤ w.1.val := by
      have hw2 := (mem_suffixSet_iff (Equiv.refl _) i).mp w.2
      simpa using hw2
    have hw1' : (graphWeaklyClosedFamily k t).Adj i w.1 := hw1
    by_cases hiM : 1 + k ≤ i.val
    · omega
    · rcases hw1' with ⟨_, h⟩ | ⟨h0, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h1, _, _⟩
      · exact h
      · omega
      · exact h
      · omega
      · omega
  have hle : (((graphWeaklyClosedFamily k t).induce (suffixSet (Equiv.refl _) i)).commonNeighbors
      ⟨i, mem_suffixSet_self _ i⟩ x).encard ≤ ((3 * t : ℕ) : ℕ∞) := by
    calc _ = (Subtype.val '' _).encard := (Subtype.val_injective.encard_image _).symm
      _ ≤ _ := Set.encard_le_encard hsub_M
      _ = ((3 * t : ℕ) : ℕ∞) := by rw [Set.encard_coe_eq_coe_finsetCard, hM_card]
  have hle_nat : 3 * t + 1 ≤ 3 * t := Nat.cast_le.mp (le_trans hcn hle)
  omega

/-- At step `0` of `graphWeaklyClosedFamily k t` (`k ≥ 1`), `A_0 = {1, ..., k}`, every `u ∈ A_0`
has `N_H(u) = M`, and both `G[M]` and `G_{v_0}` have exactly `3 ^ t` maximal cliques. -/
private lemma weaklyClosedFamily_step0_counts {k t : ℕ} (hk : 1 ≤ k) :
    let G := graphWeaklyClosedFamily k t
    let σ := Equiv.refl (Fin (1 + k + 3 * t))
    let i0 : Fin (1 + k + 3 * t) := ⟨0, by omega⟩
    (stepNonNeighbors G σ i0).card = k ∧
    (stepUnionMaximalCliques G σ i0).card = 3 ^ t ∧
    (stepInducedMaximalCliques G σ i0).card = 3 ^ t ∧
    (∀ u ∈ stepNonNeighbors G σ i0, stepWedgeNeighbors G σ i0 u = stepVertexUnion G σ i0) ∧
    ∑ u ∈ stepNonNeighbors G σ i0, (wedgeMaximalCliques G σ i0 u).card = k * 3 ^ t := by
  intro G σ i0
  let M : Finset (Fin (1 + k + 3 * t)) := Finset.univ.filter fun w ↦ 1 + k ≤ w.val
  have hA_eq : stepNonNeighbors G σ i0 =
      Finset.univ.filter fun u : Fin (1 + k + 3 * t) ↦ 1 ≤ u.val ∧ u.val < 1 + k := by
    ext u
    rw [mem_stepNonNeighbors_iff]
    simp only [σ, Equiv.refl_symm, Equiv.refl_apply, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.lt_def, i0, G, graphWeaklyClosedFamily]
    constructor
    · rintro ⟨hpos, hna⟩
      refine ⟨hpos, ?_⟩
      by_contra hge
      push Not at hge
      exact hna (Or.inl hge)
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rintro (h | ⟨h, _⟩ | ⟨h, _, _⟩ | ⟨_, _, h⟩ | ⟨h, _, _⟩) <;> omega
  have hA_card : (stepNonNeighbors G σ i0).card = k := by
    rw [hA_eq]
    let e : Fin k ↪ Fin (1 + k + 3 * t) :=
      ⟨fun j ↦ ⟨1 + j.val, by omega⟩, by
        intro a b h
        simp only [Fin.mk.injEq] at h
        exact Fin.ext (by omega)⟩
    have he : ∀ j, e j = ⟨1 + j.val, by omega⟩ := fun _ ↦ rfl
    have heq : (Finset.univ.filter fun u : Fin (1 + k + 3 * t) ↦ 1 ≤ u.val ∧ u.val < 1 + k) =
        Finset.univ.map e := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, he]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨⟨u.val - 1, by omega⟩, Fin.ext (by dsimp only; omega)⟩
      · rintro ⟨j, rfl⟩
        dsimp only; omega
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hW_eq : ∀ u ∈ stepNonNeighbors G σ i0, stepWedgeNeighbors G σ i0 u = M := by
    intro u hu
    rw [hA_eq, Finset.mem_filter] at hu
    ext w
    rw [mem_stepWedgeNeighbors_iff]
    simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, mem_suffixSet_iff, σ,
      Equiv.refl_symm, Equiv.refl_apply, i0, Fin.le_def, Nat.zero_le, true_and, G,
      graphWeaklyClosedFamily]
    constructor
    · rintro ⟨h1, _⟩
      rcases h1 with h | ⟨h, _⟩ | ⟨h, _, _⟩ | ⟨_, _, h⟩ | ⟨h, _, _⟩ <;> omega
    · intro hw
      exact ⟨Or.inl hw, Or.inr (Or.inr (Or.inl ⟨hu.2.1, hu.2.2, hw⟩))⟩
  have hU_eq : stepVertexUnion G σ i0 = M := by
    have hu0 : (⟨1, by omega⟩ : Fin (1 + k + 3 * t)) ∈ stepNonNeighbors G σ i0 := by
      rw [hA_eq, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩
    ext w
    rw [mem_stepVertexUnion_iff]
    constructor
    · rintro ⟨u, hu, hw⟩
      rwa [hW_eq u hu] at hw
    · intro hw
      exact ⟨⟨1, by omega⟩, hu0, by rw [hW_eq _ hu0]; exact hw⟩
  let mkClique : (Fin t → Fin 3) → Finset (Fin (1 + k + 3 * t)) := fun f ↦
    Finset.univ.image fun a : Fin t ↦ ⟨1 + k + (3 * a.val + (f a).val), by omega⟩
  have hmk_inj : Function.Injective mkClique := by
    intro f₁ f₂ h
    funext a
    have hmem : (⟨1 + k + (3 * a.val + (f₁ a).val), by omega⟩ : Fin (1 + k + 3 * t)) ∈
        mkClique f₂ := by
      rw [← h]
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
    rcases Finset.mem_image.mp hmem with ⟨b, -, hb⟩
    have hval : 3 * b.val + (f₂ b).val = 3 * a.val + (f₁ a).val := by
      have := congrArg Fin.val hb; dsimp only at this; omega
    have hba : b.val = a.val := by omega
    have hbeqa : b = a := Fin.ext hba
    subst hbeqa
    exact Fin.ext (by omega)
  have hM_cliques : ∀ K : Finset (Fin (1 + k + 3 * t)),
      (K ⊆ M ∧ G.IsClique (K : Set _) ∧ ∀ w ∈ M, w ∉ K → ∃ y ∈ K, ¬ G.Adj w y) ↔
      ∃ f : Fin t → Fin 3, mkClique f = K := by
    intro K
    constructor
    · rintro ⟨hsub, hcl, hmax⟩
      have hex : ∀ a : Fin t, ∃ b : Fin 3,
          (⟨1 + k + (3 * a.val + b.val), by omega⟩ : Fin (1 + k + 3 * t)) ∈ K := by
        intro a
        by_contra hno
        push Not at hno
        let w : Fin (1 + k + 3 * t) := ⟨1 + k + (3 * a.val + 0), by omega⟩
        have hwM : w ∈ M := by simp [M, w]
        have hwK : w ∉ K := hno 0
        obtain ⟨y, hyK, hna⟩ := hmax w hwM hwK
        have hyM : 1 + k ≤ y.val := (Finset.mem_filter.mp (hsub hyK)).2
        have hblock : (w.val - (1 + k)) / 3 = (y.val - (1 + k)) / 3 := by
          by_contra hne
          exact hna (Or.inr (Or.inr (Or.inr (Or.inr ⟨by simp [w], hyM, hne⟩))))
        have hwa : (w.val - (1 + k)) / 3 = a.val := by simp [w]
        have hya : (y.val - (1 + k)) / 3 = a.val := by omega
        let b : Fin 3 := ⟨(y.val - (1 + k)) % 3, Nat.mod_lt _ (by decide)⟩
        have hy_eq : (⟨1 + k + (3 * a.val + b.val), by omega⟩ : Fin (1 + k + 3 * t)) = y := by
          apply Fin.ext
          dsimp only [b]
          omega
        exact hno b (hy_eq ▸ hyK)
      choose f hf using hex
      refine ⟨f, ?_⟩
      ext x
      constructor
      · intro hx
        rcases Finset.mem_image.mp hx with ⟨a, -, rfl⟩
        exact hf a
      · intro hxK
        have hxM : 1 + k ≤ x.val := (Finset.mem_filter.mp (hsub hxK)).2
        let a : Fin t := ⟨(x.val - (1 + k)) / 3, by omega⟩
        have hfa := hf a
        have hx_eq : x = ⟨1 + k + (3 * a.val + (f a).val), by omega⟩ := by
          by_contra hne
          have hadj := hcl hxK hfa hne
          rcases hadj with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, hdiv⟩
          · omega
          · dsimp only at h0; omega
          · omega
          · dsimp only at h2; omega
          · apply hdiv
            dsimp only [a]
            omega
        rw [hx_eq]
        exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
    · rintro ⟨f, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨a, -, rfl⟩
        simp [M]
      · intro x hx y hy hxy
        rcases Finset.mem_image.mp hx with ⟨a, -, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨b, -, rfl⟩
        have hab : a ≠ b := fun h ↦ hxy (by subst h; rfl)
        refine Or.inr (Or.inr (Or.inr (Or.inr ⟨by dsimp only; omega, by dsimp only; omega, ?_⟩)))
        intro hdiv
        apply hab
        apply Fin.ext
        dsimp only at hdiv
        have : (1 + k + (3 * a.val + (f a).val) - (1 + k)) / 3 = a.val := by omega
        have : (1 + k + (3 * b.val + (f b).val) - (1 + k)) / 3 = b.val := by omega
        omega
      · intro w hwM _
        have hw_ge : 1 + k ≤ w.val := (Finset.mem_filter.mp hwM).2
        let a : Fin t := ⟨(w.val - (1 + k)) / 3, by omega⟩
        refine ⟨⟨1 + k + (3 * a.val + (f a).val), by omega⟩,
          Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩, ?_⟩
        rintro (⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, hdiv⟩)
        · omega
        · dsimp only at h0; omega
        · omega
        · dsimp only at h2; omega
        · apply hdiv
          dsimp only [a]
          omega
  have hcard_img : (Finset.univ.image mkClique).card = 3 ^ t := by
    rw [Finset.card_image_of_injective _ hmk_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have hW_card : ∀ u ∈ stepNonNeighbors G σ i0, (wedgeMaximalCliques G σ i0 u).card = 3 ^ t := by
    intro u hu
    have heq : wedgeMaximalCliques G σ i0 u = Finset.univ.image mkClique := by
      ext K
      rw [mem_wedgeMaximalCliques_iff, hW_eq u hu, hM_cliques]
      simp
    rw [heq, hcard_img]
  have hInd_card : (stepInducedMaximalCliques G σ i0).card = 3 ^ t := by
    have heq : stepInducedMaximalCliques G σ i0 = Finset.univ.image mkClique := by
      ext K
      rw [mem_stepInducedMaximalCliques_iff, hU_eq, hM_cliques]
      simp
    rw [heq, hcard_img]
  have hUnion_eq_Ind : stepUnionGraph G σ i0 = stepInducedGraph G σ i0 := by
    ext x y
    constructor
    · exact fun h ↦ stepUnionGraph_le_stepInducedGraph _ _ _ h
    · intro h
      have hu0 : (⟨1, by omega⟩ : Fin (1 + k + 3 * t)) ∈ stepNonNeighbors G σ i0 := by
        rw [hA_eq, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩
      rw [stepUnionGraph_adj_iff]
      exact ⟨(stepInducedGraph_adj_iff ..).mp h, ⟨1, by omega⟩, hu0,
        by rw [hW_eq _ hu0, ← hU_eq]; exact x.2,
        by rw [hW_eq _ hu0, ← hU_eq]; exact y.2⟩
  have hUnion_card : (stepUnionMaximalCliques G σ i0).card = 3 ^ t := by
    rw [stepUnionMaximalCliques_eq_stepInducedMaximalCliques_of_eq hUnion_eq_Ind]
    exact hInd_card
  refine ⟨hA_card, hUnion_card, hInd_card, fun u hu ↦ (hW_eq u hu).trans hU_eq.symm, ?_⟩
  rw [Finset.sum_congr rfl hW_card, Finset.sum_const, smul_eq_mul, hA_card]

/-- Elementary exponential-vs-square bound: `m ^ 2 < 3 ^ m` for every `m : ℕ`. -/
private lemma sq_lt_three_pow (m : ℕ) : m ^ 2 < 3 ^ m := by
  induction m with
  | zero => decide
  | succ n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | k + 2 =>
      have h1 : (k + 2 + 1) ^ 2 ≤ 3 * (k + 2) ^ 2 := by
        have hdiff : (k + 2 + 1) ^ 2 + (2 * k ^ 2 + 6 * k + 3) = 3 * (k + 2) ^ 2 := by ring
        omega
      have h2 : 3 * (k + 2) ^ 2 < 3 * 3 ^ (k + 2) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      have h3 : 3 * 3 ^ (k + 2) = 3 ^ (k + 2 + 1) := by ring
      omega

/-- Exponential beats polynomial: for any `C d : ℕ`, there exists `t ≥ 2` with
`3 * C * (3 * t + 2) ^ d < 3 ^ t`. -/
private lemma exists_poly_lt_three_pow (C d : ℕ) :
    ∃ t : ℕ, 2 ≤ t ∧ 3 * C * (3 * t + 2) ^ d < 3 ^ t := by
  let s : ℕ := 3 * C + 5 * (d + 1) + 2
  refine ⟨(d + 1) * s, ?_, ?_⟩
  · have hs2 : 2 ≤ s := by dsimp only [s]; omega
    have hd1 : 1 ≤ d + 1 := Nat.succ_pos d
    calc 2 = 1 * 2 := by ring
      _ ≤ (d + 1) * s := Nat.mul_le_mul hd1 hs2
  · have hC_lt : 3 * C < 3 ^ s := by
      have h1 : 3 * C < s := by dsimp only [s]; omega
      have h2 : s ≤ s ^ 2 := by
        have : s * 1 ≤ s * s := Nat.mul_le_mul_left s (by dsimp only [s]; omega)
        simpa [pow_two] using this
      exact lt_of_lt_of_le h1 (le_trans h2 (le_of_lt (sq_lt_three_pow s)))
    have hbase_le : 3 * ((d + 1) * s) + 2 ≤ 3 ^ s := by
      have h1 : 3 * ((d + 1) * s) + 2 ≤ (5 * (d + 1)) * s := by
        have hs1 : 1 ≤ s := by dsimp only [s]; omega
        have hd1 : 1 ≤ d + 1 := Nat.succ_pos d
        have hmul : 2 ≤ 2 * ((d + 1) * s) := by
          have : 1 ≤ (d + 1) * s := Nat.mul_pos hd1 hs1
          omega
        linarith
      have h2 : (5 * (d + 1)) * s ≤ s * s := Nat.mul_le_mul_right s (by dsimp only [s]; omega)
      have h3 : s * s = s ^ 2 := by ring
      exact le_trans h1 (le_trans h2 (h3 ▸ le_of_lt (sq_lt_three_pow s)))
    have hpow : (3 * ((d + 1) * s) + 2) ^ d ≤ (3 ^ s) ^ d := Nat.pow_le_pow_left hbase_le d
    have hlt1 : 3 * C * (3 * ((d + 1) * s) + 2) ^ d ≤ 3 * C * (3 ^ s) ^ d :=
      Nat.mul_le_mul_left _ hpow
    have hlt2 : 3 * C * (3 ^ s) ^ d < 3 ^ s * (3 ^ s) ^ d :=
      Nat.mul_lt_mul_of_pos_right hC_lt (Nat.pow_pos (Nat.pow_pos (by decide)))
    have hpow_eq : 3 ^ s * (3 ^ s) ^ d = 3 ^ ((d + 1) * s) := by
      rw [← pow_succ', ← pow_mul, Nat.mul_comm]
    exact lt_of_le_of_lt hlt1 (hpow_eq ▸ hlt2)

/-- **Disproof of Lemma 7's literal statement (`main.tex:330`)**: for EVERY polynomial bound
`P(c) = C * (c + 1) ^ d`, there exist `n, c ≥ 1` and a weakly `c`-closed graph `G` on `Fin n`
such that at step `0`, both the total clique-processing count `∑_{u ∈ A_0} |M(G[N_H(u)])|` AND
the `doubleScanTimeM` running time strictly exceed `α_0 * P(c) + P(c) * n`. -/
theorem refute_lemma_lemsens_literal (C d : ℕ) :
    ∃ (n c : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (σ : Fin n ≃ Fin n)
      (i : Fin n) (us : List (Fin n)) (ord : Fin n ≃ Fin n),
      1 ≤ c ∧ IsWeaklyCClosedOrdering G c σ ∧
      IsValidSigmaC G σ i us ord ∧
      (stepInducedMaximalCliques G σ i).card = (stepUnionMaximalCliques G σ i).card ∧
      (stepUnionMaximalCliques G σ i).card * (C * (c + 1) ^ d) + C * (c + 1) ^ d * n <
        ∑ u ∈ stepNonNeighbors G σ i, (wedgeMaximalCliques G σ i u).card ∧
      (stepUnionMaximalCliques G σ i).card * (C * (c + 1) ^ d) + C * (c + 1) ^ d * n <
        (doubleScanTimeM G σ i us ord tsukiyamaEnumerator).time := by
  obtain ⟨t, ht2, hgt⟩ := exists_poly_lt_three_pow C d
  let k := 3 ^ t
  have hk1 : 1 ≤ k := Nat.one_le_pow t 3 (by decide)
  let n := 1 + k + 3 * t
  let c := 3 * t + 1
  let G := graphWeaklyClosedFamily k t
  let σ := Equiv.refl (Fin n)
  let i0 : Fin n := ⟨0, by omega⟩
  let us := (stepNonNeighbors G σ i0).toList
  have hcounts := weaklyClosedFamily_step0_counts (k := k) (t := t) hk1
  have hus_nd : us.Nodup := Finset.nodup_toList _
  have hus_eq : us.toFinset = stepNonNeighbors G σ i0 := by
    ext x
    simp [us]
  have hvalid : IsValidSigmaC G σ i0 us σ := by
    rw [isValidSigmaC_iff]
    refine ⟨hus_nd, hus_eq, fun x hx y hy hlt ↦ ?_⟩
    have hus_ne : us ≠ [] := by
      intro hnil
      have hcard0 : (stepNonNeighbors G σ i0).card = 0 := by
        rw [← hus_eq, hnil]; simp
      have hA : (stepNonNeighbors G σ i0).card = k := hcounts.1
      omega
    rcases List.exists_cons_of_ne_nil hus_ne with ⟨u0, tl, hu_eq⟩
    have hu0A : u0 ∈ stepNonNeighbors G σ i0 := by
      rw [← hus_eq, hu_eq]; simp
    have hx0 : x ∈ stepWedgeNeighbors G σ i0 u0 := (hcounts.2.2.2.1 u0 hu0A).symm ▸ hx
    have hy0 : y ∈ stepWedgeNeighbors G σ i0 u0 := (hcounts.2.2.2.1 u0 hu0A).symm ▸ hy
    rw [hu_eq] at hlt
    simp [List.findIdx_cons, hx0, hy0] at hlt
  have h3t_ge : 1 + 3 * t ≤ 3 ^ t := by
    clear hgt hk1 k n c G σ i0 us hcounts hus_nd hus_eq hvalid
    induction t, ht2 using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      have : 3 ^ (m + 1) = 3 * 3 ^ m := by ring
      omega
  have hn_le : n ≤ 2 * 3 ^ t := by
    dsimp only [n, k]
    omega
  have hstrict : (stepUnionMaximalCliques G σ i0).card * (C * (c + 1) ^ d) +
      C * (c + 1) ^ d * n <
      ∑ u ∈ stepNonNeighbors G σ i0, (wedgeMaximalCliques G σ i0 u).card := by
    rw [hcounts.2.1, hcounts.2.2.2.2]
    dsimp only [k, c]
    have h1 : 3 ^ t * (C * (3 * t + 1 + 1) ^ d) + C * (3 * t + 1 + 1) ^ d * n ≤
        3 ^ t * (3 * C * (3 * t + 2) ^ d) := by
      have heq : 3 * t + 1 + 1 = 3 * t + 2 := by omega
      rw [heq]
      calc 3 ^ t * (C * (3 * t + 2) ^ d) + C * (3 * t + 2) ^ d * n
          ≤ 3 ^ t * (C * (3 * t + 2) ^ d) + C * (3 * t + 2) ^ d * (2 * 3 ^ t) := by gcongr
        _ = 3 ^ t * (3 * C * (3 * t + 2) ^ d) := by ring
    have h2 : 3 ^ t * (3 * C * (3 * t + 2) ^ d) < 3 ^ t * 3 ^ t :=
      Nat.mul_lt_mul_of_pos_left hgt (Nat.pow_pos (by decide))
    exact lt_of_le_of_lt h1 h2
  have htime_ge := sum_beta_le_doubleScanTimeM_time G σ i0 us hus_nd hus_eq σ tsukiyamaEnumerator
  exact ⟨n, c, G, instDecidableRelWeaklyClosedFamily k t, σ, i0, us, σ, by omega,
    isWeaklyCClosedOrdering_weaklyClosedFamily k t, hvalid,
    hcounts.2.2.1.trans hcounts.2.1.symm, hstrict, lt_of_lt_of_le hstrict htime_ge⟩

end RefuteLemSensLiteral

/-! ### Refutation 6: Theorem 9 Charging Identity `α = ∑ α_i` (`main.tex:364`)
on a `3`-Closed Family -/

section RefuteSumAlphaIdentity

/-- The `3`-closed graph family `H_r` on `r + 6` vertices:
- vertices `0 .. r - 1` form a clique `K_r`,
- vertices `r, r + 1, r + 2` form a triangle `K_3`,
- every vertex `0 .. r - 1` is adjacent to `{r, r + 1, r + 2}`,
- `r + 3` is adjacent to `{r, r + 1}`, `r + 4` to `{r + 1, r + 2}`, `r + 5` to `{r, r + 2}`. -/
@[expose] def graphSumAlphaFamily (r : ℕ) : SimpleGraph (Fin (r + 6)) where
  Adj x y :=
    x ≠ y ∧ (
      (x.val < r + 3 ∧ y.val < r + 3) ∨
      (x.val = r + 3 ∧ (y.val = r ∨ y.val = r + 1)) ∨
      (y.val = r + 3 ∧ (x.val = r ∨ x.val = r + 1)) ∨
      (x.val = r + 4 ∧ (y.val = r + 1 ∨ y.val = r + 2)) ∨
      (y.val = r + 4 ∧ (x.val = r + 1 ∨ x.val = r + 2)) ∨
      (x.val = r + 5 ∧ (y.val = r ∨ y.val = r + 2)) ∨
      (y.val = r + 5 ∧ (x.val = r ∨ x.val = r + 2)))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by
    rcases h.2 with h | h | h | h | h | h | h
    · exact Or.inl ⟨h.2, h.1⟩
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidability of adjacency for `graphSumAlphaFamily`. -/
instance instDecidableRelSumAlphaFamily (r : ℕ) : DecidableRel (graphSumAlphaFamily r).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (
    x ≠ y ∧ (
      (x.val < r + 3 ∧ y.val < r + 3) ∨
      (x.val = r + 3 ∧ (y.val = r ∨ y.val = r + 1)) ∨
      (y.val = r + 3 ∧ (x.val = r ∨ x.val = r + 1)) ∨
      (x.val = r + 4 ∧ (y.val = r + 1 ∨ y.val = r + 2)) ∨
      (y.val = r + 4 ∧ (x.val = r + 1 ∨ x.val = r + 2)) ∨
      (x.val = r + 5 ∧ (y.val = r ∨ y.val = r + 2)) ∨
      (y.val = r + 5 ∧ (x.val = r ∨ x.val = r + 2)))))

/-- Every `graphSumAlphaFamily r` is `3`-closed. -/
theorem isCClosed_graphSumAlphaFamily (r : ℕ) : IsCClosed (graphSumAlphaFamily r) 3 := by
  rw [isCClosed_iff_commonNeighborCount]
  intro u v hne hcnt
  by_contra hna
  have hdeg2 : ∀ z : Fin (r + 6), r + 3 ≤ z.val → (graphSumAlphaFamily r).degree z ≤ 2 := by
    intro z hz
    have hsub : (graphSumAlphaFamily r).neighborFinset z ⊆
        if z.val = r + 3 then {⟨r, by omega⟩, ⟨r + 1, by omega⟩}
        else if z.val = r + 4 then {⟨r + 1, by omega⟩, ⟨r + 2, by omega⟩}
        else {⟨r, by omega⟩, ⟨r + 2, by omega⟩} := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      have hz_cases : z.val = r + 3 ∨ z.val = r + 4 ∨ z.val = r + 5 := by omega
      rcases hz_cases with h3 | h4 | h5
      · simp only [h3, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
        rcases hw.2 with ⟨h, _⟩ | ⟨_, hw1 | hw2⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · omega
        · exact Or.inl (Fin.ext hw1)
        · exact Or.inr (Fin.ext hw2)
        · omega
        · omega
        · omega
        · omega
        · omega
      · simp only [h4, show r + 4 ≠ r + 3 by omega, ↓reduceIte, Finset.mem_insert,
          Finset.mem_singleton]
        rcases hw.2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hw1 | hw2⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · omega
        · omega
        · omega
        · exact Or.inl (Fin.ext hw1)
        · exact Or.inr (Fin.ext hw2)
        · omega
        · omega
        · omega
      · simp only [h5, show r + 5 ≠ r + 3 by omega, show r + 5 ≠ r + 4 by omega, ↓reduceIte,
          Finset.mem_insert, Finset.mem_singleton]
        rcases hw.2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hw1 | hw2⟩ | ⟨h, _⟩
        · omega
        · omega
        · omega
        · omega
        · omega
        · exact Or.inl (Fin.ext hw1)
        · exact Or.inr (Fin.ext hw2)
        · omega
    calc (graphSumAlphaFamily r).degree z
        = ((graphSumAlphaFamily r).neighborFinset z).card :=
          (SimpleGraph.card_neighborFinset_eq_degree (G := graphSumAlphaFamily r) (v := z)).symm
      _ ≤ _ := Finset.card_le_card hsub
      _ ≤ 2 := by split_ifs <;> exact Finset.card_le_two
  by_cases hu : r + 3 ≤ u.val
  · have h1 := SimpleGraph.commonNeighborCount_le_degree_left (graphSumAlphaFamily r) u v
    have h2 := hdeg2 u hu
    omega
  · by_cases hv : r + 3 ≤ v.val
    · have h1 := SimpleGraph.commonNeighborCount_le_degree_right (graphSumAlphaFamily r) u v
      have h2 := hdeg2 v hv
      omega
    · exact hna ⟨hne, Or.inl ⟨by omega, by omega⟩⟩

/-- `graphSumAlphaFamily r` has exactly `4` maximal cliques (for every `r : ℕ`). -/
theorem card_maximalCliquesFinset_graphSumAlphaFamily (r : ℕ) :
    (graphSumAlphaFamily r).maximalCliquesFinset.card = 4 := by
  let G := graphSumAlphaFamily r
  let C0 : Finset (Fin (r + 6)) := Finset.univ.filter fun x ↦ x.val < r + 3
  let C1 : Finset (Fin (r + 6)) := {⟨r, by omega⟩, ⟨r + 1, by omega⟩, ⟨r + 3, by omega⟩}
  let C2 : Finset (Fin (r + 6)) := {⟨r + 1, by omega⟩, ⟨r + 2, by omega⟩, ⟨r + 4, by omega⟩}
  let C3 : Finset (Fin (r + 6)) := {⟨r, by omega⟩, ⟨r + 2, by omega⟩, ⟨r + 5, by omega⟩}
  have heq : G.maximalCliquesFinset = {C0, C1, C2, C3} := by
    ext K
    rw [SimpleGraph.mem_maximalCliquesFinset_iff,
      SimpleGraph.maximal_isClique_iff_forall_notMem_exists_not_adj]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hcl, hmax⟩
      by_cases h3 : (⟨r + 3, by omega⟩ : Fin (r + 6)) ∈ K
      · right; left
        have hsub : K ⊆ C1 := by
          intro x hx
          by_cases hxeq : x = ⟨r + 3, by omega⟩
          · subst hxeq; simp [C1]
          · have hadj := hcl h3 hx (Ne.symm hxeq)
            simp only [C1, Finset.mem_insert, Finset.mem_singleton]
            dsimp only [G, graphSumAlphaFamily] at hadj
            rcases hadj.2 with ⟨_, _⟩ | ⟨_, h | h⟩ | ⟨_, _ | _⟩ | ⟨_, _⟩ | ⟨_, _ | _⟩ |
              ⟨_, _⟩ | ⟨_, _ | _⟩
            · omega
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Or.inl (Fin.ext h))
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
        refine Finset.Subset.antisymm hsub ?_
        intro x hx
        by_contra hxK
        obtain ⟨y, hyK, hna⟩ := hmax x hxK
        have hy1 := hsub hyK
        simp only [C1, Finset.mem_insert, Finset.mem_singleton] at hx hy1
        have hne : x ≠ y := fun h ↦ hxK (h ▸ hyK)
        rcases hx with rfl | rfl | rfl <;> rcases hy1 with rfl | rfl | rfl
        · exact hne rfl
        · exact hna ⟨hne, Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
        · exact hna ⟨hne, Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))⟩
        · exact hna ⟨hne, Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
        · exact hne rfl
        · exact hna ⟨hne, Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))⟩
        · exact hna ⟨hne, Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)⟩
        · exact hna ⟨hne, Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)⟩
        · exact hne rfl
      · by_cases h4 : (⟨r + 4, by omega⟩ : Fin (r + 6)) ∈ K
        · right; right; left
          have hsub : K ⊆ C2 := by
            intro x hx
            by_cases hxeq : x = ⟨r + 4, by omega⟩
            · subst hxeq; simp [C2]
            · have hadj := hcl h4 hx (Ne.symm hxeq)
              simp only [C2, Finset.mem_insert, Finset.mem_singleton]
              dsimp only [G, graphSumAlphaFamily] at hadj
              rcases hadj.2 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _ | _⟩ | ⟨_, h | h⟩ | ⟨_, _ | _⟩ |
                ⟨_, _⟩ | ⟨_, _ | _⟩
              · omega
              · omega
              · omega
              · omega
              · exact Or.inl (Fin.ext h)
              · exact Or.inr (Or.inl (Fin.ext h))
              · omega
              · omega
              · omega
              · omega
              · omega
          refine Finset.Subset.antisymm hsub ?_
          intro x hx
          by_contra hxK
          obtain ⟨y, hyK, hna⟩ := hmax x hxK
          have hy2 := hsub hyK
          simp only [C2, Finset.mem_insert, Finset.mem_singleton] at hx hy2
          have hne : x ≠ y := fun h ↦ hxK (h ▸ hyK)
          rcases hx with rfl | rfl | rfl <;> rcases hy2 with rfl | rfl | rfl
          · exact hne rfl
          · exact hna ⟨hne, Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
          · exact hna ⟨hne, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))))⟩
          · exact hna ⟨hne, Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
          · exact hne rfl
          · exact hna ⟨hne, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))))⟩
          · exact hna ⟨hne, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)))⟩
          · exact hna ⟨hne, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)))⟩
          · exact hne rfl
        · by_cases h5 : (⟨r + 5, by omega⟩ : Fin (r + 6)) ∈ K
          · right; right; right
            have hsub : K ⊆ C3 := by
              intro x hx
              by_cases hxeq : x = ⟨r + 5, by omega⟩
              · subst hxeq; simp [C3]
              · have hadj := hcl h5 hx (Ne.symm hxeq)
                simp only [C3, Finset.mem_insert, Finset.mem_singleton]
                dsimp only [G, graphSumAlphaFamily] at hadj
                rcases hadj.2 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _ | _⟩ | ⟨_, _⟩ | ⟨_, _ | _⟩ |
                  ⟨_, h | h⟩ | ⟨_, _ | _⟩
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · exact Or.inl (Fin.ext h)
                · exact Or.inr (Or.inl (Fin.ext h))
                · omega
                · omega
            refine Finset.Subset.antisymm hsub ?_
            intro x hx
            by_contra hxK
            obtain ⟨y, hyK, hna⟩ := hmax x hxK
            have hy3 := hsub hyK
            simp only [C3, Finset.mem_insert, Finset.mem_singleton] at hx hy3
            have hne : x ≠ y := fun h ↦ hxK (h ▸ hyK)
            rcases hx with rfl | rfl | rfl <;> rcases hy3 with rfl | rfl | rfl
            · exact hne rfl
            · exact hna ⟨hne, Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
            · exact hna ⟨hne, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)))))⟩
            · exact hna ⟨hne, Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
            · exact hne rfl
            · exact hna ⟨hne, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩)))))⟩
            · exact hna ⟨hne, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)))))⟩
            · exact hna ⟨hne, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)))))⟩
            · exact hne rfl
          · left
            have hsub : K ⊆ C0 := by
              intro x hx
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              by_contra hge
              have hx_cases : x.val = r + 3 ∨ x.val = r + 4 ∨ x.val = r + 5 := by omega
              rcases hx_cases with h | h | h
              · have heq : x = ⟨r + 3, by omega⟩ := Fin.ext h; exact h3 (heq ▸ hx)
              · have heq : x = ⟨r + 4, by omega⟩ := Fin.ext h; exact h4 (heq ▸ hx)
              · have heq : x = ⟨r + 5, by omega⟩ := Fin.ext h; exact h5 (heq ▸ hx)
            refine Finset.Subset.antisymm hsub ?_
            intro x hx
            by_contra hxK
            obtain ⟨y, hyK, hna⟩ := hmax x hxK
            have hxlt := (Finset.mem_filter.mp hx).2
            have hylt := (Finset.mem_filter.mp (hsub hyK)).2
            exact hna ⟨fun h ↦ hxK (h ▸ hyK), Or.inl ⟨hxlt, hylt⟩⟩
    · rintro (rfl | rfl | rfl | rfl)
      · refine ⟨fun x hx y hy hxy ↦ ⟨hxy, Or.inl ⟨(Finset.mem_filter.mp hx).2,
            (Finset.mem_filter.mp hy).2⟩⟩, fun w hw ↦ ?_⟩
        have hwge : r + 3 ≤ w.val := by
          by_contra hlt; exact hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
        have hwc : w.val = r + 3 ∨ w.val = r + 4 ∨ w.val = r + 5 := by omega
        rcases hwc with h3 | h4 | h5
        · refine ⟨⟨r + 2, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, ?_⟩
          rintro ⟨_, h⟩
          rcases h with ⟨h, _⟩ | ⟨_, h | h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
            (try dsimp only at h) <;> omega
        · refine ⟨⟨r, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, ?_⟩
          rintro ⟨_, h⟩
          rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h | h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
            (try dsimp only at h) <;> omega
        · refine ⟨⟨r + 1, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, ?_⟩
          rintro ⟨_, h⟩
          rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h | h⟩ | ⟨h, _⟩ <;>
            (try dsimp only at h) <;> omega
      · refine ⟨?_, fun w hw ↦ ?_⟩
        · intro x hx y hy hxy
          simp only [C1, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
          · exact absurd rfl hxy
          · exact ⟨hxy, Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
          · exact ⟨hxy, Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))⟩
          · exact ⟨hxy, Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
          · exact absurd rfl hxy
          · exact ⟨hxy, Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))⟩
          · exact ⟨hxy, Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)⟩
          · exact ⟨hxy, Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)⟩
          · exact absurd rfl hxy
        · refine ⟨⟨r + 3, by omega⟩, by simp [C1], ?_⟩
          rintro ⟨_, h⟩
          have hw_ne : w.val ≠ r ∧ w.val ≠ r + 1 ∧ w.val ≠ r + 3 := by
            refine ⟨fun h1 ↦ hw (by
                have heq : w = ⟨r, by omega⟩ := Fin.ext h1; rw [heq]; simp [C1]),
              fun h1 ↦ hw (by
                have heq : w = ⟨r + 1, by omega⟩ := Fin.ext h1; rw [heq]; simp [C1]),
              fun h1 ↦ hw (by
                have heq : w = ⟨r + 3, by omega⟩ := Fin.ext h1; rw [heq]; simp [C1])⟩
          dsimp only [G, graphSumAlphaFamily] at h
          rcases h with ⟨_, _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ |
            ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;> omega
      · refine ⟨?_, fun w hw ↦ ?_⟩
        · intro x hx y hy hxy
          simp only [C2, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
          · exact absurd rfl hxy
          · exact ⟨hxy, Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
          · exact ⟨hxy, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))))⟩
          · exact ⟨hxy, Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
          · exact absurd rfl hxy
          · exact ⟨hxy, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))))⟩
          · exact ⟨hxy, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)))⟩
          · exact ⟨hxy, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)))⟩
          · exact absurd rfl hxy
        · refine ⟨⟨r + 4, by omega⟩, by simp [C2], ?_⟩
          rintro ⟨_, h⟩
          have hw_ne : w.val ≠ r + 1 ∧ w.val ≠ r + 2 ∧ w.val ≠ r + 4 := by
            refine ⟨fun h1 ↦ hw (by
                have heq : w = ⟨r + 1, by omega⟩ := Fin.ext h1; rw [heq]; simp [C2]),
              fun h1 ↦ hw (by
                have heq : w = ⟨r + 2, by omega⟩ := Fin.ext h1; rw [heq]; simp [C2]),
              fun h1 ↦ hw (by
                have heq : w = ⟨r + 4, by omega⟩ := Fin.ext h1; rw [heq]; simp [C2])⟩
          dsimp only [G, graphSumAlphaFamily] at h
          rcases h with ⟨_, _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ |
            ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;> omega
      · refine ⟨?_, fun w hw ↦ ?_⟩
        · intro x hx y hy hxy
          simp only [C3, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
          · exact absurd rfl hxy
          · exact ⟨hxy, Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
          · exact ⟨hxy, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)))))⟩
          · exact ⟨hxy, Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
          · exact absurd rfl hxy
          · exact ⟨hxy, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩)))))⟩
          · exact ⟨hxy, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)))))⟩
          · exact ⟨hxy, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)))))⟩
          · exact absurd rfl hxy
        · refine ⟨⟨r + 5, by omega⟩, by simp [C3], ?_⟩
          rintro ⟨_, h⟩
          have hw_ne : w.val ≠ r ∧ w.val ≠ r + 2 ∧ w.val ≠ r + 5 := by
            refine ⟨fun h1 ↦ hw (by
                have heq : w = ⟨r, by omega⟩ := Fin.ext h1; rw [heq]; simp [C3]),
              fun h1 ↦ hw (by
                have heq : w = ⟨r + 2, by omega⟩ := Fin.ext h1; rw [heq]; simp [C3]),
              fun h1 ↦ hw (by
                have heq : w = ⟨r + 5, by omega⟩ := Fin.ext h1; rw [heq]; simp [C3])⟩
          dsimp only [G, graphSumAlphaFamily] at h
          rcases h with ⟨_, _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ |
            ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;> omega
  rw [heq]
  have h01 : C0 ≠ C1 := fun h ↦ by
    have : (⟨r + 3, by omega⟩ : Fin (r + 6)) ∈ C0 := h ▸ by simp [C1]
    simp [C0] at this
  have h02 : C0 ≠ C2 := fun h ↦ by
    have : (⟨r + 4, by omega⟩ : Fin (r + 6)) ∈ C0 := h ▸ by simp [C2]
    simp [C0] at this
  have h03 : C0 ≠ C3 := fun h ↦ by
    have : (⟨r + 5, by omega⟩ : Fin (r + 6)) ∈ C0 := h ▸ by simp [C3]
    simp [C0] at this
  have h12 : C1 ≠ C2 := fun h ↦ by
    have : (⟨r + 3, by omega⟩ : Fin (r + 6)) ∈ C2 := h ▸ by simp [C1]
    simp only [C2, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at this
    omega
  have h13 : C1 ≠ C3 := fun h ↦ by
    have : (⟨r + 3, by omega⟩ : Fin (r + 6)) ∈ C3 := h ▸ by simp [C1]
    simp only [C3, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at this
    omega
  have h23 : C2 ≠ C3 := fun h ↦ by
    have : (⟨r + 4, by omega⟩ : Fin (r + 6)) ∈ C3 := h ▸ by simp [C2]
    simp only [C3, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at this
    omega
  rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
    Finset.card_insert_of_notMem (by simp [h12, h13]),
    Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]

/-- **Disproof of Theorem 9's charging identity (`main.tex:364`)**: for EVERY constant `M : ℕ`,
there exists a `3`-closed graph `G` (`graphSumAlphaFamily (4 * M + 1)`) with `α = 4` maximal
cliques whose per-step maximal clique counts satisfy `M * α < ∑_i α_i` (under both
`stepUnionGraph` and `stepInducedGraph`). -/
theorem refute_algosens_sum_alpha_identity (M : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (σ : Fin n ≃ Fin n),
      IsCClosed G 3 ∧
      IsWeaklyCClosedOrdering G 3 σ ∧
      G.maximalCliquesFinset.card = 4 ∧
      M * G.maximalCliquesFinset.card <
        ∑ i : Fin n, (stepUnionMaximalCliques G σ i).card ∧
      M * G.maximalCliquesFinset.card <
        ∑ i : Fin n, (stepInducedMaximalCliques G σ i).card := by
  let r := 4 * M + 1
  let G := graphSumAlphaFamily r
  let σ := Equiv.refl (Fin (r + 6))
  have hsum_ge : r = ∑ i : Fin (r + 6), (if i.val < r then 1 else 0) := by
    let S : Finset (Fin (r + 6)) := Finset.univ.filter fun i : Fin (r + 6) ↦ i.val < r
    have hScard : S.card = r := by
      let e : Fin r ↪ Fin (r + 6) :=
        ⟨fun j ↦ ⟨j.val, by omega⟩, by
          intro a b h
          simp only [Fin.mk.injEq] at h
          exact Fin.ext h⟩
      have he : ∀ j, e j = ⟨j.val, by omega⟩ := fun _ ↦ rfl
      have hSe : S = Finset.univ.map e := by
        ext i
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, he]
        constructor
        · intro h; exact ⟨⟨i.val, h⟩, rfl⟩
        · rintro ⟨j, rfl⟩; exact j.isLt
      rw [hSe, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    calc r = S.card := hScard.symm
      _ = ∑ _i ∈ S, 1 := by simp
      _ = ∑ i : Fin (r + 6), if i.val < r then 1 else 0 := by rw [Finset.sum_filter]
  have hcard4 := card_maximalCliquesFinset_graphSumAlphaFamily r
  refine ⟨r + 6, G, instDecidableRelSumAlphaFamily r, σ,
    isCClosed_graphSumAlphaFamily r, (isCClosed_graphSumAlphaFamily r).isWeaklyCClosedOrdering σ,
    hcard4, ?_, ?_⟩
  · rw [hcard4]
    have hle_sum : ∑ i : Fin (r + 6), (if i.val < r then 1 else 0) ≤
        ∑ i : Fin (r + 6), (stepUnionMaximalCliques G σ i).card :=
      Finset.sum_le_sum fun i _ ↦ by
        split_ifs
        · exact one_le_card_stepUnionMaximalCliques G σ i
        · exact Nat.zero_le _
    omega
  · rw [hcard4]
    have hle_sum : ∑ i : Fin (r + 6), (if i.val < r then 1 else 0) ≤
        ∑ i : Fin (r + 6), (stepInducedMaximalCliques G σ i).card :=
      Finset.sum_le_sum fun i _ ↦ by
        split_ifs
        · exact one_le_card_stepInducedMaximalCliques G σ i
        · exact Nat.zero_le _
    omega

end RefuteSumAlphaIdentity

/-! ### Standing-Hypothesis Non-Vacuity Witness -/

section NonVacuity

/-- Unconditional standing-hypothesis non-vacuity witness: demonstrates that all standing
hypotheses (`1 ≤ c`, `IsCClosed`, `IsWeaklyCClosed`, `IsWeaklyCClosedOrdering`, `IsValidSigmaC`,
nonempty `stepNonNeighbors`, nonempty `stepVertexUnion`, and nontrivial maximal cliques) are
jointly inhabited on genuine non-degenerate graphs (`graphG8`, `graphGPref`, and
`graphWeaklyClosedFamily 2 1`). -/
theorem nonvacuity_standing_hypotheses :
    (1 ≤ 4 ∧ IsCClosed graphG8 4 ∧ IsWeaklyCClosed graphG8 4 ∧
      IsWeaklyCClosedOrdering graphG8 4 (Equiv.refl (Fin 8)) ∧
      (stepNonNeighbors graphG8 (Equiv.refl (Fin 8)) 0).Nonempty ∧
      (stepVertexUnion graphG8 (Equiv.refl (Fin 8)) 0).Nonempty ∧
      (2 ≤ graphG8.maximalCliquesFinset.card)) ∧
    (IsCClosed graphGPref 4 ∧
      IsValidSigmaC graphGPref (Equiv.refl (Fin 8)) 0 [4, 5, 6, 7] (Equiv.refl (Fin 8))) ∧
    (1 ≤ 4 ∧ IsWeaklyCClosedOrdering (graphWeaklyClosedFamily 2 1) 4 (Equiv.refl (Fin 6)) ∧
      IsWeaklyCClosed (graphWeaklyClosedFamily 2 1) 4) := by
  have hmc8 : 2 ≤ graphG8.maximalCliquesFinset.card := by
    have h1 : ({0, 1, 2, 3} : Finset (Fin 8)) ∈ graphG8.maximalCliquesFinset := by
      rw [SimpleGraph.mem_maximalCliquesFinset_iff,
        SimpleGraph.maximal_isClique_iff_forall_notMem_exists_not_adj]
      decide
    have h2 : ({1, 2, 3, 7} : Finset (Fin 8)) ∈ graphG8.maximalCliquesFinset := by
      rw [SimpleGraph.mem_maximalCliquesFinset_iff,
        SimpleGraph.maximal_isClique_iff_forall_notMem_exists_not_adj]
      decide
    have hsub : ({({0, 1, 2, 3} : Finset (Fin 8)), {1, 2, 3, 7}} : Finset (Finset (Fin 8))) ⊆
        graphG8.maximalCliquesFinset := by
      intro C hC
      simp only [Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl <;> assumption
    have hcard2 : ({({0, 1, 2, 3} : Finset (Fin 8)), {1, 2, 3, 7}} : Finset (Finset (Fin 8))).card =
        2 := by decide
    exact hcard2 ▸ Finset.card_le_card hsub
  have hA8 : (stepNonNeighbors graphG8 (Equiv.refl (Fin 8)) 0).Nonempty :=
    ⟨4, (mem_stepNonNeighbors_iff ..).mpr (by decide)⟩
  have hU8 : (stepVertexUnion graphG8 (Equiv.refl (Fin 8)) 0).Nonempty :=
    ⟨1, (mem_stepVertexUnion_iff ..).mpr
      ⟨4, (mem_stepNonNeighbors_iff ..).mpr (by decide),
        (mem_stepWedgeNeighbors_iff ..).mpr
          ⟨by simp [mem_suffixSet_iff], by decide, by decide⟩⟩⟩
  refine ⟨⟨by decide, isCClosed_graphG8, isCClosed_graphG8.isWeaklyCClosed,
      isCClosed_graphG8.isWeaklyCClosedOrdering _, hA8, hU8, hmc8⟩,
    ⟨isCClosed_graphGPref, refute_cor_proof_prefix_claim.2.1⟩,
    ⟨by decide, isWeaklyCClosedOrdering_weaklyClosedFamily 2 1,
      isWeaklyCClosed_iff_exists_ordering.mpr
        ⟨6, Equiv.refl (Fin 6), isWeaklyCClosedOrdering_weaklyClosedFamily 2 1⟩⟩⟩

end NonVacuity

end Papers.arxiv_2303_02390
