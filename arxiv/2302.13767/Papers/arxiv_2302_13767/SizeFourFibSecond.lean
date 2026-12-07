module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yujie Du, Philip B. Zhang, "Enumerations of
   some pattern-avoiding Fishburn permutations", arXiv:2302.13767,
   https://arxiv.org/abs/2302.13767v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13767.SizeFourFibFirst

/-!
# Fibonacci Enumerations of `F_n(321, 1423, 4123)` and `F_n(321, 3124, 4123)`

Subsections 3.6 and 3.7 from Yujie Du and Philip B. Zhang, *On enumeration of pattern-avoiding
Fishburn permutations* (`arXiv:2302.13767v3`, staged in
`Fishburn.tex`), proved under standard Lean axioms:

- **Subsection 3.6 (`F_n(321, 1423, 4123)`)**:
  `|F_n^{(1)}(321, 1423, 4123)| = F_{n-1}` (`Nat.fib n`, `prop_1423_4123_1`) and
  `|F_n^{(2)}(321, 1423, 4123)| = F_n - 1` (`Nat.fib (n + 1) - 1`, `prop_1423_4123_2`) for
  `4 ≤ n`, giving `|F_n(321, 1423, 4123)| = F_{n+1} - 1` (`Nat.fib (n + 2) - 1`, `thm_1423_4123`)
  for `1 ≤ n`.
- **Subsection 3.7 (`F_n(321, 3124, 4123)`)**:
  `|F_n^{(2)}(321, 3124, 4123)| = F_{n-1}` (`Nat.fib n`, `prop_3124_4123_2`) for `4 ≤ n`, and
  `|F_n(321, 3124, 4123)| = F_{n+1} - 1` (`Nat.fib (n + 2) - 1`, `thm_3124_4123`) for `1 ≤ n`.

## Main declarations

- `Papers.arxiv_2302_13767.prop_1423_4123_1`:
  `|F_n^{(1)}(321, 1423, 4123)| = Nat.fib n` for `4 ≤ n`.
- `Papers.arxiv_2302_13767.prop_1423_4123_2`:
  `|F_n^{(2)}(321, 1423, 4123)| = Nat.fib (n + 1) - 1` for `4 ≤ n`.
- `Papers.arxiv_2302_13767.thm_1423_4123`:
  `|F_n(321, 1423, 4123)| = Nat.fib (n + 2) - 1` for `1 ≤ n`.
- `Papers.arxiv_2302_13767.card_fishburnAvoidingPos1_perm3124_perm4123`:
  `|F_n^{(1)}(321, 3124, 4123)| = Nat.fib (n + 1) - 1` for `2 ≤ n`.
- `Papers.arxiv_2302_13767.prop_3124_4123_2`:
  `|F_n^{(2)}(321, 3124, 4123)| = Nat.fib n` for `4 ≤ n`.
- `Papers.arxiv_2302_13767.thm_3124_4123`:
  `|F_n(321, 3124, 4123)| = Nat.fib (n + 2) - 1` for `1 ≤ n`.
- `Papers.arxiv_2302_13767.fib_second_witnesses`: concrete evaluation and sharpness witnesses on
  `Fin 3`, `Fin 4`, and `Fin 5`.

## Source correspondence

- `Fishburn.tex` (`arXiv:2302.13767v3`, Subsections 3.6–3.7,
  lines 717–842):
  -  (lines 723–737): `Papers.arxiv_2302_13767.prop_1423_4123_1`.
  - Unlabelled Proposition (`|F_n^{(2)}(321, 1423, 4123)| = F_n - 1`, lines 740–776):
    `Papers.arxiv_2302_13767.prop_1423_4123_2`.
  -  (lines 719–721 & 778–791): `Papers.arxiv_2302_13767.thm_1423_4123`.
  - Unlabelled Proposition (`|F_n^{(2)}(321, 3124, 4123)| = F_{n-1}`, lines 800–823):
    `Papers.arxiv_2302_13767.prop_3124_4123_2`.
  -  (lines 795–797 & 829–841):
    `Papers.arxiv_2302_13767.card_fishburnAvoidingPos1_perm3124_perm4123`,
    `Papers.arxiv_2302_13767.thm_3124_4123`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_13767

open Equiv
open Equiv.Perm hiding Disjoint

section SharedHeadDichotomy

private lemma card_filter_val_lt (n t : ℕ) (ht : t ≤ n) :
    (Finset.univ.filter fun u : Fin n ↦ u.val < t).card = t := by
  conv_rhs => rw [← Finset.card_range t]
  refine Finset.card_bij (fun u _ ↦ u.val)
    (fun u hu ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hu).2)
    (fun _ _ _ _ heq ↦ Fin.ext heq)
    fun k hk ↦ ⟨⟨k, (Finset.mem_range.mp hk).trans_le ht⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩

private lemma val_zero_eq_one_or_two_of_perm321_perm4123 {n : ℕ} (hn : 1 < n)
    {ω : Perm (Fin n)} (h321 : ω.AvoidsPattern PatternPerm.perm321)
    (h4123 : ω.AvoidsPattern PatternPerm.perm4123)
    (h1 : ω ⟨1, hn⟩ = ⟨0, Nat.zero_lt_of_lt hn⟩) :
    (ω ⟨0, Nat.zero_lt_of_lt hn⟩).val = 1 ∨ (ω ⟨0, Nat.zero_lt_of_lt hn⟩).val = 2 := by
  have hk_pos : 1 ≤ (ω ⟨0, Nat.zero_lt_of_lt hn⟩).val := by
    by_contra hlt
    have hz : ω ⟨0, Nat.zero_lt_of_lt hn⟩ = ⟨0, Nat.zero_lt_of_lt hn⟩ :=
      Fin.ext (by dsimp; omega)
    have heq := congrArg Fin.val (ω.injective (hz.trans h1.symm))
    dsimp at heq; omega
  by_contra hnot
  have hk3 : 3 ≤ (ω ⟨0, Nat.zero_lt_of_lt hn⟩).val := by omega
  have hk_lt : (ω ⟨0, Nat.zero_lt_of_lt hn⟩).val < n := (ω ⟨0, Nat.zero_lt_of_lt hn⟩).isLt
  let p₁ : Fin n := ω.symm ⟨1, by omega⟩
  let p₂ : Fin n := ω.symm ⟨2, by omega⟩
  have hp₁_val : (ω p₁).val = 1 := congrArg Fin.val (ω.apply_symm_apply _)
  have hp₂_val : (ω p₂).val = 2 := congrArg Fin.val (ω.apply_symm_apply _)
  have hp₁_ge2 : 2 ≤ p₁.val := symm_ge_two_of_pos2 hn h1 (by omega) (by omega) (by omega)
  have hp₂_ge2 : 2 ≤ p₂.val := symm_ge_two_of_pos2 hn h1 (by omega) (by omega) (by omega)
  have hp₁₂_ne : p₁ ≠ p₂ := fun h ↦ by
    have := congrArg (fun x ↦ (ω x).val) h; omega
  have hp₁₂ : p₁ < p₂ := by
    rcases lt_or_gt_of_ne hp₁₂_ne with hlt | hgt
    · exact hlt
    · exfalso
      exact (avoidsPattern_perm321_iff ω).mp h321 ⟨0, Nat.zero_lt_of_lt hn⟩ p₂ p₁
        (Fin.lt_def.mpr (by dsimp; omega)) hgt
        ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
  exact (avoidsPattern_perm4123_iff ω).mp h4123 ⟨0, Nat.zero_lt_of_lt hn⟩ ⟨1, hn⟩ p₁ p₂
    (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega)) hp₁₂
    ⟨Fin.lt_def.mpr (by rw [h1]; dsimp; omega), Fin.lt_def.mpr (by omega),
      Fin.lt_def.mpr (by omega)⟩

end SharedHeadDichotomy

section EnumeratingPerm1423Perm4123

private lemma card_fishburnAvoidingPos1_perm1423_perm4123_succ (m : ℕ) :
    (fishburnAvoidingPos1 (m + 1) [PatternPerm.perm1423, PatternPerm.perm4123]).card =
      Nat.fib (m + 1) := by
  have hdir := card_fishburnAvoidingPos1_succ_directSum_one_of_le m
    PatternPerm.perm312 PatternPerm.perm4123 (by decide) perm312_le_perm4123
  rw [← perm1423_eq_directSum] at hdir
  exact hdir.trans (card_fishburnAvoiding_perm321_perm312 m)

/-- For `4 ≤ n`, `|F_n^{(1)}(321, 1423, 4123)| = Nat.fib n`. -/
theorem prop_1423_4123_1 {n : ℕ} (hn : 4 ≤ n) :
    (fishburnAvoidingPos1 n [PatternPerm.perm1423, PatternPerm.perm4123]).card = Nat.fib n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact card_fishburnAvoidingPos1_perm1423_perm4123_succ (m + 3)

private lemma perm_lt_iff_of_maps_prefix {n r : ℕ} (ω : Perm (Fin n))
    (hmap : ∀ x : Fin n, x.val < r → (ω x).val < r) (x : Fin n) :
    (ω x).val < r ↔ x.val < r := by
  let S : Finset (Fin n) := Finset.univ.filter fun u ↦ u.val < r
  have hsub : S.image ω ⊆ S := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmap u (Finset.mem_filter.mp hu).2⟩
  have heq : S.image ω = S :=
    Finset.eq_of_subset_of_card_le hsub
      (le_of_eq (Finset.card_image_of_injective S ω.injective).symm)
  constructor
  · intro hlt
    have hmem : ω x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    rw [← heq] at hmem
    rcases Finset.mem_image.mp hmem with ⟨u, hu, hu_eq⟩
    have hx : x = u := ω.injective hu_eq.symm
    rw [hx]; exact (Finset.mem_filter.mp hu).2
  · intro hlt
    exact hmap x hlt

private def tailPermOfPrefix {n r : ℕ} (ω : Perm (Fin n))
    (hmap : ∀ x : Fin n, x.val < r → (ω x).val < r) : Perm (Fin (n - r)) :=
  have hiff := perm_lt_iff_of_maps_prefix ω hmap
  have hto_ge : ∀ j : Fin (n - r), r ≤ (ω ⟨r + j.val, by omega⟩).val := fun j ↦ by
    by_contra hlt
    have h1 := (hiff ⟨r + j.val, by omega⟩).mp (not_le.mp hlt)
    dsimp at h1; omega
  have hinv_ge : ∀ v : Fin (n - r), r ≤ (ω.symm ⟨r + v.val, by omega⟩).val := fun v ↦ by
    by_contra hlt
    have h1 := (hiff (ω.symm ⟨r + v.val, by omega⟩)).mpr (not_le.mp hlt)
    rw [ω.apply_symm_apply] at h1
    dsimp at h1; omega
  { toFun := fun j ↦ ⟨(ω ⟨r + j.val, by omega⟩).val - r, by
      have := j.isLt; have := (ω ⟨r + j.val, by omega⟩).isLt; omega⟩
    invFun := fun v ↦ ⟨(ω.symm ⟨r + v.val, by omega⟩).val - r, by
      have := v.isLt; have := (ω.symm ⟨r + v.val, by omega⟩).isLt; omega⟩
    left_inv := fun j ↦ Fin.ext <| by
      have hge := hto_ge j
      have hidx : (⟨r + ((ω ⟨r + j.val, by omega⟩).val - r), by
          have := (ω ⟨r + j.val, by omega⟩).isLt; omega⟩ : Fin n) =
          ω ⟨r + j.val, by omega⟩ := Fin.ext (by dsimp; omega)
      dsimp only; rw [hidx, Equiv.symm_apply_apply]; dsimp; omega
    right_inv := fun v ↦ Fin.ext <| by
      have hv := hinv_ge v
      have hidx : (⟨r + ((ω.symm ⟨r + v.val, by omega⟩).val - r), by
          have := (ω.symm ⟨r + v.val, by omega⟩).isLt; omega⟩ : Fin n) =
          ω.symm ⟨r + v.val, by omega⟩ := Fin.ext (by dsimp; omega)
      dsimp only; rw [hidx, ω.apply_symm_apply]; dsimp; omega }

private lemma tailPermOfPrefix_val {n r : ℕ} (ω : Perm (Fin n))
    (hmap : ∀ x : Fin n, x.val < r → (ω x).val < r) (j : Fin (n - r)) :
    (tailPermOfPrefix ω hmap j).val = (ω ⟨r + j.val, by omega⟩).val - r := rfl

private lemma directSum_threeOnePrefix_eq_cast {m : ℕ} (k : Fin (m + 2))
    {ω : Perm (Fin (m + 4))}
    (hagree : ∀ x : Fin (m + 4), (hx : x.val < k.val + 3) →
      (ω x).val = (threeOnePrefix k.val ⟨x.val, hx⟩).val) :
    let hmap : ∀ x : Fin (m + 4), x.val < k.val + 3 → (ω x).val < k.val + 3 :=
      fun x hx ↦ (hagree x hx) ▸ (threeOnePrefix k.val ⟨x.val, hx⟩).isLt
    have hkn : k.val + 3 + (m + 1 - k.val) = m + 4 := by omega
    ω = castPerm hkn (directSum (threeOnePrefix k.val)
      (castPerm (by omega : m + 4 - (k.val + 3) = m + 1 - k.val)
        (tailPermOfPrefix ω hmap))) := by
  intro hmap hkn
  have hiff := perm_lt_iff_of_maps_prefix ω hmap
  ext x
  rw [castPerm_apply, Fin.val_cast, val_directSum]
  dsimp only [Fin.val_cast]
  split_ifs with hx
  · exact hagree x hx
  · have hge : k.val + 3 ≤ (ω x).val := by
      by_contra hlt
      exact hx ((hiff x).mp (not_le.mp hlt))
    rw [castPerm_apply, Fin.val_cast, tailPermOfPrefix_val]
    have hωeq : ω ⟨k.val + 3 + (Fin.cast (by omega : m + 1 - k.val = m + 4 - (k.val + 3))
        ⟨x.val - (k.val + 3), by omega⟩).val, by omega⟩ = ω x :=
      congrArg ω (Fin.ext (by change k.val + 3 + (x.val - (k.val + 3)) = x.val; omega))
    rw [hωeq]; omega

private lemma avoidsPattern_directSum_threeOnePrefix_perm1423_iff {r t : ℕ} (τ : Perm (Fin t)) :
    (directSum (threeOnePrefix r) τ).AvoidsPattern PatternPerm.perm1423 ↔
      τ.AvoidsPattern PatternPerm.perm312 := by
  rw [avoidsPattern_iff, avoidsPattern_iff, containsPattern_directSum_iff]
  have hno : ¬ (threeOnePrefix r).ContainsPattern PatternPerm.perm1423 :=
    threeOnePrefix_avoids_perm1423 r
  constructor
  · intro h hc
    exact h (Or.inr (Or.inr ⟨PatternPerm.perm1, PatternPerm.perm312,
      perm1423_eq_directSum, containsPattern_perm1 (by omega) _, hc⟩))
  · rintro h (hc | hc | ⟨π₁, π₂, heq, _, h2⟩)
    · exact hno hc
    · exact h (hc.of_le (perm1423_eq_directSum ▸
        PatternPerm.le_directSum_right PatternPerm.perm1 PatternPerm.perm312))
    · have h1_sz : π₁.size = 1 := by
        have hsz : π₁.size + π₂.size = 4 := by
          have hs := congrArg PatternPerm.size heq
          simpa only [PatternPerm.size_directSum, PatternPerm.size_perm1423] using hs.symm
        have h1pos := π₁.size_pos
        have h2pos := π₂.size_pos
        by_contra hne1
        have h1lt : (1 : ℕ) < π₁.size := by omega
        have h3ge : ¬ (3 : ℕ) < π₁.size := by omega
        have hlt_perm : (π₁.directSum π₂).perm ⟨1, by rw [← heq]; decide⟩ <
            (π₁.directSum π₂).perm ⟨3, by rw [← heq]; decide⟩ := by
          rw [Fin.lt_def, PatternPerm.val_perm_directSum, PatternPerm.val_perm_directSum,
            dite_eq_left_of_eq_true (eq_true h1lt), dite_eq_right_of_eq_false (eq_false h3ge)]
          have hlt1 := (π₁.perm ⟨1, h1lt⟩).isLt
          omega
        have h1423_lt : PatternPerm.perm1423.perm ⟨3, by decide⟩ <
            PatternPerm.perm1423.perm ⟨1, by decide⟩ := by decide
        have h1eq := (PatternPerm.ext_iff.mp heq).2 ⟨1, by decide⟩
        have h3eq := (PatternPerm.ext_iff.mp heq).2 ⟨3, by decide⟩
        have hc1 : ((⟨1, by decide⟩ : Fin PatternPerm.perm1423.size).cast
            (congrArg PatternPerm.size heq)) = ⟨1, by rw [← heq]; decide⟩ := rfl
        have hc3 : ((⟨3, by decide⟩ : Fin PatternPerm.perm1423.size).cast
            (congrArg PatternPerm.size heq)) = ⟨3, by rw [← heq]; decide⟩ := rfl
        rw [hc1] at h1eq; rw [hc3] at h3eq
        rw [Fin.lt_def, h1eq, h3eq] at h1423_lt
        exact lt_asymm h1423_lt hlt_perm
      have hp1 : π₁ = PatternPerm.perm1 := PatternPerm.eq_perm1_of_size_eq_one h1_sz
      subst hp1
      rw [perm1423_eq_directSum] at heq
      rw [← directSum_cancel_left heq] at h2
      exact h h2

private lemma threeOnePrefix_directSum_mem_iff {r t : ℕ} (τ : Perm (Fin t)) :
    (directSum (threeOnePrefix r) τ ∈
        fishburnAvoiding ((r + 3) + t)
          [PatternPerm.perm321, PatternPerm.perm1423, PatternPerm.perm4123]) ↔
      τ ∈ fishburnAvoiding t [PatternPerm.perm321, PatternPerm.perm312] := by
  rw [mem_fishburnAvoiding_triple, mem_fishburnAvoiding_pair,
    isFishburn_directSum_iff, avoidsPattern_directSum_perm321_iff,
    avoidsPattern_directSum_threeOnePrefix_perm1423_iff,
    avoidsPattern_directSum_of_isSumIndecomposable _ _
      isSumIndecomposable_paper_patterns.2.2.2.1]
  refine ⟨fun ⟨⟨_, hf⟩, ⟨_, h321⟩, h312, ⟨_, _⟩⟩ ↦ ⟨hf, h321, h312⟩,
    fun ⟨hf, h321, h312⟩ ↦ ⟨⟨threeOnePrefix_isFishburn r, hf⟩,
      ⟨threeOnePrefix_avoids_perm321 r, h321⟩, h312,
      ⟨threeOnePrefix_avoids_perm4123 r, h312.mono_right perm312_le_perm4123⟩⟩⟩

private lemma threeOnePrefix_tail_agree_of_mem {m : ℕ} {ω : Perm (Fin (m + 4))}
    (h321 : ω.AvoidsPattern PatternPerm.perm321)
    (h1423 : ω.AvoidsPattern PatternPerm.perm1423)
    (h0 : (ω ⟨0, by omega⟩).val = 2) (h1 : (ω ⟨1, by omega⟩).val = 0) :
    let q := ω.symm ⟨1, by omega⟩
    have hq2 : 2 ≤ q.val :=
      symm_ge_two_of_pos2 (by omega) (Fin.ext (by change (ω ⟨1, by omega⟩).val = 0; exact h1))
        (by omega) (by omega) (by rw [h0]; omega)
    ∀ x : Fin (m + 4), (hx : x.val < q.val + 1) →
      (ω x).val = (threeOnePrefix (q.val - 2) ⟨x.val, by omega⟩).val := by
  intro q hq2 x hx
  have hqv : (ω q).val = 1 := congrArg Fin.val (ω.apply_symm_apply _)
  have hq_lt := q.isLt
  have hge3 :
      ∀ u : Fin (m + 4), u ≠ ⟨0, by omega⟩ → u ≠ ⟨1, by omega⟩ → u ≠ q → 3 ≤ (ω u).val :=
    fun u ↦ val_ge_three_of_ne (by omega) h0 h1 hqv
  have hinc : ∀ i j : Fin (m + 4), 2 ≤ i.val → i < j → j < q → ω i < ω j := by
    intro i j hi2 hij hjq
    rcases lt_or_gt_of_ne (fun h ↦ hij.ne (ω.injective h)) with hlt | hgt
    · exact hlt
    · exfalso
      have hj3 := hge3 j
        (Fin.ne_of_gt (Fin.lt_def.mpr (show 0 < j.val by have : i.val < j.val := hij; omega)))
        (Fin.ne_of_gt (Fin.lt_def.mpr (show 1 < j.val by have : i.val < j.val := hij; omega)))
        (Fin.ne_of_lt hjq)
      exact (avoidsPattern_perm321_iff ω).mp h321 i j q hij hjq
        ⟨Fin.lt_def.mpr (show (ω q).val < (ω j).val by omega), hgt⟩
  have hupper : ∀ j : Fin (m + 4), 2 ≤ j.val → j < q → (ω j).val ≤ j.val + 1 := by
    intro j hj2 hjq
    by_contra hgt
    have hj_ge : j.val + 2 ≤ (ω j).val := by omega
    let A : Finset (Fin (m + 4)) := Finset.univ.filter fun u ↦ u.val < j.val ∨ u = q
    let B : Finset (Fin (m + 4)) := Finset.univ.filter fun v ↦ v.val < (ω j).val
    have hA_eq : A = (Finset.univ.filter fun u : Fin (m + 4) ↦ u.val < j.val) ∪ {q} := by
      ext u; simp only [A, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
    have hq_notin : q ∉ (Finset.univ.filter fun u : Fin (m + 4) ↦ u.val < j.val) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      have : j.val < q.val := hjq; omega
    have hA_card : A.card = j.val + 1 := by
      rw [hA_eq, Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hq_notin),
        card_filter_val_lt (m + 4) j.val j.isLt.le, Finset.card_singleton]
    have hB_card : B.card = (ω j).val :=
      card_filter_val_lt (m + 4) (ω j).val (ω j).isLt.le
    have hnot_sub : ¬ B ⊆ A.image ω := fun hsub ↦ by
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective A ω.injective, hA_card, hB_card] at hc
      omega
    obtain ⟨y, hyB, hyA⟩ := Finset.not_subset.mp hnot_sub
    let p := ω.symm y
    have hp_val : ω p = y := ω.apply_symm_apply y
    have hp_lt_j : ω p < ω j :=
      Fin.lt_def.mpr (by rw [hp_val]; exact (Finset.mem_filter.mp hyB).2)
    have hp_notin_A : p ∉ A := fun hpA ↦ hyA (Finset.mem_image.mpr ⟨p, hpA, hp_val⟩)
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt] at hp_notin_A
    have hp_ne_j : p ≠ j := fun h ↦ by rw [h] at hp_lt_j; exact lt_irrefl _ hp_lt_j
    have hjp : j < p :=
      Fin.lt_def.mpr (by have hne : p.val ≠ j.val := fun h ↦ hp_ne_j (Fin.ext h); omega)
    have hqp : q < p :=
      (lt_or_gt_of_ne hp_notin_A.2).elim
        (fun hpq ↦ absurd (hinc j p hj2 hjp hpq) (lt_asymm hp_lt_j)) id
    have hp3 := hge3 p (Fin.ne_of_gt (Fin.lt_def.mpr (show 0 < p.val by omega)))
      (Fin.ne_of_gt (Fin.lt_def.mpr (show 1 < p.val by omega))) hp_notin_A.2
    exact (avoidsPattern_perm1423_iff ω).mp h1423 ⟨1, by omega⟩ j q p
      (Fin.lt_def.mpr (show 1 < j.val by omega)) hjq hqp
      ⟨Fin.lt_def.mpr (show (ω ⟨1, by omega⟩).val < (ω q).val by omega),
        Fin.lt_def.mpr (show (ω q).val < (ω p).val by omega), hp_lt_j⟩
  have hlower : ∀ t : ℕ, ∀ j : Fin (m + 4), j.val = t → 2 ≤ j.val → j < q →
      j.val + 1 ≤ (ω j).val := by
    intro t
    induction t with
    | zero => intro j hj; omega
    | succ t ih =>
      intro j hj ht2 hjq
      by_cases ht2' : t < 2
      · have hj3 := hge3 j (Fin.ne_of_gt (Fin.lt_def.mpr (show 0 < j.val by omega)))
          (Fin.ne_of_gt (Fin.lt_def.mpr (show 1 < j.val by omega))) (Fin.ne_of_lt hjq)
        omega
      · let j' : Fin (m + 4) := ⟨t, by have := j.isLt; omega⟩
        have hj'_le : t + 1 ≤ (ω j').val := ih j' rfl (by dsimp [j']; omega) (Fin.lt_def.mpr (by
          have : j.val < q.val := hjq; dsimp [j']; omega))
        have hlt : (ω j').val < (ω j).val := hinc j' j (by dsimp [j']; omega)
          (Fin.lt_def.mpr (show j'.val < j.val by dsimp [j']; omega)) hjq
        omega
  rw [threeOnePrefix_val]
  by_cases hx0 : x.val = 0
  · have hωx : ω x = ω ⟨0, by omega⟩ := congrArg ω (Fin.ext hx0)
    rw [hωx, h0]; simp [hx0]
  · by_cases hx1 : x.val = 1
    · have hωx : ω x = ω ⟨1, by omega⟩ := congrArg ω (Fin.ext hx1)
      rw [hωx, h1]; simp [hx1]
    · by_cases hxq : x.val = q.val
      · have hωx : ω x = ω q := congrArg ω (Fin.ext hxq)
        rw [hωx, hqv]; simp [show x.val = q.val - 2 + 2 by omega]
      · have hxq_lt : x < q := Fin.lt_def.mpr (by omega)
        have hlo := hlower x.val x rfl (by omega) hxq_lt
        have hup := hupper x (by omega) hxq_lt
        have heq_val : (ω x).val = x.val + 1 := by omega
        simp [hx0, hx1, show x.val ≠ q.val - 2 + 2 by omega, heq_val]

private lemma sigma_perm_threeOne_eq {m : ℕ} {k₁ k₂ : Fin (m + 2)}
    {τ₁ : {τ : Perm (Fin (m + 1 - k₁.val)) //
      τ ∈ fishburnAvoiding (m + 1 - k₁.val) [PatternPerm.perm321, PatternPerm.perm312]}}
    {τ₂ : {τ : Perm (Fin (m + 1 - k₂.val)) //
      τ ∈ fishburnAvoiding (m + 1 - k₂.val) [PatternPerm.perm321, PatternPerm.perm312]}}
    (hk : k₁ = k₂) (hτ : castPerm (by rw [hk]) τ₁.1 = τ₂.1) :
    (⟨k₁, τ₁⟩ : Σ k : Fin (m + 2), {τ : Perm (Fin (m + 1 - k.val)) //
      τ ∈ fishburnAvoiding (m + 1 - k.val) [PatternPerm.perm321, PatternPerm.perm312]}) =
      ⟨k₂, τ₂⟩ := by
  subst hk; congr 1
  exact Subtype.ext ((castPerm_refl rfl τ₁.1).symm.trans hτ)

private lemma castPerm_eq_of_directSum_threeOnePrefix {m : ℕ} {k₁ k₂ r : ℕ} (hk : k₁ = k₂)
    (hm : m + 1 - k₁ = r) (h1 : k₁ + 3 + (m + 1 - k₁) = m + 4) (h2 : k₂ + 3 + r = m + 4)
    (τ₁ : Perm (Fin (m + 1 - k₁))) (τ₂ : Perm (Fin r))
    (heq : castPerm h1 (directSum (threeOnePrefix k₁) τ₁) =
      castPerm h2 (directSum (threeOnePrefix k₂) τ₂)) :
    castPerm hm τ₁ = τ₂ := by
  subst hk hm
  exact (directSum_inj.mp (castPerm_injective h1 heq)).2

private lemma castPerm_directSum_threeOnePrefix_zero {m k t : ℕ}
    (hkn : k + 3 + t = m + 4) (τ : Perm (Fin t)) :
    (castPerm hkn (directSum (threeOnePrefix k) τ) ⟨0, by omega⟩).val = 2 := by
  have h0lt : (0 : ℕ) < k + 3 := by omega
  rw [castPerm_apply, Fin.val_cast, val_directSum]
  dsimp only [Fin.val_cast]
  rw [dite_eq_left_of_eq_true (eq_true h0lt)]
  exact threeOnePrefix_zero k

private lemma castPerm_directSum_threeOnePrefix_one {m k t : ℕ}
    (hkn : k + 3 + t = m + 4) (τ : Perm (Fin t)) :
    (castPerm hkn (directSum (threeOnePrefix k) τ) ⟨1, by omega⟩).val = 0 := by
  have h1lt : (1 : ℕ) < k + 3 := by omega
  rw [castPerm_apply, Fin.val_cast, val_directSum]
  dsimp only [Fin.val_cast]
  rw [dite_eq_left_of_eq_true (eq_true h1lt)]
  exact threeOnePrefix_one k

private def pos2Perm1423Perm4123HeadTwoEquiv (m : ℕ) :
    {ω : Perm (Fin (m + 4)) //
        ω ∈ (fishburnAvoidingPos2 (m + 4) [PatternPerm.perm1423, PatternPerm.perm4123]).filter
          fun ω ↦ (ω ⟨0, by omega⟩).val = 2} ≃
      Σ k : Fin (m + 2), {τ : Perm (Fin (m + 1 - k.val)) //
        τ ∈ fishburnAvoiding (m + 1 - k.val) [PatternPerm.perm321, PatternPerm.perm312]} where
  toFun ω :=
    let q := ω.1.symm ⟨1, by omega⟩
    have hm_f := Finset.mem_filter.mp ω.2
    have h2 := (mem_fishburnAvoidingPos2_of_lt (by omega)
      [PatternPerm.perm1423, PatternPerm.perm4123] ω.1).mp hm_f.1
    have h1 := h2.2
    have hmem := mem_fishburnAvoiding_triple.mp h2.1
    have h0 : (ω.1 ⟨0, by omega⟩).val = 2 := hm_f.2
    have hq2 : 2 ≤ q.val :=
      symm_ge_two_of_pos2 (by omega) h1 (by omega) (by omega) (by rw [h0]; omega)
    let k : Fin (m + 2) := ⟨q.val - 2, by have := q.isLt; omega⟩
    have hagree := threeOnePrefix_tail_agree_of_mem hmem.2.1 hmem.2.2.1 h0 (congrArg Fin.val h1)
    have hmap : ∀ x : Fin (m + 4), x.val < k.val + 3 → (ω.1 x).val < k.val + 3 := fun x hx ↦ by
      have hx' : x.val < q.val + 1 := by dsimp [k] at hx; omega
      rw [hagree x hx']
      exact (threeOnePrefix (q.val - 2) ⟨x.val, by dsimp [k] at hx; omega⟩).isLt
    let τ : Perm (Fin (m + 1 - k.val)) :=
      castPerm (by omega : m + 4 - (k.val + 3) = m + 1 - k.val) (tailPermOfPrefix ω.1 hmap)
    have hdecomp := directSum_threeOnePrefix_eq_cast k (fun x hx ↦ by
      have hx' : x.val < q.val + 1 := by dsimp [k] at hx; omega
      change (ω.1 x).val = (threeOnePrefix (q.val - 2) ⟨x.val, hx⟩).val
      exact hagree x hx')
    have hmem_ds : directSum (threeOnePrefix k.val) τ ∈
        fishburnAvoiding ((k.val + 3) + (m + 1 - k.val))
          [PatternPerm.perm321, PatternPerm.perm1423, PatternPerm.perm4123] := by
      have hω_mem := h2.1
      rw [hdecomp, mem_fishburnAvoiding_triple, isFishburn_castPerm_iff,
        avoidsPattern_castPerm_iff, avoidsPattern_castPerm_iff, avoidsPattern_castPerm_iff]
        at hω_mem
      rw [mem_fishburnAvoiding_triple]; exact hω_mem
    ⟨k, ⟨τ, (threeOnePrefix_directSum_mem_iff τ).mp hmem_ds⟩⟩
  invFun p :=
    have hkn : p.1.val + 3 + (m + 1 - p.1.val) = m + 4 := by omega
    let ω := castPerm hkn (directSum (threeOnePrefix p.1.val) p.2.1)
    have hds :=
      mem_fishburnAvoiding_triple.mp ((threeOnePrefix_directSum_mem_iff p.2.1).mpr p.2.2)
    have hω_mem : ω ∈ fishburnAvoiding (m + 4)
        [PatternPerm.perm321, PatternPerm.perm1423, PatternPerm.perm4123] :=
      mem_fishburnAvoiding_triple.mpr ⟨(isFishburn_castPerm_iff hkn _).mpr hds.1,
        (avoidsPattern_castPerm_iff hkn _ _).mpr hds.2.1,
        (avoidsPattern_castPerm_iff hkn _ _).mpr hds.2.2.1,
        (avoidsPattern_castPerm_iff hkn _ _).mpr hds.2.2.2⟩
    ⟨ω, Finset.mem_filter.mpr ⟨(mem_fishburnAvoidingPos2_of_lt (by omega)
        [PatternPerm.perm1423, PatternPerm.perm4123] ω).mpr
        ⟨hω_mem, Fin.ext (castPerm_directSum_threeOnePrefix_one hkn p.2.1)⟩,
      castPerm_directSum_threeOnePrefix_zero hkn p.2.1⟩⟩
  left_inv ω := Subtype.ext <| by
    have hm_f := Finset.mem_filter.mp ω.2
    have h2 := (mem_fishburnAvoidingPos2_of_lt (by omega)
      [PatternPerm.perm1423, PatternPerm.perm4123] ω.1).mp hm_f.1
    have hmem := mem_fishburnAvoiding_triple.mp h2.1
    have h0 : (ω.1 ⟨0, by omega⟩).val = 2 := hm_f.2
    let q := ω.1.symm ⟨1, by omega⟩
    have hq2 : 2 ≤ q.val :=
      symm_ge_two_of_pos2 (by omega) h2.2 (by omega) (by omega) (by rw [h0]; omega)
    let k : Fin (m + 2) := ⟨q.val - 2, by have := q.isLt; omega⟩
    have hagree := threeOnePrefix_tail_agree_of_mem hmem.2.1 hmem.2.2.1 h0 (congrArg Fin.val h2.2)
    exact (directSum_threeOnePrefix_eq_cast k (fun x hx ↦ by
      have hx' : x.val < q.val + 1 := by dsimp [k] at hx; omega
      change (ω.1 x).val = (threeOnePrefix (q.val - 2) ⟨x.val, hx⟩).val
      exact hagree x hx')).symm
  right_inv p := by
    rcases p with ⟨k, ⟨τ, hτ⟩⟩
    have hkn : k.val + 3 + (m + 1 - k.val) = m + 4 := by omega
    let ω := castPerm hkn (directSum (threeOnePrefix k.val) τ)
    have hω_q : ω.symm ⟨1, by omega⟩ = ⟨k.val + 2, by omega⟩ := by
      have hklt : k.val + 2 < k.val + 3 := by omega
      refine (Equiv.symm_apply_eq ω).mpr (Fin.ext ?_)
      change
        (1 : ℕ) = (castPerm hkn (directSum (threeOnePrefix k.val) τ) ⟨k.val + 2, by omega⟩).val
      rw [castPerm_apply, Fin.val_cast, val_directSum]
      dsimp only [Fin.val_cast]
      rw [dite_eq_left_of_eq_true (eq_true hklt)]
      exact (threeOnePrefix_last k.val).symm
    have hω_q_val : (ω.symm ⟨1, by omega⟩).val = k.val + 2 := congrArg Fin.val hω_q
    have hk_eq : (⟨(ω.symm ⟨1, by omega⟩).val - 2, by
        have := (ω.symm ⟨1, by omega⟩).isLt; omega⟩ : Fin (m + 2)) = k :=
      Fin.ext (by change (ω.symm ⟨1, by omega⟩).val - 2 = k.val; rw [hω_q_val]; omega)
    refine sigma_perm_threeOne_eq hk_eq ?_
    have hmem : ω.IsFishburn ∧ ω.AvoidsPattern PatternPerm.perm321 ∧
        ω.AvoidsPattern PatternPerm.perm1423 ∧ ω.AvoidsPattern PatternPerm.perm4123 := by
      have hmem_ds := (threeOnePrefix_directSum_mem_iff (r := k.val) τ).mpr hτ
      rw [mem_fishburnAvoiding_triple] at hmem_ds; dsimp [ω]
      rw [isFishburn_castPerm_iff, avoidsPattern_castPerm_iff,
        avoidsPattern_castPerm_iff, avoidsPattern_castPerm_iff]; exact hmem_ds
    let k' : Fin (m + 2) := ⟨(ω.symm ⟨1, by omega⟩).val - 2,
      by have := (ω.symm ⟨1, by omega⟩).isLt; omega⟩
    have hagree := threeOnePrefix_tail_agree_of_mem hmem.2.1 hmem.2.2.1
      (castPerm_directSum_threeOnePrefix_zero hkn τ)
      (castPerm_directSum_threeOnePrefix_one hkn τ)
    have hdecomp := directSum_threeOnePrefix_eq_cast k' (fun x hx ↦ by
      have hx' : x.val < (ω.symm ⟨1, by omega⟩).val + 1 := by
        change x.val < (ω.symm ⟨1, by omega⟩).val - 2 + 3 at hx; omega
      change (ω x).val = (threeOnePrefix ((ω.symm ⟨1, by omega⟩).val - 2) ⟨x.val, hx⟩).val
      exact hagree x hx')
    exact castPerm_eq_of_directSum_threeOnePrefix (congrArg Fin.val hk_eq)
      (by rw [hk_eq]) _ _ _ _ hdecomp.symm

private lemma sum_fib_range_succ (r : ℕ) :
    (∑ i : Fin r, Nat.fib (r - i.val)) = Nat.fib (r + 2) - 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ,
      Nat.succ_sub_succ_eq_sub]; rw [ih]
    have hpos : 1 ≤ Nat.fib (r + 2) := Nat.fib_pos.mpr (by omega)
    have hfib : Nat.fib (r + 3) = Nat.fib (r + 1) + Nat.fib (r + 2) := Nat.fib_add_two
    rw [show r + 1 + 2 = r + 3 by omega]; omega

/-- For `4 ≤ n`, `|F_n^{(2)}(321, 1423, 4123)| = Nat.fib (n + 1) - 1`. -/
theorem prop_1423_4123_2 {n : ℕ} (hn : 4 ≤ n) :
    (fishburnAvoidingPos2 n [PatternPerm.perm1423, PatternPerm.perm4123]).card =
      Nat.fib (n + 1) - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let S := fishburnAvoidingPos2 (m + 4) [PatternPerm.perm1423, PatternPerm.perm4123]
  have hdi : ∀ ω ∈ S, (ω ⟨0, by omega⟩).val = 1 ∨ (ω ⟨0, by omega⟩).val = 2 := by
    intro ω hω
    have hmem := (mem_fishburnAvoidingPos2_of_lt (by omega)
      [PatternPerm.perm1423, PatternPerm.perm4123] ω).mp hω
    have h1 := hmem.2
    rw [mem_fishburnAvoiding_triple] at hmem
    exact val_zero_eq_one_or_two_of_perm321_perm4123 (by omega) hmem.1.2.1 hmem.1.2.2.2 h1
  have hpart := card_filter_eq_add_of_dichotomy S (fun ω ↦ (ω ⟨0, by omega⟩).val)
    1 2 (by omega) hdi
  have hc1 : (S.filter fun ω ↦ (ω ⟨0, by omega⟩).val = 1).card = Nat.fib (m + 3) := by
    have heq := card_filter_pos2_val_zero_eq_one (m + 2)
      [PatternPerm.perm1423, PatternPerm.perm4123] [PatternPerm.perm321, PatternPerm.perm312]
      fun τ ↦ by
        rw [mem_fishburnAvoiding_triple, mem_fishburnAvoiding_pair,
          isFishburn_prependTwoOne_iff, avoidsPattern_prependTwoOne_perm321_iff,
          avoidsPattern_prependTwoOne_perm1423_iff, avoidsPattern_prependTwoOne_perm4123_iff]
        exact ⟨fun ⟨hf, h321, h312, _⟩ ↦ ⟨hf, h321, h312⟩,
          fun ⟨hf, h321, h312⟩ ↦ ⟨hf, h321, h312, h312.mono_right perm312_le_perm4123⟩⟩
    exact heq.trans (card_fishburnAvoiding_perm321_perm312 (m + 2))
  have hc2 : (S.filter fun ω ↦ (ω ⟨0, by omega⟩).val = 2).card = Nat.fib (m + 4) - 1 := by
    have hcongr := Fintype.card_congr (pos2Perm1423Perm4123HeadTwoEquiv m)
    rw [Fintype.card_coe, Fintype.card_sigma] at hcongr
    have heq_sum : (∑ k : Fin (m + 2), Fintype.card {τ : Perm (Fin (m + 1 - k.val)) //
        τ ∈ fishburnAvoiding (m + 1 - k.val) [PatternPerm.perm321, PatternPerm.perm312]}) =
        ∑ k : Fin (m + 2), Nat.fib (m + 2 - k.val) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Fintype.card_coe, card_fishburnAvoiding_perm321_perm312]
      have hsub : m + 1 - k.val + 1 = m + 2 - k.val := by have := k.isLt; omega
      rw [hsub]
    rw [heq_sum, sum_fib_range_succ (m + 2)] at hcongr
    exact hcongr
  change S.card = Nat.fib (m + 4 + 1) - 1
  rw [hpart, hc1, hc2, show m + 4 + 1 = m + 5 by omega]
  have hpos : 1 ≤ Nat.fib (m + 4) := Nat.fib_pos.mpr (by omega)
  have hfib : Nat.fib (m + 5) = Nat.fib (m + 3) + Nat.fib (m + 4) := Nat.fib_add_two
  omega

/-- For `1 ≤ n`, `|F_n(321, 1423, 4123)| = Nat.fib (n + 2) - 1`. -/
theorem thm_1423_4123 {n : ℕ} (hn : 1 ≤ n) :
    (fishburnAvoiding n [PatternPerm.perm321, PatternPerm.perm1423, PatternPerm.perm4123]).card =
      Nat.fib (n + 2) - 1 := by
  match n with
  | 0 => omega
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | m + 4 =>
    have hge : 4 ≤ m + 4 := by omega
    rw [card_fishburnAvoiding_perm321_eq_add hn [PatternPerm.perm1423, PatternPerm.perm4123],
      prop_1423_4123_1 hge, prop_1423_4123_2 hge]
    have hpos : 1 ≤ Nat.fib (m + 5) := Nat.fib_pos.mpr (by omega)
    have hfib : Nat.fib (m + 6) = Nat.fib (m + 4) + Nat.fib (m + 5) := Nat.fib_add_two
    rw [show m + 4 + 1 = m + 5 by omega, show m + 4 + 2 = m + 6 by omega] at *
    omega

end EnumeratingPerm1423Perm4123

section EnumeratingPerm3124Perm4123

private lemma card_fishburnAvoidingPos2_perm3124_perm4123_eq (m : ℕ) :
    (fishburnAvoidingPos2 (m + 4) [PatternPerm.perm3124, PatternPerm.perm4123]).card =
      (fishburnAvoiding (m + 2)
        [PatternPerm.perm321, PatternPerm.perm3124, PatternPerm.perm4123]).card + 1 := by
  let S := fishburnAvoidingPos2 (m + 4) [PatternPerm.perm3124, PatternPerm.perm4123]
  have hdi : ∀ ω ∈ S, (ω ⟨0, by omega⟩).val = 1 ∨ (ω ⟨0, by omega⟩).val = 2 := by
    intro ω hω
    have hmem := (mem_fishburnAvoidingPos2_of_lt (by omega)
      [PatternPerm.perm3124, PatternPerm.perm4123] ω).mp hω
    have h1 := hmem.2
    rw [mem_fishburnAvoiding_triple] at hmem
    exact val_zero_eq_one_or_two_of_perm321_perm4123 (by omega) hmem.1.2.1 hmem.1.2.2.2 h1
  have hpart := card_filter_eq_add_of_dichotomy S (fun ω ↦ (ω ⟨0, by omega⟩).val)
    1 2 (by omega) hdi
  have hc1 := card_filter_pos2_val_zero_eq_one (m + 2)
    [PatternPerm.perm3124, PatternPerm.perm4123]
    [PatternPerm.perm321, PatternPerm.perm3124, PatternPerm.perm4123]
    fun τ ↦ by
      rw [mem_fishburnAvoiding_triple, mem_fishburnAvoiding_triple,
        isFishburn_prependTwoOne_iff, avoidsPattern_prependTwoOne_perm321_iff,
        avoidsPattern_prependTwoOne_perm3124_iff, avoidsPattern_prependTwoOne_perm4123_iff]
  have hc2 : (S.filter fun ω ↦ (ω ⟨0, by omega⟩).val = 2).card = 1 := by
    refine card_filter_eq_one_of_eq S (fun ω ↦ (ω ⟨0, by omega⟩).val = 2)
      (threeOnePrefix (m + 1)) ?_ (threeOnePrefix_zero (m + 1)) ?_
    · rw [mem_fishburnAvoidingPos2_of_lt (by omega), mem_fishburnAvoiding_triple]
      exact ⟨⟨threeOnePrefix_isFishburn _, threeOnePrefix_avoids_perm321 _,
        threeOnePrefix_avoids_perm3124 _, threeOnePrefix_avoids_perm4123 _⟩,
        Fin.ext (threeOnePrefix_one (m + 1))⟩
    · intro ω hω h0
      have hmem := (mem_fishburnAvoidingPos2_of_lt (by omega)
        [PatternPerm.perm3124, PatternPerm.perm4123] ω).mp hω
      exact eq_threeOnePrefix_of_avoids_perm321_perm3124 m
        (mem_fishburnAvoiding_triple.mp hmem.1).2.1
        (mem_fishburnAvoiding_triple.mp hmem.1).2.2.1 h0 (congrArg Fin.val hmem.2)
  change S.card = _
  rw [hpart, hc1, hc2]

/-- For `1 ≤ n`, `|F_n(321, 3124, 4123)| = Nat.fib (n + 2) - 1`. -/
theorem thm_3124_4123 {n : ℕ} (hn : 1 ≤ n) :
    (fishburnAvoiding n [PatternPerm.perm321, PatternPerm.perm3124, PatternPerm.perm4123]).card =
      Nat.fib (n + 2) - 1 := by
  let c : ℕ → ℕ := fun k ↦
    (fishburnAvoiding k [PatternPerm.perm321, PatternPerm.perm3124, PatternPerm.perm4123]).card
  have hrec : ∀ m : ℕ, c (m + 4) = c (m + 3) + c (m + 2) + 1 := fun m ↦ by
    dsimp [c]
    rw [card_fishburnAvoiding_perm321_eq_add (by omega)
        [PatternPerm.perm3124, PatternPerm.perm4123],
      card_fishburnAvoidingPos1_succ_of_perm_zero_ne_zero (m + 3)
        [PatternPerm.perm3124, PatternPerm.perm4123] (fun σ hσ ↦ by
          rcases List.mem_cons.mp hσ with rfl | hσ'
          · decide
          · rw [List.mem_singleton.mp hσ']; decide),
      card_fishburnAvoidingPos2_perm3124_perm4123_eq m, add_assoc]
  have hall : ∀ k : ℕ, 1 ≤ k → c k = Nat.fib (k + 2) - 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      match k with
      | 0 => omega
      | 1 => decide
      | 2 => decide
      | 3 => decide
      | m + 4 =>
        have ih1 := ih (m + 3) (by omega) (by omega)
        have ih2 := ih (m + 2) (by omega) (by omega)
        rw [hrec m, ih1, ih2]
        have hpos1 : 1 ≤ Nat.fib (m + 5) := Nat.fib_pos.mpr (by omega)
        have hpos2 : 1 ≤ Nat.fib (m + 4) := Nat.fib_pos.mpr (by omega)
        have hfib : Nat.fib (m + 6) = Nat.fib (m + 4) + Nat.fib (m + 5) := Nat.fib_add_two
        rw [show m + 3 + 2 = m + 5 by omega, show m + 2 + 2 = m + 4 by omega,
          show m + 4 + 2 = m + 6 by omega]
        omega
  exact hall n hn

/-- For `2 ≤ n`, `|F_n^{(1)}(321, 3124, 4123)| = Nat.fib (n + 1) - 1`. -/
theorem card_fishburnAvoidingPos1_perm3124_perm4123 {n : ℕ} (hn : 2 ≤ n) :
    (fishburnAvoidingPos1 n [PatternPerm.perm3124, PatternPerm.perm4123]).card =
      Nat.fib (n + 1) - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 2 = (m + 1) + 1 by omega,
    card_fishburnAvoidingPos1_succ_of_perm_zero_ne_zero (m + 1)
      [PatternPerm.perm3124, PatternPerm.perm4123] (fun σ hσ ↦ by
        rcases List.mem_cons.mp hσ with rfl | hσ'
        · decide
        · rw [List.mem_singleton.mp hσ']; decide),
    thm_3124_4123 (by omega : 1 ≤ m + 1)]

/-- For `4 ≤ n`, `|F_n^{(2)}(321, 3124, 4123)| = Nat.fib n`. -/
theorem prop_3124_4123_2 {n : ℕ} (hn : 4 ≤ n) :
    (fishburnAvoidingPos2 n [PatternPerm.perm3124, PatternPerm.perm4123]).card = Nat.fib n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [card_fishburnAvoidingPos2_perm3124_perm4123_eq m,
    thm_3124_4123 (by omega : 1 ≤ m + 2), show m + 2 + 2 = m + 4 by omega]
  have hpos : 1 ≤ Nat.fib (m + 4) := Nat.fib_pos.mpr (by omega)
  omega

end EnumeratingPerm3124Perm4123

section NonVacuityWitnesses

/-- Concrete small-length verification and lower-bound sharpness witnesses on `Fin 3`, `Fin 4`,
and `Fin 5`. -/
theorem fib_second_witnesses :
    (fishburnAvoidingPos2 3 [PatternPerm.perm3124, PatternPerm.perm4123]).card = 2 ∧
      (fishburnAvoidingPos1 4 [PatternPerm.perm1423, PatternPerm.perm4123]).card = 3 ∧
      (fishburnAvoidingPos2 4 [PatternPerm.perm1423, PatternPerm.perm4123]).card = 4 ∧
      (fishburnAvoiding 4
          [PatternPerm.perm321, PatternPerm.perm1423, PatternPerm.perm4123]).card = 7 ∧
      (fishburnAvoidingPos1 4 [PatternPerm.perm3124, PatternPerm.perm4123]).card = 4 ∧
      (fishburnAvoidingPos2 4 [PatternPerm.perm3124, PatternPerm.perm4123]).card = 3 ∧
      (fishburnAvoiding 4
          [PatternPerm.perm321, PatternPerm.perm3124, PatternPerm.perm4123]).card = 7 ∧
      (fishburnAvoiding 5
          [PatternPerm.perm321, PatternPerm.perm1423, PatternPerm.perm4123]).card = 12 ∧
      (fishburnAvoiding 5
          [PatternPerm.perm321, PatternPerm.perm3124, PatternPerm.perm4123]).card = 12 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · rw [thm_1423_4123 (by omega)]; decide
  · rw [thm_3124_4123 (by omega)]; decide

end NonVacuityWitnesses

end Papers.arxiv_2302_13767
