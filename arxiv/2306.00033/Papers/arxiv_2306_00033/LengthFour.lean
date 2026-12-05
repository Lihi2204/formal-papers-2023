module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junyao Pan, Pengfei Guo, "Sign-Balanced
   Pattern-Avoiding Permutation Classes", arXiv:2306.00033 (v1), https://arxiv.org/abs/2306.00033.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00033.Preliminaries

/-!
# Length-Four Patterns and Proposition 3.5 (`{1234, 3214}` Orbit)

Canonical length-4 pattern constants, dihedral symmetry identities, explicit 4-index containment
and avoidance characterizations, and the full inductive proof of Proposition 3.5 (`{1234, 3214}`
and its symmetry orbit `{4321, 4123}`, `{4321, 2341}`, `{1234, 1432}`) from Section 3 of Junyao Pan
and Pengfei Guo, *Sign-Balanced Pattern-Avoiding Permutation Classes* (`arXiv:2306.00033v1`),
formalized under standard Lean axioms.

## Main declarations

- **Length-4 pattern constants and dihedral symmetries**: `perm1234`, `perm4321`, `perm3214`,
  `perm4312`, `perm2134`, `perm1324`, `perm4231`, monotone identifications
  (`perm1234_eq_increasingPerm`, `perm4321_eq_decreasingPerm`), dihedral `@[simp]` identities, and
  index characterizations (`containsPattern_perm1234_iff`, `avoidsPattern_perm1234_iff`,
  `containsPattern_perm3214_iff`, `avoidsPattern_perm3214_iff`, `containsPattern_perm1324_iff`,
  `avoidsPattern_perm1324_iff`, `avoidsPattern_perm1243_and_perm2143_iff`).
- **Proposition 3.5 (`{1234, 3214}` orbit)**: `isSignBalanced_avoidsAllFinset_perm1234_perm3214`,
  `isSignBalanced_avoidsAllFinset_perm4321_perm4123`,
  `isSignBalanced_avoidsAllFinset_perm4321_perm2341`,
  `isSignBalanced_avoidsAllFinset_perm1234_perm1432`, `prop35PatternPairs`,
  `isSignBalanced_of_mem_prop35PatternPairs`, and `isSignBalanced_avoidsPermFinset_prop35_orbit`.

## Source correspondence

Section 3 of `main.tex` (`arXiv:2306.00033v1`):
- `\label{pan3-7}` (Proposition 3.5, lines 264–277):
  `isSignBalanced_avoidsAllFinset_perm1234_perm3214`,
  `isSignBalanced_avoidsAllFinset_perm4321_perm4123`,
  `isSignBalanced_avoidsAllFinset_perm4321_perm2341`,
  `isSignBalanced_avoidsAllFinset_perm1234_perm1432`, `prop35PatternPairs`,
  `isSignBalanced_of_mem_prop35PatternPairs`, `isSignBalanced_avoidsPermFinset_prop35_orbit`.
-/

@[expose] public section

namespace Papers.arxiv_2306_00033

open Finset

/-! ### 1. Length-Four Pattern Constants, Dihedral Identities, and Index Characterizations -/

section LengthFourPatterns

/-- The permutation `1234` of size `4` (`0 ↦ 0, 1 ↦ 1, 2 ↦ 2, 3 ↦ 3`). -/
def perm1234 : PatternPerm := PatternPerm.ofList [1, 2, 3, 4] (by decide) (by decide) (by decide)
/-- The permutation `4321` of size `4` (`0 ↦ 3, 1 ↦ 2, 2 ↦ 1, 3 ↦ 0`). -/
def perm4321 : PatternPerm := PatternPerm.ofList [4, 3, 2, 1] (by decide) (by decide) (by decide)
/-- The permutation `3214` of size `4` (`0 ↦ 2, 1 ↦ 1, 2 ↦ 0, 3 ↦ 3`). -/
def perm3214 : PatternPerm := PatternPerm.ofList [3, 2, 1, 4] (by decide) (by decide) (by decide)
/-- The permutation `4312` of size `4` (`0 ↦ 3, 1 ↦ 2, 2 ↦ 0, 3 ↦ 1`). -/
def perm4312 : PatternPerm := PatternPerm.ofList [4, 3, 1, 2] (by decide) (by decide) (by decide)
/-- The permutation `2134` of size `4` (`0 ↦ 1, 1 ↦ 0, 2 ↦ 2, 3 ↦ 3`). -/
def perm2134 : PatternPerm := PatternPerm.ofList [2, 1, 3, 4] (by decide) (by decide) (by decide)
/-- The permutation `1324` of size `4` (`0 ↦ 0, 1 ↦ 2, 2 ↦ 1, 3 ↦ 3`). -/
def perm1324 : PatternPerm := PatternPerm.ofList [1, 3, 2, 4] (by decide) (by decide) (by decide)
/-- The permutation `4231` of size `4` (`0 ↦ 3, 1 ↦ 1, 2 ↦ 2, 3 ↦ 0`). -/
def perm4231 : PatternPerm := PatternPerm.ofList [4, 2, 3, 1] (by decide) (by decide) (by decide)

@[simp, grind =] theorem size_perm1234 : perm1234.size = 4 := rfl
@[simp, grind =] theorem size_perm4321 : perm4321.size = 4 := rfl
@[simp, grind =] theorem size_perm3214 : perm3214.size = 4 := rfl
@[simp, grind =] theorem size_perm4312 : perm4312.size = 4 := rfl
@[simp, grind =] theorem size_perm2134 : perm2134.size = 4 := rfl
@[simp, grind =] theorem size_perm1324 : perm1324.size = 4 := rfl
@[simp, grind =] theorem size_perm4231 : perm4231.size = 4 := rfl

/-- Identification of `perm1234` with the canonical increasing pattern of size `4`. -/
theorem perm1234_eq_increasingPerm : perm1234 = PatternPerm.increasingPerm 4 (by decide) := by
  decide
/-- Identification of `perm4321` with the canonical decreasing pattern of size `4`. -/
theorem perm4321_eq_decreasingPerm : perm4321 = PatternPerm.decreasingPerm 4 (by decide) := by
  decide

@[simp, grind =] theorem reverse_perm1234 : perm1234.reverse = perm4321 := by decide
@[simp, grind =] theorem complement_perm1234 : perm1234.complement = perm4321 := by decide
@[simp, grind =] theorem reverse_perm4321 : perm4321.reverse = perm1234 := by decide
@[simp, grind =] theorem complement_perm4321 : perm4321.complement = perm1234 := by decide
@[simp, grind =] theorem reverse_perm3214 : perm3214.reverse = PatternPerm.perm4123 := by decide
@[simp, grind =] theorem complement_perm3214 :
    perm3214.complement = PatternPerm.perm2341 := by decide
@[simp, grind =] theorem reverse_perm4123 : PatternPerm.perm4123.reverse = perm3214 := by decide
@[simp, grind =] theorem complement_perm4123 :
    PatternPerm.perm4123.complement = PatternPerm.perm1432 := by decide
@[simp, grind =] theorem complement_perm2341 :
    PatternPerm.perm2341.complement = perm3214 := by decide
@[simp, grind =] theorem complement_perm1432 :
    PatternPerm.perm1432.complement = PatternPerm.perm4123 := by decide
@[simp, grind =] theorem complement_perm1423 :
    PatternPerm.perm1423.complement = PatternPerm.perm4132 := by decide
@[simp, grind =] theorem complement_perm4132 :
    PatternPerm.perm4132.complement = PatternPerm.perm1423 := by decide
@[simp, grind =] theorem complement_perm3241 :
    PatternPerm.perm3241.complement = PatternPerm.perm2314 := by decide
@[simp, grind =] theorem complement_perm2314 :
    PatternPerm.perm2314.complement = PatternPerm.perm3241 := by decide
@[simp, grind =] theorem reverse_perm4132 :
    PatternPerm.perm4132.reverse = PatternPerm.perm2314 := by decide
@[simp, grind =] theorem reverse_perm2314 :
    PatternPerm.perm2314.reverse = PatternPerm.perm4132 := by decide
@[simp, grind =] theorem complement_perm1243 :
    PatternPerm.perm1243.complement = perm4312 := by decide
@[simp, grind =] theorem complement_perm4312 :
    perm4312.complement = PatternPerm.perm1243 := by decide
@[simp, grind =] theorem reverse_perm4312 : perm4312.reverse = perm2134 := by decide
@[simp, grind =] theorem reverse_perm2134 : perm2134.reverse = perm4312 := by decide
@[simp, grind =] theorem complement_perm3421 :
    PatternPerm.perm3421.complement = perm2134 := by decide
@[simp, grind =] theorem complement_perm2134 :
    perm2134.complement = PatternPerm.perm3421 := by decide
@[simp, grind =] theorem reverse_perm1324 : perm1324.reverse = perm4231 := by decide
@[simp, grind =] theorem reverse_perm4231 : perm4231.reverse = perm1324 := by decide
@[simp, grind =] theorem complement_perm1324 : perm1324.complement = perm4231 := by decide
@[simp, grind =] theorem complement_perm4231 : perm4231.complement = perm1324 := by decide

private def pos4 {α : Type*} (a b c d : α) : Fin 4 → α
  | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d

private lemma strictMono_fin4_iff {α : Type*} [Preorder α] (f : Fin 4 → α) :
    StrictMono f ↔ f 0 < f 1 ∧ f 1 < f 2 ∧ f 2 < f 3 := by
  rw [Fin.strictMono_iff_lt_succ]
  exact ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma not_exists_quad {α : Type*} [LT α] {P : α → α → α → α → Prop} :
    (¬ ∃ i j k l : α, i < j ∧ j < k ∧ k < l ∧ P i j k l) ↔
      ∀ i j k l : α, i < j → j < k → k < l → ¬ P i j k l :=
  ⟨fun h i j k l hij hjk hkl hp ↦ h ⟨i, j, k, l, hij, hjk, hkl, hp⟩,
   fun h ⟨i, j, k, l, hij, hjk, hkl, hp⟩ ↦ h i j k l hij hjk hkl hp⟩

private lemma containsPattern_of_perm4 {n : ℕ} (ω : Equiv.Perm (Fin n)) (σ : PatternPerm)
    (hsz : σ.size = 4) (u v w z : Fin 4)
    (hu : (σ.perm (u.cast hsz.symm)).val = 0) (hv : (σ.perm (v.cast hsz.symm)).val = 1)
    (hw : (σ.perm (w.cast hsz.symm)).val = 2) (hz : (σ.perm (z.cast hsz.symm)).val = 3) :
    ω.ContainsPattern σ ↔
      ∃ a b c d : Fin n, a < b ∧ b < c ∧ c < d ∧
        ω (pos4 a b c d u) < ω (pos4 a b c d v) ∧
        ω (pos4 a b c d v) < ω (pos4 a b c d w) ∧
        ω (pos4 a b c d w) < ω (pos4 a b c d z) := by
  cases σ with
  | mk m hm p =>
    dsimp only at hsz hu hv hw hz; subst hsz
    have hu' : p u = 0 := Fin.ext hu; have hv' : p v = 1 := Fin.ext hv
    have hw' : p w = 2 := Fin.ext hw; have hz' : p z = 3 := Fin.ext hz
    have h0 : p.symm 0 = u := (Equiv.symm_apply_eq p).mpr hu'.symm
    have h1 : p.symm 1 = v := (Equiv.symm_apply_eq p).mpr hv'.symm
    have h2 : p.symm 2 = w := (Equiv.symm_apply_eq p).mpr hw'.symm
    have h3 : p.symm 3 = z := (Equiv.symm_apply_eq p).mpr hz'.symm
    rw [Equiv.Perm.containsPattern_iff_exists_orderEmbedding]
    constructor
    · rintro ⟨e, hiso⟩
      have hpos : ∀ t : Fin 4, pos4 (e 0) (e 1) (e 2) (e 3) t = e t := fun t ↦ by
        fin_cases t <;> rfl
      refine ⟨e 0, e 1, e 2, e 3, e.strictMono (by decide : (0 : Fin 4) < 1),
        e.strictMono (by decide : (1 : Fin 4) < 2), e.strictMono (by decide : (2 : Fin 4) < 3),
        ?_, ?_, ?_⟩
      · rw [hpos, hpos, (isOrderIsomorphic_def _ _).mp hiso u v]
        change p u < p v; rw [hu', hv']; decide
      · rw [hpos, hpos, (isOrderIsomorphic_def _ _).mp hiso v w]
        change p v < p w; rw [hv', hw']; decide
      · rw [hpos, hpos, (isOrderIsomorphic_def _ _).mp hiso w z]
        change p w < p z; rw [hw', hz']; decide
    · rintro ⟨a, b, c, d, hab, hbc, hcd, huv, hvw, hwz⟩
      have hsm : StrictMono (fun x : Fin 4 ↦ ω (pos4 a b c d (p.symm x))) :=
        (strictMono_fin4_iff _).mpr
          ⟨by simpa [h0, h1] using huv, by simpa [h1, h2] using hvw, by simpa [h2, h3] using hwz⟩
      refine ⟨OrderEmbedding.ofStrictMono (pos4 a b c d)
          ((strictMono_fin4_iff (pos4 a b c d)).mpr ⟨hab, hbc, hcd⟩),
        (isOrderIsomorphic_def _ _).mpr fun x y ↦ ?_⟩
      simpa only [OrderEmbedding.coe_ofStrictMono, Equiv.symm_apply_apply] using
        hsm.lt_iff_lt (a := p x) (b := p y)

theorem containsPattern_perm1234_iff {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    ω.ContainsPattern perm1234 ↔
      ∃ a b c d : Fin n, a < b ∧ b < c ∧ c < d ∧ ω a < ω b ∧ ω b < ω c ∧ ω c < ω d :=
  containsPattern_of_perm4 ω perm1234 rfl 0 1 2 3 rfl rfl rfl rfl

theorem avoidsPattern_perm1234_iff {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    ω.AvoidsPattern perm1234 ↔
      ∀ a b c d : Fin n, a < b → b < c → c < d → ¬ (ω a < ω b ∧ ω b < ω c ∧ ω c < ω d) :=
  (Equiv.Perm.avoidsPattern_iff _ _).trans
    ((containsPattern_perm1234_iff ω).not.trans not_exists_quad)

theorem containsPattern_perm3214_iff {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    ω.ContainsPattern perm3214 ↔
      ∃ a b c d : Fin n, a < b ∧ b < c ∧ c < d ∧ ω c < ω b ∧ ω b < ω a ∧ ω a < ω d :=
  containsPattern_of_perm4 ω perm3214 rfl 2 1 0 3 rfl rfl rfl rfl

theorem avoidsPattern_perm3214_iff {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    ω.AvoidsPattern perm3214 ↔
      ∀ a b c d : Fin n, a < b → b < c → c < d → ¬ (ω c < ω b ∧ ω b < ω a ∧ ω a < ω d) :=
  (Equiv.Perm.avoidsPattern_iff _ _).trans
    ((containsPattern_perm3214_iff ω).not.trans not_exists_quad)

theorem containsPattern_perm1324_iff {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    ω.ContainsPattern perm1324 ↔
      ∃ a b c d : Fin n, a < b ∧ b < c ∧ c < d ∧ ω a < ω c ∧ ω c < ω b ∧ ω b < ω d :=
  containsPattern_of_perm4 ω perm1324 rfl 0 2 1 3 rfl rfl rfl rfl

theorem avoidsPattern_perm1324_iff {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    ω.AvoidsPattern perm1324 ↔
      ∀ a b c d : Fin n, a < b → b < c → c < d → ¬ (ω a < ω c ∧ ω c < ω b ∧ ω b < ω d) :=
  (Equiv.Perm.avoidsPattern_iff _ _).trans
    ((containsPattern_perm1324_iff ω).not.trans not_exists_quad)

theorem containsPattern_perm1243_or_perm2143_iff {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    ω.ContainsPattern PatternPerm.perm1243 ∨ ω.ContainsPattern PatternPerm.perm2143 ↔
      ∃ a b c d : Fin n, a < b ∧ b < c ∧ c < d ∧ ω a < ω d ∧ ω b < ω d ∧ ω d < ω c := by
  rw [Equiv.Perm.containsPattern_perm1243_iff, Equiv.Perm.containsPattern_perm2143_iff]
  constructor
  · rintro (⟨a, b, c, d, hab, hbc, hcd, h1, h2, h3⟩ | ⟨a, b, c, d, hab, hbc, hcd, h1, h2, h3⟩)
    · exact ⟨a, b, c, d, hab, hbc, hcd, h1.trans h2, h2, h3⟩
    · exact ⟨a, b, c, d, hab, hbc, hcd, h2, h1.trans h2, h3⟩
  · rintro ⟨a, b, c, d, hab, hbc, hcd, had, hbd, hdc⟩
    rcases lt_or_gt_of_ne (ω.injective.ne hab.ne) with hlt | hgt
    · exact Or.inl ⟨a, b, c, d, hab, hbc, hcd, hlt, hbd, hdc⟩
    · exact Or.inr ⟨a, b, c, d, hab, hbc, hcd, hgt, had, hdc⟩

theorem avoidsPattern_perm1243_and_perm2143_iff {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    (ω.AvoidsPattern PatternPerm.perm1243 ∧ ω.AvoidsPattern PatternPerm.perm2143) ↔
      ∀ a b c d : Fin n, a < b → b < c → c < d → ¬ (ω a < ω d ∧ ω b < ω d ∧ ω d < ω c) := by
  rw [Equiv.Perm.avoidsPattern_iff, Equiv.Perm.avoidsPattern_iff, ← not_or,
    containsPattern_perm1243_or_perm2143_iff]
  exact not_exists_quad

end LengthFourPatterns

/-! ### 2. Proposition 3.5: The `{1234, 3214}` Orbit -/

section Proposition35

private lemma deleteMax_avoidsPattern {n : ℕ} {μ : Equiv.Perm (Fin (n + 1))} {σ : PatternPerm}
    (hμ : μ.AvoidsPattern σ) : (Equiv.Perm.deleteMax μ).AvoidsPattern σ := by
  rw [Equiv.Perm.avoidsPattern_iff, Equiv.Perm.containsPattern_iff_exists_orderEmbedding] at hμ ⊢
  rintro ⟨e, hiso⟩
  let m := μ.symm (Fin.last n)
  refine hμ ⟨e.trans (Fin.succAboveOrderEmb m), (isOrderIsomorphic_def _ _).mpr fun a b ↦ ?_⟩
  change μ (m.succAbove (e a)) < μ (m.succAbove (e b)) ↔ σ.perm a < σ.perm b
  rw [← Equiv.Perm.castSucc_deleteMax, ← Equiv.Perm.castSucc_deleteMax,
    Fin.castSucc_lt_castSucc_iff]
  exact (isOrderIsomorphic_def _ _).mp hiso a b

private lemma avoidsPattern_of_insertMax {n : ℕ} {π : Equiv.Perm (Fin n)} {i : Fin (n + 1)}
    {σ : PatternPerm} (h : (Equiv.Perm.insertMax π i).AvoidsPattern σ) : π.AvoidsPattern σ := by
  simpa only [Equiv.Perm.deleteMax_insertMax] using deleteMax_avoidsPattern h

private lemma mem_avoidsAllFinset_of_insertMax {n : ℕ} {π : Equiv.Perm (Fin n)}
    {i : Fin (n + 1)} {R : Finset PatternPerm}
    (h : Equiv.Perm.insertMax π i ∈ avoidsAllFinset (n + 1) R) : π ∈ avoidsAllFinset n R :=
  mem_avoidsAllFinset.mpr fun σ hσ ↦ avoidsPattern_of_insertMax ((mem_avoidsAllFinset.mp h) σ hσ)

private lemma fiberMaxPos_perm1234_perm3214_eq_empty {k : ℕ} {i : Fin (k + 1)} (hi : 5 ≤ i.val) :
    fiberMaxPos (avoidsAllFinset (k + 1) {perm1234, perm3214}) i = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro μ hμ
  obtain ⟨hμS, hμi⟩ := mem_fiberMaxPos.mp hμ
  have h1234 := (avoidsPattern_perm1234_iff μ).mp ((mem_avoidsAllFinset.mp hμS) perm1234 (by simp))
  have h3214 := (avoidsPattern_perm3214_iff μ).mp ((mem_avoidsAllFinset.mp hμS) perm3214 (by simp))
  let f : Fin 5 → Fin (k + 1) := fun t ↦ ⟨t.val, by omega⟩
  have hf_lt : ∀ t : Fin 5, f t < i := fun t ↦ Fin.lt_def.mpr (by dsimp [f]; omega)
  have hf_inj : Function.Injective f := fun t₁ t₂ h ↦ Fin.ext (by
    have hval := congrArg Fin.val h; dsimp [f] at hval; exact hval)
  let σp : Equiv.Perm (Fin 5) :=
    (PatternPerm.ofTuple (by decide : 0 < 5) (fun t ↦ μ (f t)) (μ.injective.comp hf_inj)).perm
  have hiso : IsOrderIsomorphic σp (fun t ↦ μ (f t)) :=
    PatternPerm.isOrderIsomorphic_ofTuple (by decide : 0 < 5) (fun t ↦ μ (f t))
      (μ.injective.comp hf_inj)
  have hval_lt : ∀ t : Fin 5, μ (f t) < μ i := fun t ↦ by
    rw [hμi]; exact lt_of_le_of_ne (Fin.le_last _)
      (fun h ↦ (hf_lt t).ne (μ.injective (h.trans hμi.symm)))
  have hle5 : 2 * 2 + 1 ≤ 5 := by decide
  rcases containsPattern_increasingPerm_or_decreasingPerm (m := 2) (k := 2) hle5 σp with
    h | h
  · rw [show PatternPerm.increasingPerm 3 (by decide) = PatternPerm.perm123 from rfl,
      Equiv.Perm.containsPattern_perm123_iff] at h
    obtain ⟨a, b, c, hab, hbc, h1, h2⟩ := h
    exact h1234 (f a) (f b) (f c) i hab hbc (hf_lt c)
      ⟨(hiso a b).mp h1, (hiso b c).mp h2, hval_lt c⟩
  · rw [show PatternPerm.decreasingPerm 3 (by decide) = PatternPerm.perm321 from rfl,
      Equiv.Perm.containsPattern_perm321_iff] at h
    obtain ⟨a, b, c, hab, hbc, h1, h2⟩ := h
    exact h3214 (f a) (f b) (f c) i hab hbc (hf_lt c)
      ⟨(hiso c b).mp h1, (hiso b a).mp h2, hval_lt a⟩

private lemma insertMax_avoids_perm1234_perm3214_iff {k : ℕ} {i : Fin (k + 1)} (hi : i.val ≤ 2)
    (π : Equiv.Perm (Fin k)) :
    Equiv.Perm.insertMax π i ∈ avoidsAllFinset (k + 1) {perm1234, perm3214} ↔
      π ∈ avoidsAllFinset k {perm1234, perm3214} := by
  refine ⟨mem_avoidsAllFinset_of_insertMax, fun hπ ↦ ?_⟩
  have h1234 := (avoidsPattern_perm1234_iff π).mp ((mem_avoidsAllFinset.mp hπ) perm1234 (by simp))
  have h3214 := (avoidsPattern_perm3214_iff π).mp ((mem_avoidsAllFinset.mp hπ) perm3214 (by simp))
  have hneq : ∀ a b c d : Fin (k + 1), a < b → b < c → c < d →
      Equiv.Perm.insertMax π i a < Equiv.Perm.insertMax π i d →
      Equiv.Perm.insertMax π i b < Equiv.Perm.insertMax π i d →
      Equiv.Perm.insertMax π i c < Equiv.Perm.insertMax π i d →
      a ≠ i ∧ b ≠ i ∧ c ≠ i ∧ d ≠ i := fun a b c d hab hbc hcd had hbd hcd' ↦ by
    refine ⟨fun ha ↦ ?_, fun hb ↦ ?_, fun hc ↦ ?_, fun hd ↦ ?_⟩
    · subst ha; rw [Equiv.Perm.insertMax_apply_self] at had
      exact not_lt_of_ge (Fin.le_last _) had
    · subst hb; rw [Equiv.Perm.insertMax_apply_self] at hbd
      exact not_lt_of_ge (Fin.le_last _) hbd
    · subst hc; rw [Equiv.Perm.insertMax_apply_self] at hcd'
      exact not_lt_of_ge (Fin.le_last _) hcd'
    · subst hd
      have h1 : a.val < b.val := hab; have h2 : b.val < c.val := hbc; have h3 : c.val < d.val := hcd
      omega
  rw [mem_avoidsAllFinset]
  intro σ hσ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
  rcases hσ with rfl | rfl
  · rw [avoidsPattern_perm1234_iff]
    intro a b c d hab hbc hcd ⟨h1, h2, h3⟩
    obtain ⟨hai, hbi, hci, hdi⟩ :=
      hneq a b c d hab hbc hcd (h1.trans (h2.trans h3)) (h2.trans h3) h3
    obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq hai
    obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hbi
    obtain ⟨c', rfl⟩ := Fin.exists_succAbove_eq hci
    obtain ⟨d', rfl⟩ := Fin.exists_succAbove_eq hdi
    simp only [Equiv.Perm.insertMax_apply_succAbove, Fin.castSucc_lt_castSucc_iff] at h1 h2 h3
    exact h1234 a' b' c' d' (Fin.succAbove_lt_succAbove_iff.mp hab)
      (Fin.succAbove_lt_succAbove_iff.mp hbc) (Fin.succAbove_lt_succAbove_iff.mp hcd) ⟨h1, h2, h3⟩
  · rw [avoidsPattern_perm3214_iff]
    intro a b c d hab hbc hcd ⟨h1, h2, h3⟩
    obtain ⟨hai, hbi, hci, hdi⟩ :=
      hneq a b c d hab hbc hcd h3 (h2.trans h3) (h1.trans (h2.trans h3))
    obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq hai
    obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hbi
    obtain ⟨c', rfl⟩ := Fin.exists_succAbove_eq hci
    obtain ⟨d', rfl⟩ := Fin.exists_succAbove_eq hdi
    simp only [Equiv.Perm.insertMax_apply_succAbove, Fin.castSucc_lt_castSucc_iff] at h1 h2 h3
    exact h3214 a' b' c' d' (Fin.succAbove_lt_succAbove_iff.mp hab)
      (Fin.succAbove_lt_succAbove_iff.mp hbc) (Fin.succAbove_lt_succAbove_iff.mp hcd) ⟨h1, h2, h3⟩

private lemma insertMax_three_avoids_perm1234_perm3214_iff {m : ℕ} (hm : 3 ≤ m)
    {π : Equiv.Perm (Fin (m + 1))} (hπ : π ∈ avoidsAllFinset (m + 1) {perm1234, perm3214}) :
    Equiv.Perm.insertMax π ⟨3, by omega⟩ ∈ avoidsAllFinset (m + 2) {perm1234, perm3214} ↔
      ¬ ((π ⟨0, by omega⟩ < π ⟨1, by omega⟩ ∧ π ⟨1, by omega⟩ < π ⟨2, by omega⟩) ∨
        (π ⟨2, by omega⟩ < π ⟨1, by omega⟩ ∧ π ⟨1, by omega⟩ < π ⟨0, by omega⟩)) := by
  let i3 : Fin (m + 2) := ⟨3, by omega⟩
  let j0 : Fin (m + 1) := ⟨0, by omega⟩
  let j1 : Fin (m + 1) := ⟨1, by omega⟩
  let j2 : Fin (m + 1) := ⟨2, by omega⟩
  have h1234 := (avoidsPattern_perm1234_iff π).mp ((mem_avoidsAllFinset.mp hπ) perm1234 (by simp))
  have h3214 := (avoidsPattern_perm3214_iff π).mp ((mem_avoidsAllFinset.mp hπ) perm3214 (by simp))
  have hsucc0 : i3.succAbove j0 = ⟨0, by omega⟩ :=
    Fin.succAbove_of_castSucc_lt i3 j0 (Fin.lt_def.mpr (by
      have hj0v : j0.val = 0 := rfl; have hi3v : i3.val = 3 := rfl; simp [hj0v, hi3v]))
  have hsucc1 : i3.succAbove j1 = ⟨1, by omega⟩ :=
    Fin.succAbove_of_castSucc_lt i3 j1 (Fin.lt_def.mpr (by
      have hj1v : j1.val = 1 := rfl; have hi3v : i3.val = 3 := rfl; simp [hj1v, hi3v]))
  have hsucc2 : i3.succAbove j2 = ⟨2, by omega⟩ :=
    Fin.succAbove_of_castSucc_lt i3 j2 (Fin.lt_def.mpr (by
      have hj2v : j2.val = 2 := rfl; have hi3v : i3.val = 3 := rfl; simp [hj2v, hi3v]))
  have hi_ne_last : ∀ a b c d : Fin (m + 2), a < b → b < c → c < d →
      Equiv.Perm.insertMax π i3 a < Equiv.Perm.insertMax π i3 d →
      Equiv.Perm.insertMax π i3 b < Equiv.Perm.insertMax π i3 d →
      Equiv.Perm.insertMax π i3 c < Equiv.Perm.insertMax π i3 d →
      a ≠ i3 ∧ b ≠ i3 ∧ c ≠ i3 := by
    intro a b c d _ _ _ had hbd hcd
    refine ⟨fun ha ↦ ?_, fun hb ↦ ?_, fun hc ↦ ?_⟩
    · subst ha; rw [Equiv.Perm.insertMax_apply_self] at had
      exact not_lt_of_ge (Fin.le_last _) had
    · subst hb; rw [Equiv.Perm.insertMax_apply_self] at hbd
      exact not_lt_of_ge (Fin.le_last _) hbd
    · subst hc; rw [Equiv.Perm.insertMax_apply_self] at hcd
      exact not_lt_of_ge (Fin.le_last _) hcd
  constructor
  · intro hμ hbad
    rcases hbad with ⟨h01, h12⟩ | ⟨h21, h10⟩
    · have h1 := (avoidsPattern_perm1234_iff _).mp ((mem_avoidsAllFinset.mp hμ) perm1234 (by simp))
      refine h1 (i3.succAbove j0) (i3.succAbove j1) (i3.succAbove j2) i3 ?_ ?_ ?_ ⟨?_, ?_, ?_⟩
      · rw [hsucc0, hsucc1]; exact Fin.lt_def.mpr (by dsimp only; exact Nat.zero_lt_one)
      · rw [hsucc1, hsucc2]; exact Fin.lt_def.mpr (by dsimp only; exact Nat.one_lt_two)
      · rw [hsucc2]; exact Fin.lt_def.mpr (by dsimp [i3]; omega)
      · rw [Equiv.Perm.insertMax_apply_succAbove, Equiv.Perm.insertMax_apply_succAbove,
          Fin.castSucc_lt_castSucc_iff]; exact h01
      · rw [Equiv.Perm.insertMax_apply_succAbove, Equiv.Perm.insertMax_apply_succAbove,
          Fin.castSucc_lt_castSucc_iff]; exact h12
      · rw [Equiv.Perm.insertMax_apply_succAbove, Equiv.Perm.insertMax_apply_self]
        exact Fin.castSucc_lt_last _
    · have h3 := (avoidsPattern_perm3214_iff _).mp ((mem_avoidsAllFinset.mp hμ) perm3214 (by simp))
      refine h3 (i3.succAbove j0) (i3.succAbove j1) (i3.succAbove j2) i3 ?_ ?_ ?_ ⟨?_, ?_, ?_⟩
      · rw [hsucc0, hsucc1]; exact Fin.lt_def.mpr (by dsimp only; exact Nat.zero_lt_one)
      · rw [hsucc1, hsucc2]; exact Fin.lt_def.mpr (by dsimp only; exact Nat.one_lt_two)
      · rw [hsucc2]; exact Fin.lt_def.mpr (by dsimp [i3]; omega)
      · rw [Equiv.Perm.insertMax_apply_succAbove, Equiv.Perm.insertMax_apply_succAbove,
          Fin.castSucc_lt_castSucc_iff]; exact h21
      · rw [Equiv.Perm.insertMax_apply_succAbove, Equiv.Perm.insertMax_apply_succAbove,
          Fin.castSucc_lt_castSucc_iff]; exact h10
      · rw [Equiv.Perm.insertMax_apply_succAbove, Equiv.Perm.insertMax_apply_self]
        exact Fin.castSucc_lt_last _
  · intro hnot
    rw [mem_avoidsAllFinset]
    intro σ hσ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
    have hforce : ∀ a b c d : Fin (m + 2), a < b → b < c → c < d → d = i3 →
        a = i3.succAbove j0 ∧ b = i3.succAbove j1 ∧ c = i3.succAbove j2 := by
      intro a b c d hab hbc hcd hd; subst hd
      have h1 : a.val < b.val := hab; have h2 : b.val < c.val := hbc
      have h3 : c.val < 3 := hcd
      have ha : a.val = 0 := by omega
      have hb : b.val = 1 := by omega
      have hc : c.val = 2 := by omega
      exact ⟨Fin.ext (by rw [hsucc0]; exact ha), Fin.ext (by rw [hsucc1]; exact hb),
        Fin.ext (by rw [hsucc2]; exact hc)⟩
    rcases hσ with rfl | rfl
    · rw [avoidsPattern_perm1234_iff]
      intro a b c d hab hbc hcd ⟨h1, h2, h3⟩
      obtain ⟨hai, hbi, hci⟩ :=
        hi_ne_last a b c d hab hbc hcd (h1.trans (h2.trans h3)) (h2.trans h3) h3
      by_cases hdi : d = i3
      · obtain ⟨rfl, rfl, rfl⟩ := hforce a b c d hab hbc hcd hdi
        rw [Equiv.Perm.insertMax_apply_succAbove, Equiv.Perm.insertMax_apply_succAbove,
          Fin.castSucc_lt_castSucc_iff] at h1 h2
        exact hnot (Or.inl ⟨h1, h2⟩)
      · obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq hai
        obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hbi
        obtain ⟨c', rfl⟩ := Fin.exists_succAbove_eq hci
        obtain ⟨d', rfl⟩ := Fin.exists_succAbove_eq hdi
        rw [Equiv.Perm.insertMax_apply_succAbove, Equiv.Perm.insertMax_apply_succAbove,
          Fin.castSucc_lt_castSucc_iff] at h1 h2 h3
        exact h1234 a' b' c' d' (Fin.succAbove_lt_succAbove_iff.mp hab)
          (Fin.succAbove_lt_succAbove_iff.mp hbc) (Fin.succAbove_lt_succAbove_iff.mp hcd)
          ⟨h1, h2, h3⟩
    · rw [avoidsPattern_perm3214_iff]
      intro a b c d hab hbc hcd ⟨h1, h2, h3⟩
      obtain ⟨hai, hbi, hci⟩ :=
        hi_ne_last a b c d hab hbc hcd h3 (h2.trans h3) (h1.trans (h2.trans h3))
      by_cases hdi : d = i3
      · obtain ⟨rfl, rfl, rfl⟩ := hforce a b c d hab hbc hcd hdi
        rw [Equiv.Perm.insertMax_apply_succAbove, Equiv.Perm.insertMax_apply_succAbove,
          Fin.castSucc_lt_castSucc_iff] at h1 h2
        exact hnot (Or.inr ⟨h1, h2⟩)
      · obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq hai
        obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hbi
        obtain ⟨c', rfl⟩ := Fin.exists_succAbove_eq hci
        obtain ⟨d', rfl⟩ := Fin.exists_succAbove_eq hdi
        rw [Equiv.Perm.insertMax_apply_succAbove, Equiv.Perm.insertMax_apply_succAbove,
          Fin.castSucc_lt_castSucc_iff] at h1 h2 h3
        exact h3214 a' b' c' d' (Fin.succAbove_lt_succAbove_iff.mp hab)
          (Fin.succAbove_lt_succAbove_iff.mp hbc) (Fin.succAbove_lt_succAbove_iff.mp hcd)
          ⟨h1, h2, h3⟩

private lemma eq_last_of_lt_lt_avoids_perm1234 {m : ℕ} (hm : 3 ≤ m)
    {π : Equiv.Perm (Fin (m + 1))} (hπ : π.AvoidsPattern perm1234)
    (h01 : π ⟨0, by omega⟩ < π ⟨1, by omega⟩) (h12 : π ⟨1, by omega⟩ < π ⟨2, by omega⟩) :
    π ⟨2, by omega⟩ = Fin.last m := by
  let j0 : Fin (m + 1) := ⟨0, by omega⟩
  let j1 : Fin (m + 1) := ⟨1, by omega⟩
  let j2 : Fin (m + 1) := ⟨2, by omega⟩
  let u := π.symm (Fin.last m)
  have hu : π u = Fin.last m := π.apply_symm_apply _
  by_contra hne
  have huj2 : u ≠ j2 := fun h ↦ hne (congrArg π h |>.symm.trans hu)
  have hu_ge : 3 ≤ u.val := by
    by_contra hlt
    have hcases : u = j0 ∨ u = j1 := by
      have : u.val < 3 := by omega
      have hne' : u.val ≠ 2 := fun h ↦ huj2 (Fin.ext h)
      rcases (show u.val = 0 ∨ u.val = 1 by omega) with h0 | h1
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Fin.ext h1)
    rcases hcases with h0 | h1
    · rw [h0] at hu; exact not_lt_of_ge (Fin.le_last _) (hu ▸ h01)
    · rw [h1] at hu; exact not_lt_of_ge (Fin.le_last _) (hu ▸ h12)
  exact (avoidsPattern_perm1234_iff π).mp hπ j0 j1 j2 u (Fin.lt_def.mpr (by dsimp [j0, j1]; omega))
    (Fin.lt_def.mpr (by dsimp [j1, j2]; omega)) (Fin.lt_def.mpr (by dsimp [j2]; omega))
    ⟨h01, h12, hu ▸ lt_of_le_of_ne (Fin.le_last _) (fun h ↦ huj2 (π.injective (hu.trans h.symm)))⟩

private lemma eq_last_of_gt_gt_avoids_perm3214 {m : ℕ} (hm : 3 ≤ m)
    {π : Equiv.Perm (Fin (m + 1))} (hπ : π.AvoidsPattern perm3214)
    (h21 : π ⟨2, by omega⟩ < π ⟨1, by omega⟩) (h10 : π ⟨1, by omega⟩ < π ⟨0, by omega⟩) :
    π ⟨0, by omega⟩ = Fin.last m := by
  let j0 : Fin (m + 1) := ⟨0, by omega⟩
  let j1 : Fin (m + 1) := ⟨1, by omega⟩
  let j2 : Fin (m + 1) := ⟨2, by omega⟩
  let u := π.symm (Fin.last m)
  have hu : π u = Fin.last m := π.apply_symm_apply _
  by_contra hne
  have huj0 : u ≠ j0 := fun h ↦ hne (congrArg π h |>.symm.trans hu)
  have hu_ge : 3 ≤ u.val := by
    by_contra hlt
    have hcases : u = j1 ∨ u = j2 := by
      have : u.val < 3 := by omega
      have hne' : u.val ≠ 0 := fun h ↦ huj0 (Fin.ext h)
      rcases (show u.val = 1 ∨ u.val = 2 by omega) with h1 | h2
      · exact Or.inl (Fin.ext h1)
      · exact Or.inr (Fin.ext h2)
    rcases hcases with h1 | h2
    · rw [h1] at hu; exact not_lt_of_ge (Fin.le_last _) (hu ▸ h10)
    · rw [h2] at hu; exact not_lt_of_ge (Fin.le_last _) (hu ▸ (h21.trans h10))
  exact (avoidsPattern_perm3214_iff π).mp hπ j0 j1 j2 u (Fin.lt_def.mpr (by dsimp [j0, j1]; omega))
    (Fin.lt_def.mpr (by dsimp [j1, j2]; omega)) (Fin.lt_def.mpr (by dsimp [j2]; omega))
    ⟨h21, h10, hu ▸ lt_of_le_of_ne (Fin.le_last _) (fun h ↦ huj0 (π.injective (hu.trans h.symm)))⟩

private lemma isSignBalanced_fiberFour_perm1234_perm3214 {m : ℕ} (hm : 3 ≤ m)
    (ihm : IsSignBalanced (avoidsAllFinset m {perm1234, perm3214}))
    (ihm1 : IsSignBalanced (avoidsAllFinset (m + 1) {perm1234, perm3214})) :
    IsSignBalanced (fiberMaxPos (avoidsAllFinset (m + 2) {perm1234, perm3214})
      ⟨3, by omega⟩) := by
  let S := avoidsAllFinset (m + 2) {perm1234, perm3214}
  let Sm1 := avoidsAllFinset (m + 1) {perm1234, perm3214}
  let Sm := avoidsAllFinset m {perm1234, perm3214}
  let i3 : Fin (m + 2) := ⟨3, by omega⟩
  let j0 : Fin (m + 1) := ⟨0, by omega⟩
  let j1 : Fin (m + 1) := ⟨1, by omega⟩
  let j2 : Fin (m + 1) := ⟨2, by omega⟩
  let k0 : Fin m := ⟨0, by omega⟩
  let k1 : Fin m := ⟨1, by omega⟩
  let A4 : Finset (Equiv.Perm (Fin (m + 2))) := Sm1.image (fun π ↦ Equiv.Perm.insertMax π i3)
  have hA4 : IsSignBalanced A4 := (isSignBalanced_image_insertMax_iff i3 Sm1).mpr ihm1
  let f4 : Equiv.Perm (Fin m) → Equiv.Perm (Fin (m + 2)) := fun ρ ↦
    if ρ k1 < ρ k0 then
      Equiv.Perm.insertMax (Equiv.Perm.insertMax ρ j0) i3
    else
      Equiv.Perm.insertMax (Equiv.Perm.insertMax ρ j2) i3
  let BC4 : Finset (Equiv.Perm (Fin (m + 2))) := Sm.image f4
  have hf4_inj : Function.Injective f4 := by
    intro ρ₁ ρ₂ heq
    dsimp only [f4] at heq
    split_ifs at heq with h1 h2 h2
    · exact insertMax_injective j0 (insertMax_injective i3 heq)
    · have h0 := DFunLike.congr_fun (insertMax_injective i3 heq) j0
      rw [Equiv.Perm.insertMax_apply_self, show j0 = j2.succAbove k0 from
        (Fin.succAbove_of_castSucc_lt j2 k0 (Fin.lt_def.mpr (by dsimp [j2, k0]; omega))).symm,
        Equiv.Perm.insertMax_apply_succAbove] at h0
      exact absurd h0.symm (Fin.castSucc_ne_last _)
    · have h0 := DFunLike.congr_fun (insertMax_injective i3 heq) j0
      rw [Equiv.Perm.insertMax_apply_self, show j0 = j2.succAbove k0 from
        (Fin.succAbove_of_castSucc_lt j2 k0 (Fin.lt_def.mpr (by dsimp [j2, k0]; omega))).symm,
        Equiv.Perm.insertMax_apply_succAbove] at h0
      exact absurd h0 (Fin.castSucc_ne_last _)
    · exact insertMax_injective j2 (insertMax_injective i3 heq)
  have hf4_sign : ∀ ρ ∈ Sm, Equiv.Perm.sign (f4 ρ) = 1 * Equiv.Perm.sign ρ := fun ρ _ ↦ by
    dsimp only [f4]
    split_ifs
    · rw [sign_insertMax, sign_insertMax, ← mul_assoc, ← pow_add, one_mul]
      have hev : Even ((m + 1 - i3.val) + (m - j0.val)) := by
        dsimp [i3, j0]; exact ⟨m - 1, by omega⟩
      rw [hev.neg_one_pow, one_mul]
    · rw [sign_insertMax, sign_insertMax, ← mul_assoc, ← pow_add, one_mul]
      have hev : Even ((m + 1 - i3.val) + (m - j2.val)) := by
        dsimp [i3, j2]; exact ⟨m - 2, by omega⟩
      rw [hev.neg_one_pow, one_mul]
  have hBC4 : IsSignBalanced BC4 :=
    (isSignBalanced_image_iff_of_sign_mul 1 hf4_inj.injOn hf4_sign).mpr ihm
  have hBC4_sub : BC4 ⊆ A4 := by
    intro μ hμ
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hμ
    dsimp only [f4]
    split_ifs
    · refine Finset.mem_image_of_mem _ ((insertMax_avoids_perm1234_perm3214_iff ?_ ρ).mpr hρ)
      simp [j0]
    · refine Finset.mem_image_of_mem _ ((insertMax_avoids_perm1234_perm3214_iff ?_ ρ).mpr hρ)
      simp [j2]
  have hfib : fiberMaxPos S i3 = A4 \ BC4 := by
    ext μ
    simp only [mem_fiberMaxPos, Finset.mem_sdiff]
    constructor
    · rintro ⟨hμS, hμi⟩
      have hins : Equiv.Perm.insertMax (Equiv.Perm.deleteMax μ) i3 = μ := by
        simpa [μ.symm_apply_eq.mpr hμi.symm] using Equiv.Perm.insertMax_deleteMax μ
      have hπ : Equiv.Perm.deleteMax μ ∈ Sm1 :=
        mem_avoidsAllFinset_of_insertMax (hins.symm ▸ hμS)
      refine ⟨Finset.mem_image.mpr ⟨Equiv.Perm.deleteMax μ, hπ, hins⟩, fun hmem ↦ ?_⟩
      obtain ⟨ρ, hρ, hfeq⟩ := Finset.mem_image.mp hmem
      have hbad := (insertMax_three_avoids_perm1234_perm3214_iff hm hπ).mp (hins.symm ▸ hμS)
      apply hbad
      dsimp only [f4] at hfeq
      split_ifs at hfeq with hlt
      · have hdeq := insertMax_injective i3 (hfeq.trans hins.symm)
        rw [← hdeq]
        have hj0 : (Equiv.Perm.insertMax ρ j0) j0 = Fin.last m :=
          Equiv.Perm.insertMax_apply_self ρ j0
        have hj1 : (Equiv.Perm.insertMax ρ j0) j1 = (ρ k0).castSucc := by
          rw [show j1 = j0.succAbove k0 from
            (Fin.succAbove_of_le_castSucc j0 k0
              (Fin.le_iff_val_le_val.mpr (by dsimp [j0, k0]; omega))).symm,
            Equiv.Perm.insertMax_apply_succAbove]
        have hj2 : (Equiv.Perm.insertMax ρ j0) j2 = (ρ k1).castSucc := by
          rw [show j2 = j0.succAbove k1 from
            (Fin.succAbove_of_le_castSucc j0 k1
              (Fin.le_iff_val_le_val.mpr (by dsimp [j0, k1]; omega))).symm,
            Equiv.Perm.insertMax_apply_succAbove]
        rw [hj0, hj1, hj2]
        exact Or.inr ⟨Fin.castSucc_lt_castSucc_iff.mpr hlt, Fin.castSucc_lt_last _⟩
      · have hdeq := insertMax_injective i3 (hfeq.trans hins.symm)
        rw [← hdeq]
        have hgt : ρ k0 < ρ k1 :=
          lt_of_le_of_ne (not_lt.mp hlt) fun h ↦ by
            have := congrArg Fin.val (ρ.injective h); dsimp [k0, k1] at this; omega
        have hj0 : (Equiv.Perm.insertMax ρ j2) j0 = (ρ k0).castSucc := by
          rw [show j0 = j2.succAbove k0 from
            (Fin.succAbove_of_castSucc_lt j2 k0 (Fin.lt_def.mpr (by dsimp [j2, k0]; omega))).symm,
            Equiv.Perm.insertMax_apply_succAbove]
        have hj1 : (Equiv.Perm.insertMax ρ j2) j1 = (ρ k1).castSucc := by
          rw [show j1 = j2.succAbove k1 from
            (Fin.succAbove_of_castSucc_lt j2 k1 (Fin.lt_def.mpr (by dsimp [j2, k1]; omega))).symm,
            Equiv.Perm.insertMax_apply_succAbove]
        have hj2 : (Equiv.Perm.insertMax ρ j2) j2 = Fin.last m :=
          Equiv.Perm.insertMax_apply_self ρ j2
        rw [hj0, hj1, hj2]
        exact Or.inl ⟨Fin.castSucc_lt_castSucc_iff.mpr hgt, Fin.castSucc_lt_last _⟩
    · rintro ⟨hA, hnotmem⟩
      obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.mp hA
      refine ⟨?_, Equiv.Perm.insertMax_apply_self π i3⟩
      rw [insertMax_three_avoids_perm1234_perm3214_iff hm hπ]
      intro hbad
      apply hnotmem
      rcases hbad with ⟨h01, h12⟩ | ⟨h21, h10⟩
      · have hj2 : π j2 = Fin.last m :=
          eq_last_of_lt_lt_avoids_perm1234 hm ((mem_avoidsAllFinset.mp hπ) perm1234 (by simp))
            h01 h12
        let ρ := Equiv.Perm.deleteMax π
        have hρ : ρ ∈ Sm := by
          have hins : Equiv.Perm.insertMax ρ j2 = π := by
            simpa [π.symm_apply_eq.mpr hj2.symm] using Equiv.Perm.insertMax_deleteMax π
          exact mem_avoidsAllFinset_of_insertMax (hins.symm ▸ hπ)
        have hρ01 : ρ k0 < ρ k1 := by
          rw [← Fin.castSucc_lt_castSucc_iff, Equiv.Perm.castSucc_deleteMax,
            Equiv.Perm.castSucc_deleteMax]
          have hs : π.symm (Fin.last m) = j2 := π.symm_apply_eq.mpr hj2.symm
          rw [hs, Fin.succAbove_of_castSucc_lt j2 k0 (Fin.lt_def.mpr (by dsimp [j2, k0]; omega)),
            Fin.succAbove_of_castSucc_lt j2 k1 (Fin.lt_def.mpr (by dsimp [j2, k1]; omega))]
          exact h01
        refine Finset.mem_image.mpr ⟨ρ, hρ, ?_⟩
        dsimp only [f4]
        rw [ite_eq_right (not_lt.mpr hρ01.le)]
        congr 1
        simpa [π.symm_apply_eq.mpr hj2.symm] using Equiv.Perm.insertMax_deleteMax π
      · have hj0 : π j0 = Fin.last m :=
          eq_last_of_gt_gt_avoids_perm3214 hm ((mem_avoidsAllFinset.mp hπ) perm3214 (by simp))
            h21 h10
        let ρ := Equiv.Perm.deleteMax π
        have hρ : ρ ∈ Sm := by
          have hins : Equiv.Perm.insertMax ρ j0 = π := by
            simpa [π.symm_apply_eq.mpr hj0.symm] using Equiv.Perm.insertMax_deleteMax π
          exact mem_avoidsAllFinset_of_insertMax (hins.symm ▸ hπ)
        have hρ10 : ρ k1 < ρ k0 := by
          rw [← Fin.castSucc_lt_castSucc_iff, Equiv.Perm.castSucc_deleteMax,
            Equiv.Perm.castSucc_deleteMax]
          have hs : π.symm (Fin.last m) = j0 := π.symm_apply_eq.mpr hj0.symm
          rw [hs, Fin.succAbove_of_le_castSucc j0 k1
              (Fin.le_iff_val_le_val.mpr (by dsimp [j0, k1]; omega)),
            Fin.succAbove_of_le_castSucc j0 k0
              (Fin.le_iff_val_le_val.mpr (by dsimp [j0, k0]; omega))]
          exact h21
        refine Finset.mem_image.mpr ⟨ρ, hρ, ?_⟩
        dsimp only [f4]
        rw [ite_eq_left hρ10]
        congr 1
        simpa [π.symm_apply_eq.mpr hj0.symm] using Equiv.Perm.insertMax_deleteMax π
  rw [hfib]
  exact IsSignBalanced.sdiff hBC4_sub hA4 hBC4

private lemma swap_lt_swap_of_ne {n : ℕ} (hn : 3 ≤ n) {x y : Fin n} (hxy : x < y)
    (hne : ¬ (x = ⟨1, by omega⟩ ∧ y = ⟨2, by omega⟩)) :
    Equiv.swap (⟨1, by omega⟩ : Fin n) ⟨2, by omega⟩ x <
      Equiv.swap (⟨1, by omega⟩ : Fin n) ⟨2, by omega⟩ y := by
  let j1 : Fin n := ⟨1, by omega⟩
  let j2 : Fin n := ⟨2, by omega⟩
  have hxlt : x.val < y.val := hxy
  by_cases hx1 : x = j1
  · have hy2 : y ≠ j2 := fun h ↦ hne ⟨hx1, h⟩
    have hy_gt : 2 < y.val := by
      have : y.val ≠ 2 := fun h ↦ hy2 (Fin.ext h)
      have hx1v : x.val = 1 := congrArg Fin.val hx1
      omega
    rw [hx1, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne
      (fun h ↦ by have := congrArg Fin.val h; dsimp [j1] at this; omega) hy2]
    exact Fin.lt_def.mpr hy_gt
  · by_cases hx2 : x = j2
    · have hy1 : y ≠ j1 := fun h ↦ by
        have h1 : x.val = 2 := congrArg Fin.val hx2
        have h2 : y.val = 1 := congrArg Fin.val h
        omega
      have hy2 : y ≠ j2 := hx2 ▸ hxy.ne'
      rw [hx2, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hy1 hy2]
      have hx2v : x.val = 2 := congrArg Fin.val hx2
      exact Fin.lt_def.mpr (by dsimp [j1]; omega)
    · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2]
      by_cases hy1 : y = j1
      · have hy1v : y.val = 1 := congrArg Fin.val hy1
        rw [hy1, Equiv.swap_apply_left]
        exact Fin.lt_def.mpr (by dsimp [j2]; omega)
      · by_cases hy2 : y = j2
        · have hx_eq0 : x.val = 0 := by
            have : x.val ≠ 1 := fun h ↦ hx1 (Fin.ext h)
            have hy2v : y.val = 2 := congrArg Fin.val hy2
            omega
          rw [hy2, Equiv.swap_apply_right]
          exact Fin.lt_def.mpr (by dsimp [j1]; omega)
        · rw [Equiv.swap_apply_of_ne_of_ne hy1 hy2]; exact hxy

private lemma four_prefix_cases_of_fiberFive {k : ℕ} (hk : 4 ≤ k) {μ : Equiv.Perm (Fin (k + 1))}
    (hμ : μ ∈ fiberMaxPos (avoidsAllFinset (k + 1) {perm1234, perm3214}) ⟨4, by omega⟩) :
    (μ ⟨1, by omega⟩ < μ ⟨0, by omega⟩ ∧ μ ⟨3, by omega⟩ < μ ⟨2, by omega⟩ ∧
      μ ⟨0, by omega⟩ < μ ⟨2, by omega⟩ ∧ μ ⟨1, by omega⟩ < μ ⟨3, by omega⟩) ∨
      (μ ⟨0, by omega⟩ < μ ⟨1, by omega⟩ ∧ μ ⟨2, by omega⟩ < μ ⟨3, by omega⟩ ∧
      μ ⟨2, by omega⟩ < μ ⟨0, by omega⟩ ∧ μ ⟨3, by omega⟩ < μ ⟨1, by omega⟩) := by
  obtain ⟨hμS, hμ4⟩ := mem_fiberMaxPos.mp hμ
  have h1234 := (avoidsPattern_perm1234_iff μ).mp ((mem_avoidsAllFinset.mp hμS) perm1234 (by simp))
  have h3214 := (avoidsPattern_perm3214_iff μ).mp ((mem_avoidsAllFinset.mp hμS) perm3214 (by simp))
  let j0 : Fin (k + 1) := ⟨0, by omega⟩
  let j1 : Fin (k + 1) := ⟨1, by omega⟩
  let j2 : Fin (k + 1) := ⟨2, by omega⟩
  let j3 : Fin (k + 1) := ⟨3, by omega⟩
  let j4 : Fin (k + 1) := ⟨4, by omega⟩
  have hlt4 : ∀ x : Fin (k + 1), x < j4 → μ x < μ j4 := fun x hx ↦ by
    rw [hμ4]; exact lt_of_le_of_ne (Fin.le_last _) (fun h ↦ hx.ne (μ.injective (h.trans hμ4.symm)))
  have h01' : j0 < j1 := Fin.lt_def.mpr (by dsimp [j0, j1]; omega)
  have h12' : j1 < j2 := Fin.lt_def.mpr (by dsimp [j1, j2]; omega)
  have h23' : j2 < j3 := Fin.lt_def.mpr (by dsimp [j2, j3]; omega)
  have h34' : j3 < j4 := Fin.lt_def.mpr (by dsimp [j3, j4]; omega)
  rcases lt_or_gt_of_ne (μ.injective.ne h01'.ne) with h01 | h10
  · right
    have h21 : μ j2 < μ j1 := lt_of_not_ge fun hle ↦
      h1234 j0 j1 j2 j4 h01' h12' (h23'.trans h34')
        ⟨h01, lt_of_le_of_ne hle (μ.injective.ne h12'.ne), hlt4 j2 (h23'.trans h34')⟩
    have h20 : μ j2 < μ j0 := by
      by_contra hle
      have h02 := lt_of_le_of_ne (not_lt.mp hle) (μ.injective.ne (h01'.trans h12').ne)
      rcases lt_or_gt_of_ne (μ.injective.ne h23'.ne) with h23 | h32
      · exact h1234 j0 j2 j3 j4 (h01'.trans h12') h23' h34' ⟨h02, h23, hlt4 j3 h34'⟩
      · exact h3214 j1 j2 j3 j4 h12' h23' h34' ⟨h32, h21, hlt4 j1 (h12'.trans (h23'.trans h34'))⟩
    have h23 : μ j2 < μ j3 := lt_of_not_ge fun hle ↦
      h3214 j0 j2 j3 j4 (h01'.trans h12') h23' h34'
        ⟨lt_of_le_of_ne hle (μ.injective.ne h23'.ne'), h20,
          hlt4 j0 (h01'.trans (h12'.trans (h23'.trans h34')))⟩
    have h31 : μ j3 < μ j1 := lt_of_not_ge fun hle ↦
      h1234 j0 j1 j3 j4 h01' (h12'.trans h23') h34'
        ⟨h01, lt_of_le_of_ne hle (μ.injective.ne (h12'.trans h23').ne), hlt4 j3 h34'⟩
    exact ⟨h01, h23, h20, h31⟩
  · left
    have h12 : μ j1 < μ j2 := lt_of_not_ge fun hle ↦
      h3214 j0 j1 j2 j4 h01' h12' (h23'.trans h34')
        ⟨lt_of_le_of_ne hle (μ.injective.ne h12'.ne'), h10,
          hlt4 j0 (h01'.trans (h12'.trans (h23'.trans h34')))⟩
    have h02 : μ j0 < μ j2 := by
      by_contra hle
      have h20 := lt_of_le_of_ne (not_lt.mp hle) (μ.injective.ne (h01'.trans h12').ne')
      rcases lt_or_gt_of_ne (μ.injective.ne h23'.ne) with h23 | h32
      · exact h1234 j1 j2 j3 j4 h12' h23' h34' ⟨h12, h23, hlt4 j3 h34'⟩
      · exact h3214 j0 j2 j3 j4 (h01'.trans h12') h23' h34'
          ⟨h32, h20, hlt4 j0 (h01'.trans (h12'.trans (h23'.trans h34')))⟩
    have h32 : μ j3 < μ j2 := lt_of_not_ge fun hle ↦
      h1234 j0 j2 j3 j4 (h01'.trans h12') h23' h34'
        ⟨h02, lt_of_le_of_ne hle (μ.injective.ne h23'.ne), hlt4 j3 h34'⟩
    have h13 : μ j1 < μ j3 := lt_of_not_ge fun hle ↦
      h3214 j0 j1 j3 j4 h01' (h12'.trans h23') h34'
        ⟨lt_of_le_of_ne hle (μ.injective.ne (h12'.trans h23').ne'), h10,
          hlt4 j0 (h01'.trans (h12'.trans (h23'.trans h34')))⟩
    exact ⟨h10, h32, h02, h13⟩

private lemma isSignBalanced_fiberFive_perm1234_perm3214 {k : ℕ} (hk : 4 ≤ k) :
    IsSignBalanced (fiberMaxPos (avoidsAllFinset (k + 1) {perm1234, perm3214}) ⟨4, by omega⟩) := by
  let S := avoidsAllFinset (k + 1) {perm1234, perm3214}
  let j0 : Fin (k + 1) := ⟨0, by omega⟩
  let j1 : Fin (k + 1) := ⟨1, by omega⟩
  let j2 : Fin (k + 1) := ⟨2, by omega⟩
  let j3 : Fin (k + 1) := ⟨3, by omega⟩
  let j4 : Fin (k + 1) := ⟨4, by omega⟩
  let s : Equiv.Perm (Fin (k + 1)) := Equiv.swap j1 j2
  let f5 : Equiv.Perm (Fin (k + 1)) → Equiv.Perm (Fin (k + 1)) := fun μ ↦ μ * s
  have hj12 : j1 ≠ j2 := fun h ↦ by have := congrArg Fin.val h; dsimp [j1, j2] at this; omega
  refine isSignBalanced_of_sign_reversing_involution f5 (fun μ hμ ↦ ?_)
    (fun μ _ ↦ by simp [f5, s]) (fun μ _ ↦ sign_mul_swap μ hj12)
  obtain ⟨hμS, hμ4⟩ := mem_fiberMaxPos.mp hμ
  have h1234 := (avoidsPattern_perm1234_iff μ).mp ((mem_avoidsAllFinset.mp hμS) perm1234 (by simp))
  have h3214 := (avoidsPattern_perm3214_iff μ).mp ((mem_avoidsAllFinset.mp hμS) perm3214 (by simp))
  have hprefix := four_prefix_cases_of_fiberFive hk hμ
  have hmaps4 : f5 μ j4 = Fin.last k := by
    change μ (s j4) = Fin.last k
    rw [Equiv.swap_apply_of_ne_of_ne
      (fun h ↦ by have := congrArg Fin.val h; dsimp [j1, j4] at this; omega)
      (fun h ↦ by have := congrArg Fin.val h; dsimp [j2, j4] at this; omega)]
    exact hμ4
  refine mem_fiberMaxPos.mpr ⟨mem_avoidsAllFinset.mpr fun σ hσ ↦ ?_, hmaps4⟩
  have hno_abcd_1234 : ∀ a b c d : Fin (k + 1), a < b → b < c → c < d →
      f5 μ a < f5 μ b → f5 μ b < f5 μ c → f5 μ c < f5 μ d →
      (a = j1 ∧ b = j2) ∨ (b = j1 ∧ c = j2) := by
    intro a b c d hab hbc hcd h1 h2 h3
    by_contra hnot; push Not at hnot
    have hnotab : ¬ (a = j1 ∧ b = j2) := fun ⟨ha1, hb2⟩ ↦ hnot.1 ha1 hb2
    have hnotbc : ¬ (b = j1 ∧ c = j2) := fun ⟨hb1, hc2⟩ ↦ hnot.2 hb1 hc2
    have hnotcd : ¬ (c = j1 ∧ d = j2) := fun ⟨hc1, _⟩ ↦ by
      have hcd' : c.val < d.val := hcd
      have h1' : c.val = 1 := congrArg Fin.val hc1
      have h4 : j1.val = 1 := rfl
      omega
    exact h1234 (s a) (s b) (s c) (s d)
      (swap_lt_swap_of_ne (by omega) hab hnotab)
      (swap_lt_swap_of_ne (by omega) hbc hnotbc)
      (swap_lt_swap_of_ne (by omega) hcd hnotcd)
      ⟨h1, h2, h3⟩
  have hno_abcd_3214 : ∀ a b c d : Fin (k + 1), a < b → b < c → c < d →
      f5 μ c < f5 μ b → f5 μ b < f5 μ a → f5 μ a < f5 μ d →
      (a = j1 ∧ b = j2) ∨ (b = j1 ∧ c = j2) := by
    intro a b c d hab hbc hcd h1 h2 h3
    by_contra hnot; push Not at hnot
    have hnotab : ¬ (a = j1 ∧ b = j2) := fun ⟨ha1, hb2⟩ ↦ hnot.1 ha1 hb2
    have hnotbc : ¬ (b = j1 ∧ c = j2) := fun ⟨hb1, hc2⟩ ↦ hnot.2 hb1 hc2
    have hnotcd : ¬ (c = j1 ∧ d = j2) := fun ⟨hc1, _⟩ ↦ by
      have hcd' : c.val < d.val := hcd
      have h1' : c.val = 1 := congrArg Fin.val hc1
      have h4 : j1.val = 1 := rfl
      omega
    exact h3214 (s a) (s b) (s c) (s d)
      (swap_lt_swap_of_ne (by omega) hab hnotab)
      (swap_lt_swap_of_ne (by omega) hbc hnotbc)
      (swap_lt_swap_of_ne (by omega) hcd hnotcd)
      ⟨h1, h2, h3⟩
  have hf0 : f5 μ j0 = μ j0 := Equiv.Perm.mul_apply _ _ _ ▸ congrArg μ
    (Equiv.swap_apply_of_ne_of_ne
      (fun h ↦ by have := congrArg Fin.val h; dsimp [j0, j1] at this; omega)
      (fun h ↦ by have := congrArg Fin.val h; dsimp [j0, j2] at this; omega))
  have hf1 : f5 μ j1 = μ j2 := Equiv.Perm.mul_apply _ _ _ ▸ congrArg μ (Equiv.swap_apply_left _ _)
  have hf2 : f5 μ j2 = μ j1 := Equiv.Perm.mul_apply _ _ _ ▸ congrArg μ (Equiv.swap_apply_right _ _)
  have hs_gt2 : ∀ x : Fin (k + 1), 2 < x.val → f5 μ x = μ x := fun x hx ↦
    Equiv.Perm.mul_apply _ _ _ ▸ congrArg μ (Equiv.swap_apply_of_ne_of_ne
      (fun h ↦ by have := congrArg Fin.val h; dsimp [j1] at this; omega)
      (fun h ↦ by have := congrArg Fin.val h; dsimp [j2] at this; omega))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
  rcases hσ with rfl | rfl
  · rw [avoidsPattern_perm1234_iff]
    intro a b c d hab hbc hcd ⟨h1, h2, h3⟩
    rcases hprefix with ⟨_, h32, h02, h13⟩ | ⟨h01, _, h20, h31⟩
    · have h12 : μ j1 < μ j2 := h13.trans h32
      rcases hno_abcd_1234 a b c d hab hbc hcd h1 h2 h3 with ⟨ha, hb⟩ | ⟨hb, hc⟩
      · rw [ha, hb, hf1, hf2] at h1; exact lt_asymm h1 h12
      · rw [hb, hc, hf1, hf2] at h2; exact lt_asymm h2 h12
    · rcases hno_abcd_1234 a b c d hab hbc hcd h1 h2 h3 with ⟨ha, hb⟩ | ⟨hb, hc⟩
      · have hc2 : 2 < c.val := by
          have hbc' : b.val < c.val := hbc; have hb2 : b.val = 2 := congrArg Fin.val hb
          have hj2v : j2.val = 2 := rfl; omega
        have hd2 : 2 < d.val := by have hcd' : c.val < d.val := hcd; omega
        subst ha; subst hb
        rw [hf1, hf2] at h1
        rw [hf2, hs_gt2 c hc2] at h2
        rw [hs_gt2 c hc2, hs_gt2 d hd2] at h3
        have hj12lt : j1 < j2 := Fin.lt_def.mpr (by dsimp [j1, j2]; omega)
        exact h1234 j0 j1 c d (Fin.lt_def.mpr (by dsimp [j0, j1]; omega)) (hj12lt.trans hbc) hcd
          ⟨h01, h2, h3⟩
      · have ha0 : a = j0 := Fin.ext (by
          have hab' : a.val < b.val := hab; have hb1 : b.val = 1 := congrArg Fin.val hb
          have hj0v : j0.val = 0 := rfl; have hj1v : j1.val = 1 := rfl; omega)
        subst ha0; subst hb
        rw [hf0, hf1] at h1; exact lt_asymm h1 h20
  · rw [avoidsPattern_perm3214_iff]
    intro a b c d hab hbc hcd ⟨h1, h2, h3⟩
    rcases hprefix with ⟨h10, _, h02, _⟩ | ⟨_, h23, _, h31⟩
    · rcases hno_abcd_3214 a b c d hab hbc hcd h1 h2 h3 with ⟨ha, hb⟩ | ⟨hb, hc⟩
      · have hc2 : 2 < c.val := by
          have hbc' : b.val < c.val := hbc; have hb2 : b.val = 2 := congrArg Fin.val hb
          have hj2v : j2.val = 2 := rfl; omega
        have hd2 : 2 < d.val := by have hcd' : c.val < d.val := hcd; omega
        subst ha; subst hb
        rw [hf1, hf2] at h2
        rw [hs_gt2 c hc2, hf2] at h1
        rw [hf1, hs_gt2 d hd2] at h3
        have hj12lt : j1 < j2 := Fin.lt_def.mpr (by dsimp [j1, j2]; omega)
        exact h3214 j0 j1 c d (Fin.lt_def.mpr (by dsimp [j0, j1]; omega)) (hj12lt.trans hbc) hcd
          ⟨h1, h10, h02.trans h3⟩
      · have ha0 : a = j0 := Fin.ext (by
          have hab' : a.val < b.val := hab; have hb1 : b.val = 1 := congrArg Fin.val hb
          have hj0v : j0.val = 0 := rfl; have hj1v : j1.val = 1 := rfl; omega)
        subst ha0; subst hb
        rw [hf0, hf1] at h2; exact lt_asymm h2 h02
    · have h21 : μ j2 < μ j1 := h23.trans h31
      rcases hno_abcd_3214 a b c d hab hbc hcd h1 h2 h3 with ⟨ha, hb⟩ | ⟨hb, hc⟩
      · rw [ha, hb, hf1, hf2] at h2; exact lt_asymm h2 h21
      · rw [hb, hc, hf1, hf2] at h1; exact lt_asymm h1 h21

private lemma four_pos : 0 < 4 := by decide

private lemma isSignBalanced_avoidsAllFinset_four_perm1234_perm3214 :
    IsSignBalanced (avoidsAllFinset 4 {perm1234, perm3214}) := by
  have h1234 : perm1234.perm = 1 := by ext i; fin_cases i <;> rfl
  have h3214 : perm3214.perm = Equiv.swap (0 : Fin 4) 2 := by ext i; fin_cases i <;> rfl
  have hsub : avoidsAllFinset 4 {perm1234, perm3214} =
      Finset.univ \ {(1 : Equiv.Perm (Fin 4)), Equiv.swap (0 : Fin 4) 2} := by
    ext π
    simp only [mem_avoidsAllFinset, Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff,
      Finset.mem_univ, true_and, not_or]
    constructor
    · intro h
      refine ⟨fun h1 ↦ (h perm1234 (Or.inl rfl)) ?_, fun h2 ↦ (h perm3214 (Or.inr rfl)) ?_⟩
      · rw [containsPattern_perm1234_iff]
        refine ⟨0, 1, 2, 3, by decide, by decide, by decide, ?_, ?_, ?_⟩ <;>
          · rw [h1]; decide
      · rw [containsPattern_perm3214_iff]
        refine ⟨0, 1, 2, 3, by decide, by decide, by decide, ?_, ?_, ?_⟩ <;>
          · rw [h2]; decide
    · intro ⟨hne1, hne2⟩ σ hσ hcont
      rcases hσ with rfl | rfl
      · rw [containsPattern_perm1234_iff] at hcont
        obtain ⟨a, b, c, d, hab, hbc, hcd, h0, h1, h2⟩ := hcont
        have ha : a = 0 := Fin.ext (by
          have : a.val < b.val := hab; have : b.val < c.val := hbc; have : c.val < d.val := hcd
          have := d.isLt; omega)
        have hb : b = 1 := Fin.ext (by
          have : a.val < b.val := hab; have : b.val < c.val := hbc; have : c.val < d.val := hcd
          have := d.isLt; omega)
        have hc : c = 2 := Fin.ext (by
          have : a.val < b.val := hab; have : b.val < c.val := hbc; have : c.val < d.val := hcd
          have := d.isLt; omega)
        have hd : d = 3 := Fin.ext (by
          have : a.val < b.val := hab; have : b.val < c.val := hbc; have : c.val < d.val := hcd
          have := d.isLt; omega)
        subst ha; subst hb; subst hc; subst hd
        have hlt0 : (π 0).val < (π 1).val := h0
        have hlt1 : (π 1).val < (π 2).val := h1
        have hlt2 : (π 2).val < (π 3).val := h2
        have hlt3 : (π 3).val < 4 := (π 3).isLt
        apply hne1; ext i; fin_cases i <;> dsimp <;> omega
      · rw [containsPattern_perm3214_iff] at hcont
        obtain ⟨a, b, c, d, hab, hbc, hcd, h0, h1, h2⟩ := hcont
        have ha : a = 0 := Fin.ext (by
          have : a.val < b.val := hab; have : b.val < c.val := hbc; have : c.val < d.val := hcd
          have := d.isLt; omega)
        have hb : b = 1 := Fin.ext (by
          have : a.val < b.val := hab; have : b.val < c.val := hbc; have : c.val < d.val := hcd
          have := d.isLt; omega)
        have hc : c = 2 := Fin.ext (by
          have : a.val < b.val := hab; have : b.val < c.val := hbc; have : c.val < d.val := hcd
          have := d.isLt; omega)
        have hd : d = 3 := Fin.ext (by
          have : a.val < b.val := hab; have : b.val < c.val := hbc; have : c.val < d.val := hcd
          have := d.isLt; omega)
        subst ha; subst hb; subst hc; subst hd
        have hlt0 : (π 2).val < (π 1).val := h0
        have hlt1 : (π 1).val < (π 0).val := h1
        have hlt2 : (π 0).val < (π 3).val := h2
        have hlt3 : (π 3).val < 4 := (π 3).isLt
        apply hne2; ext i
        fin_cases i
        · exact (by omega : (π 0).val = 2)
        · exact (by omega : (π 1).val = 1)
        · exact (by omega : (π 2).val = 0)
        · exact (by omega : (π 3).val = 3)
  rw [hsub]
  refine IsSignBalanced.sdiff (Finset.subset_univ _) (isSignBalanced_univ (by decide)) ?_
  have h1e : Even (inversionCount (1 : Equiv.Perm (Fin 4))) := by
    rw [even_inversionCount_iff_sign_eq_one]; simp
  have h2o : Odd (inversionCount (Equiv.swap (0 : Fin 4) 2)) := by
    rw [odd_inversionCount_iff_sign_eq_neg_one, Equiv.Perm.sign_swap (by decide)]
  rw [isSignBalanced_def, Finset.filter_insert, ite_eq_left h1e, Finset.filter_singleton,
    ite_eq_right (Nat.not_even_iff_odd.mpr h2o), Finset.filter_insert,
    ite_eq_right (Nat.not_odd_iff_even.mpr h1e), Finset.filter_singleton, ite_eq_left h2o,
    Finset.card_singleton]
  exact Finset.card_singleton (Equiv.swap (0 : Fin 4) 2) |>.symm

/-- For every integer `n > 1`, $S_n(1234, 3214)$ is sign-balanced. -/
theorem isSignBalanced_avoidsAllFinset_perm1234_perm3214 {n : ℕ} (hn : 1 < n) :
    IsSignBalanced (avoidsAllFinset n {perm1234, perm3214}) := by
  have hstrong : ∀ m, 1 < m → IsSignBalanced (avoidsAllFinset m {perm1234, perm3214}) := by
    intro m hm
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases lt_or_ge m 5 with hm5 | hm5
      · have hcases : m = 2 ∨ m = 3 ∨ m = 4 := by omega
        rcases hcases with rfl | rfl | rfl
        · rw [avoidsAllFinset_of_lt fun σ hσ ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
            rcases hσ with rfl | rfl <;> decide]
          exact isSignBalanced_univ (by decide)
        · rw [avoidsAllFinset_of_lt fun σ hσ ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
            rcases hσ with rfl | rfl <;> decide]
          exact isSignBalanced_univ (by decide)
        · exact isSignBalanced_avoidsAllFinset_four_perm1234_perm3214
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        have hk4 : 4 ≤ k := by omega
        obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
        have hr3 : 3 ≤ r := by omega
        refine isSignBalanced_of_forall_fiberMaxPos fun i ↦ ?_
        rcases lt_or_ge i.val 5 with hi5 | hi5
        · have hcases : i.val ≤ 2 ∨ i.val = 3 ∨ i.val = 4 := by omega
          rcases hcases with hi2 | hi3 | hi4
          · rw [fiberMaxPos_eq_image_insertMax (insertMax_avoids_perm1234_perm3214_iff hi2),
              isSignBalanced_image_insertMax_iff]
            exact ih (r + 1) (by omega) (by omega)
          · have hi_eq : i = ⟨3, by omega⟩ := Fin.ext hi3
            rw [hi_eq]
            exact isSignBalanced_fiberFour_perm1234_perm3214 hr3
              (ih r (by omega) (by omega)) (ih (r + 1) (by omega) (by omega))
          · have hi_eq : i = ⟨4, by omega⟩ := Fin.ext hi4
            rw [hi_eq]
            exact isSignBalanced_fiberFive_perm1234_perm3214 hk4
        · rw [fiberMaxPos_perm1234_perm3214_eq_empty hi5]
          exact isSignBalanced_empty _
  exact hstrong n hn

/-- For every integer `n > 1`, $S_n(4321, 4123)$ is sign-balanced. -/
theorem isSignBalanced_avoidsAllFinset_perm4321_perm4123 {n : ℕ} (hn : 1 < n) :
    IsSignBalanced (avoidsAllFinset n {perm4321, PatternPerm.perm4123}) := by
  have hpat : ({perm4321, PatternPerm.perm4123} : Finset PatternPerm) =
      patternFinsetReverse {perm1234, perm3214} := by decide
  rw [hpat]
  exact (isSignBalanced_avoidsAllFinset_perm1234_perm3214 hn).avoidsAllFinset_reverse

/-- For every integer `n > 1`, $S_n(4321, 2341)$ is sign-balanced. -/
theorem isSignBalanced_avoidsAllFinset_perm4321_perm2341 {n : ℕ} (hn : 1 < n) :
    IsSignBalanced (avoidsAllFinset n {perm4321, PatternPerm.perm2341}) := by
  have hpat : ({perm4321, PatternPerm.perm2341} : Finset PatternPerm) =
      patternFinsetComplement {perm1234, perm3214} := by decide
  rw [hpat]
  exact (isSignBalanced_avoidsAllFinset_perm1234_perm3214 hn).avoidsAllFinset_complement

/-- For every integer `n > 1`, $S_n(1234, 1432)$ is sign-balanced. -/
theorem isSignBalanced_avoidsAllFinset_perm1234_perm1432 {n : ℕ} (hn : 1 < n) :
    IsSignBalanced (avoidsAllFinset n {perm1234, PatternPerm.perm1432}) := by
  have hpat : ({perm1234, PatternPerm.perm1432} : Finset PatternPerm) =
      patternFinsetReverse {perm4321, PatternPerm.perm2341} := by decide
  rw [hpat]
  exact (isSignBalanced_avoidsAllFinset_perm4321_perm2341 hn).avoidsAllFinset_reverse

/-- The four length-4 pattern pairs in the `{1234, 3214}` symmetry orbit. -/
def prop35PatternPairs : Finset (Finset PatternPerm) :=
  {{perm1234, perm3214}, {perm4321, PatternPerm.perm4123},
   {perm4321, PatternPerm.perm2341}, {perm1234, PatternPerm.perm1432}}

theorem prop35PatternPairs_def :
    prop35PatternPairs =
      {{perm1234, perm3214}, {perm4321, PatternPerm.perm4123},
       {perm4321, PatternPerm.perm2341}, {perm1234, PatternPerm.perm1432}} := rfl

/-- For every `R ∈ prop35PatternPairs` and every integer `n > 1`, $S_n(R)$ is sign-balanced. -/
theorem isSignBalanced_of_mem_prop35PatternPairs {R : Finset PatternPerm}
    (hR : R ∈ prop35PatternPairs) {n : ℕ} (hn : 1 < n) :
    IsSignBalanced (avoidsAllFinset n R) := by
  rw [prop35PatternPairs_def] at hR
  simp only [Finset.mem_insert, Finset.mem_singleton] at hR
  rcases hR with rfl | rfl | rfl | rfl
  · exact isSignBalanced_avoidsAllFinset_perm1234_perm3214 hn
  · exact isSignBalanced_avoidsAllFinset_perm4321_perm4123 hn
  · exact isSignBalanced_avoidsAllFinset_perm4321_perm2341 hn
  · exact isSignBalanced_avoidsAllFinset_perm1234_perm1432 hn

/-- `Equiv.Perm (Fin 4)` form of the `{1234, 3214}` orbit sign-balance results. -/
theorem isSignBalanced_avoidsPermFinset_prop35_orbit {n : ℕ} (hn : 1 < n) :
    IsSignBalanced (avoidsPermFinset n {perm1234.perm, perm3214.perm}) ∧
    IsSignBalanced (avoidsPermFinset n {perm4321.perm, PatternPerm.perm4123.perm}) ∧
    IsSignBalanced (avoidsPermFinset n {perm4321.perm, PatternPerm.perm2341.perm}) ∧
    IsSignBalanced (avoidsPermFinset n {perm1234.perm, PatternPerm.perm1432.perm}) :=
  ⟨isSignBalanced_avoidsPermFinset_pair four_pos _ _ (by decide) (by decide)
      (isSignBalanced_avoidsAllFinset_perm1234_perm3214 hn),
   isSignBalanced_avoidsPermFinset_pair four_pos _ _ (by decide) (by decide)
      (isSignBalanced_avoidsAllFinset_perm4321_perm4123 hn),
   isSignBalanced_avoidsPermFinset_pair four_pos _ _ (by decide) (by decide)
      (isSignBalanced_avoidsAllFinset_perm4321_perm2341 hn),
   isSignBalanced_avoidsPermFinset_pair four_pos _ _ (by decide) (by decide)
      (isSignBalanced_avoidsAllFinset_perm1234_perm1432 hn)⟩

end Proposition35

end Papers.arxiv_2306_00033
