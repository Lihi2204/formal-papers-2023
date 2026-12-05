module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangying Chen, "An Axiomatization of
   Matroids and Oriented Matroids as Conditional Independence Models", arXiv:2303.06668,
   https://arxiv.org/abs/2303.06668, DOI: https://doi.org/10.1137/23m1558653. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.OrientedMatroid.Chirotope
public import Papers.arxiv_2303_06668.OrientedMatroid

/-!
# Chirotope Matroids and Signed Circuits of a Chirotope

This module constructs the canonical underlying matroid `chirotopeMatroid χ` and signed circuit
oriented matroid `chirotopeOrientedMatroid χ` associated to a rank-`r` Grassmann–Plücker chirotope
`χ : OrientedMatroid.Chirotope E r` on a finite ground type `E` (Björner–Las Vergnas–Sturmfels–
White–Ziegler, Lemma 3.5.7 and Theorem 3.5.5, cited on lines 332–333 of `matroidci.tex`).

## Main declarations

- `Papers.«arxiv-2303.06668».prependOne`: prepends a leading element `a : E` to an
  `(r - 1)`-tuple `u : Fin (r - 1) → E`.
- `Papers.«arxiv-2303.06668».chirotopeMatroid`,
  `Papers.«arxiv-2303.06668».chirotopeMatroid_isBase_iff`,
  `Papers.«arxiv-2303.06668».chirotopeMatroid_rank`:
  the rank-`r` matroid on `E` whose bases are ranges of non-vanishing `r`-tuples of `χ`.
- `Papers.«arxiv-2303.06668».chirotopeCircuits`,
  `Papers.«arxiv-2303.06668».isCircuitSignature_chirotopeCircuits`,
  `Papers.«arxiv-2303.06668».satisfiesModularElim_chirotopeCircuits`:
  the signed circuit signature determined by chirotope sign ratios and its modular elimination.
- `Papers.«arxiv-2303.06668».chirotopeOrientedMatroid`,
  `Papers.«arxiv-2303.06668».chirotopeOrientedMatroid_underlyingMatroid`,
  `Papers.«arxiv-2303.06668».chirotopeOrientedMatroid_sign_mul`,
  `Papers.«arxiv-2303.06668».chirotopeOrientedMatroid_sign_mul_cons`:
  the oriented matroid of `χ`, recovery of `chirotopeMatroid χ`, and the chirotope sign-product
  identity on circuits.

## Source correspondence

In `matroidci.tex`:

- Section 3, Proposition & proof (lines 324–333): `prependOne`, `chirotopeMatroid`,
  `chirotopeCircuits`, `chirotopeOrientedMatroid`, `chirotopeOrientedMatroid_underlyingMatroid`,
  `chirotopeOrientedMatroid_sign_mul`, `chirotopeOrientedMatroid_sign_mul_cons`.
-/

public section

open Set Matroid OrientedMatroid

namespace Papers.arxiv_2303_06668

/-! ### 1. Leading-Entry Tuple Prepending and Sign Helpers -/

section TupleHelpers

/-- Prepends a leading entry `a` to an `(r - 1)`-tuple `u : Fin (r - 1) → E` to form an `r`-tuple
`Fin r → E` (meaningful when `1 ≤ r`). -/
def prependOne {E : Type*} {r : ℕ} (a : E) (u : Fin (r - 1) → E) (k : Fin r) : E :=
  if h : k.val = 0 then a
  else u ⟨k.val - 1, Nat.sub_lt_sub_right (Nat.one_le_iff_ne_zero.mpr h) k.isLt⟩

theorem prependOne_def {E : Type*} {r : ℕ} (a : E) (u : Fin (r - 1) → E) (k : Fin r) :
    prependOne a u k =
      if h : k.val = 0 then a
      else u ⟨k.val - 1, Nat.sub_lt_sub_right (Nat.one_le_iff_ne_zero.mpr h) k.isLt⟩ := by rfl

@[simp] theorem prependOne_zero {E : Type*} {r : ℕ} (hr : 1 ≤ r) (a : E) (u : Fin (r - 1) → E) :
    prependOne a u ⟨0, hr⟩ = a := by simp [prependOne]

@[simp] theorem prependOne_succ {E : Type*} {r : ℕ} (a : E) (u : Fin (r - 1) → E)
    (k : Fin (r - 1)) : prependOne a u ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ = u k := by
  simp [prependOne]

@[simp] theorem prependOne_eq_cons {E : Type*} {r : ℕ} (a : E) (u : Fin r → E) :
    prependOne (r := r + 1) a u = Fin.cons a u := by
  ext k; refine Fin.cases ?_ ?_ k
  · simp [prependOne]
  · intro j; simp [prependOne]

private lemma range_prependOne {E : Type*} {r : ℕ} (hr : 1 ≤ r) (a : E) (u : Fin (r - 1) → E) :
    Set.range (prependOne a u) = insert a (Set.range u) := by
  ext x; simp only [mem_range, mem_insert_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ h.elim (fun hxa ↦ ⟨⟨0, hr⟩, by simp [prependOne, hxa]⟩)
    fun ⟨j, hj⟩ ↦ ⟨⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩, by simp [prependOne, hj]⟩⟩
  by_cases hk0 : k.val = 0
  · exact Or.inl (by simpa [prependOne, hk0] using hk.symm)
  · exact Or.inr ⟨⟨k.val - 1, Nat.sub_lt_sub_right (Nat.one_le_iff_ne_zero.mpr hk0) k.isLt⟩,
      by simpa [prependOne, hk0] using hk⟩

private lemma injective_prependOne {E : Type*} {r : ℕ} {a : E} {u : Fin (r - 1) → E}
    (hu : Function.Injective u) (ha : a ∉ Set.range u) : Function.Injective (prependOne a u) := by
  intro i j hij
  by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
  · exact Fin.ext (hi.trans hj.symm)
  · simp only [prependOne, hi, hj, ↓reduceDIte] at hij
    exact (ha ⟨_, hij.symm⟩).elim
  · simp only [prependOne, hi, hj, ↓reduceDIte] at hij
    exact (ha ⟨_, hij⟩).elim
  · simp only [prependOne, hi, hj, ↓reduceDIte] at hij
    have hEq := congrArg Fin.val (hu hij)
    dsimp at hEq
    exact Fin.ext (by have _ := i.isLt; have _ := j.isLt; omega)

private def castFinSubTwo {E : Type*} {r : ℕ} (γ : Fin (r - 2) → E) : Fin ((r - 1) - 1) → E :=
  fun t ↦ γ (Fin.cast (Nat.sub_sub r 1 1).symm t)

private lemma injective_castFinSubTwo {E : Type*} {r : ℕ} {γ : Fin (r - 2) → E}
    (hγ : Function.Injective γ) : Function.Injective (castFinSubTwo γ) :=
  hγ.comp (Fin.cast_injective _)

private lemma range_castFinSubTwo {E : Type*} {r : ℕ} (γ : Fin (r - 2) → E) :
    Set.range (castFinSubTwo γ) = Set.range γ := by
  ext x; simp only [castFinSubTwo, mem_range]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨Fin.cast (Nat.sub_sub r 1 1).symm t, ht⟩,
    fun ⟨t, ht⟩ ↦ ⟨Fin.cast (Nat.sub_sub r 1 1) t, by simpa using ht⟩⟩

private lemma prependOne_prependOne_eq_prependTwo {E : Type*} {r : ℕ} (hr : 2 ≤ r) (a b : E)
    (γ : Fin (r - 2) → E) :
    prependOne (r := r) a (prependOne (r := r - 1) b (castFinSubTwo γ)) = prependTwo a b γ := by
  have _ := hr
  ext k
  rw [prependTwo_def]
  by_cases h0 : k.val = 0
  · simp [prependOne, h0]
  by_cases h1 : k.val = 1
  · simp [prependOne, h1]
  · have hsub : ¬ k.val - 1 = 0 := by omega
    simp only [prependOne, castFinSubTwo, h0, h1, hsub, ↓reduceDIte]
    exact congrArg γ (Fin.ext (by simp; omega))

private lemma sign_mul_self' {s : SignType} (hs : s ≠ 0) : s * s = 1 := by
  revert hs; cases s <;> decide

private lemma sign_ne_zero_mul {a b : SignType} (ha : a ≠ 0) (hb : b ≠ 0) : -a * b ≠ 0 := by
  revert ha hb; cases a <;> cases b <;> decide

private lemma exists_perm_of_injective_range_eq {E : Type*} {n : ℕ} {f g : Fin n → E}
    (hg : Function.Injective g) (hrange : Set.range f = Set.range g) :
    ∃ σ : Equiv.Perm (Fin n), g = f ∘ σ := by
  have hex : ∀ k : Fin n, ∃ j : Fin n, f j = g k := fun k ↦ by
    rw [← mem_range, hrange]; exact mem_range_self k
  choose σ hσ using hex
  have hσ_inj : Function.Injective σ := fun a b hab ↦ hg (by rw [← hσ, ← hσ, hab])
  exact ⟨Equiv.ofBijective σ ⟨hσ_inj, Finite.injective_iff_surjective.mp hσ_inj⟩,
    funext fun k ↦ (hσ k).symm⟩

private noncomputable def tupleOfCardEquiv {E : Type*} [Fintype E] {k : ℕ} (S : Set E)
    (hS : S.ncard = k) : (toFinite S).toFinset ≃ Fin k :=
  Fintype.equivFinOfCardEq
    (by rw [Fintype.card_coe, ← Set.ncard_eq_toFinset_card S (toFinite S), hS])

private noncomputable def tupleOfCard {E : Type*} [Fintype E] {k : ℕ} (S : Set E)
    (hS : S.ncard = k) : Fin k → E :=
  fun i ↦ ((tupleOfCardEquiv S hS).symm i).val

private lemma injective_tupleOfCard {E : Type*} [Fintype E] {k : ℕ} {S : Set E}
    (hS : S.ncard = k) : Function.Injective (tupleOfCard S hS) :=
  Subtype.val_injective.comp (Equiv.injective _)

private lemma range_tupleOfCard {E : Type*} [Fintype E] {k : ℕ} {S : Set E}
    (hS : S.ncard = k) : Set.range (tupleOfCard S hS) = S := by
  ext x; simp only [tupleOfCard, mem_range]
  refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun hx ↦ ?_⟩
  · have hmem : ((tupleOfCardEquiv S hS).symm j).1 ∈ (toFinite S).toFinset :=
      ((tupleOfCardEquiv S hS).symm j).2
    rw [← hj]
    exact (toFinite S).mem_toFinset.mp hmem
  · exact ⟨tupleOfCardEquiv S hS ⟨x, (toFinite S).mem_toFinset.mpr hx⟩, by simp [tupleOfCardEquiv]⟩

end TupleHelpers

/-! ### 2. Underlying Matroid of a Chirotope -/

section ChirotopeMatroid

variable {E : Type*} [Fintype E] [DecidableEq E] {r : ℕ}

private lemma chirotope_injective_of_ne_zero (χ : Chirotope E r) {b : Fin r → E} (hb : χ b ≠ 0) :
    Function.Injective b :=
  by_contra fun h ↦ hb (χ.toFun_eq_zero_of_not_injective h)

private lemma chirotope_comp_perm_ne_zero (χ : Chirotope E r) {b : Fin r → E} (hb : χ b ≠ 0)
    (σ : Equiv.Perm (Fin r)) : χ (b ∘ σ) ≠ 0 := by
  rw [χ.alternating σ b]
  have hs : SignType.sign (Equiv.Perm.sign σ : ℤ) ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  revert hs hb; generalize SignType.sign (Equiv.Perm.sign σ : ℤ) = s; generalize χ b = t
  cases s <;> cases t <;> decide

private lemma chirotope_base_exchange (χ : Chirotope E r) :
    ExchangeProperty (fun B : Set E ↦ ∃ b : Fin r → E, Set.range b = B ∧ χ b ≠ 0) := by
  rintro B₁ B₂ ⟨b₁, rfl, hb₁⟩ ⟨b₂, rfl, hb₂⟩ x ⟨⟨i₀, rfl⟩, hx₂⟩
  have hinj₁ := chirotope_injective_of_ne_zero χ hb₁
  obtain ⟨k, hk₁, _⟩ := χ.hasBasisExchange hb₁ hb₂ i₀
  let b₁' := Function.update b₁ i₀ (b₂ k)
  have hinj₁' := chirotope_injective_of_ne_zero χ hk₁
  have hy_notMem : b₂ k ∉ Set.range b₁ := by
    rintro ⟨j, hj⟩
    by_cases hji : j = i₀
    · exact hx₂ ⟨k, hji ▸ hj.symm⟩
    · have hEq : b₁' j = b₁' i₀ := by simp [b₁', Function.update_of_ne hji, hj]
      exact hji (hinj₁' hEq)
  refine ⟨b₂ k, ⟨mem_range_self k, hy_notMem⟩, b₁', ?_, hk₁⟩
  ext z; simp only [b₁', mem_range, mem_insert_iff, mem_sdiff, mem_singleton_iff]
  constructor
  · rintro ⟨j, rfl⟩
    by_cases hji : j = i₀
    · subst hji; exact Or.inl (by simp)
    · exact Or.inr ⟨⟨j, by simp [Function.update_of_ne hji]⟩,
        fun hEq ↦ hji (hinj₁ (by simpa [Function.update_of_ne hji] using hEq))⟩
  · rintro (rfl | ⟨⟨j, rfl⟩, hne⟩)
    · exact ⟨i₀, by simp⟩
    · exact ⟨j, by simp [Function.update_of_ne (fun h : j = i₀ ↦ hne (congrArg b₁ h))]⟩

/-- The canonical underlying rank-`r` matroid of a chirotope `χ : OrientedMatroid.Chirotope E r`,
with ground set `Set.univ` and bases `{Set.range b | χ b ≠ 0}`. -/
noncomputable def chirotopeMatroid (χ : Chirotope E r) : Matroid E :=
  Matroid.ofIsBaseOfFinite Set.finite_univ
    (fun B ↦ ∃ b : Fin r → E, Set.range b = B ∧ χ b ≠ 0)
    (let ⟨b, hb⟩ := χ.not_all_zero; ⟨Set.range b, b, rfl, hb⟩)
    (chirotope_base_exchange χ)
    (fun _ _ ↦ subset_univ _)

@[simp] theorem chirotopeMatroid_E (χ : Chirotope E r) :
    (chirotopeMatroid χ).E = Set.univ := by rfl

instance instFiniteChirotopeMatroid (χ : Chirotope E r) : (chirotopeMatroid χ).Finite :=
  ⟨Set.finite_univ⟩

/-- Bases of `chirotopeMatroid χ` are precisely the ranges of tuples `b` with `χ b ≠ 0`. -/
theorem chirotopeMatroid_isBase_iff (χ : Chirotope E r) {B : Set E} :
    (chirotopeMatroid χ).IsBase B ↔ ∃ b : Fin r → E, Set.range b = B ∧ χ b ≠ 0 := by rfl

/-- An injective `r`-tuple `b` satisfies `χ b ≠ 0` iff `Set.range b` is a base of
`chirotopeMatroid χ`. -/
theorem chirotopeMatroid_isBase_iff_of_injective (χ : Chirotope E r) {b : Fin r → E}
    (hb : Function.Injective b) :
    (chirotopeMatroid χ).IsBase (Set.range b) ↔ χ b ≠ 0 := by
  refine ⟨fun ⟨b₀, hrange, hb₀⟩ ↦ ?_, fun h ↦ ⟨b, rfl, h⟩⟩
  obtain ⟨σ, rfl⟩ := exists_perm_of_injective_range_eq hb hrange
  exact chirotope_comp_perm_ne_zero χ hb₀ σ

/-- The rank of `chirotopeMatroid χ` equals `r`. -/
@[simp] theorem chirotopeMatroid_rank (χ : Chirotope E r) : (chirotopeMatroid χ).rank = r := by
  obtain ⟨b, hb⟩ := χ.not_all_zero
  have hB : (chirotopeMatroid χ).IsBase (Set.range b) := ⟨b, rfl, hb⟩
  rw [← hB.ncard_eq_rank, Set.ncard_range_of_injective (chirotope_injective_of_ne_zero χ hb),
    Nat.card_fin]

private lemma chirotope_prependOne_ne_zero_iff (χ : Chirotope E r) (hr : 1 ≤ r) {a : E}
    {u : Fin (r - 1) → E} :
    χ (prependOne a u) ≠ 0 ↔ Function.Injective u ∧ a ∉ Set.range u ∧
      (chirotopeMatroid χ).IsBase (insert a (Set.range u)) := by
  refine ⟨fun hne ↦ ?_, fun ⟨hu, ha, hB⟩ ↦ ?_⟩
  · have hinj := chirotope_injective_of_ne_zero χ hne
    have hu : Function.Injective u := fun i j hij ↦ by
      have hEq : prependOne a u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ =
          prependOne a u ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩ := by
        simpa [prependOne] using hij
      exact Fin.ext (by
        have h1 := congrArg Fin.val (hinj hEq)
        have _ := i.isLt; have _ := j.isLt; dsimp at h1; omega)
    have ha : a ∉ Set.range u := by
      rintro ⟨i, rfl⟩
      have hEq : prependOne (u i) u ⟨0, hr⟩ =
          prependOne (u i) u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ := by
        simp [prependOne]
      have h1 := congrArg Fin.val (hinj hEq); dsimp at h1; omega
    exact ⟨hu, ha, range_prependOne hr a u ▸ ⟨prependOne a u, rfl, hne⟩⟩
  · have hinj := injective_prependOne hu ha
    rwa [← chirotopeMatroid_isBase_iff_of_injective χ hinj, range_prependOne hr]

end ChirotopeMatroid

/-! ### 3. Chirotope Signed Circuits and Oriented Matroid -/

section ChirotopeCircuits

variable {E : Type*} [Fintype E] [DecidableEq E] {r : ℕ}

/-- The signed circuits of a chirotope `χ : OrientedMatroid.Chirotope E r`, consisting of signed
subsets `X` whose support is a circuit of `chirotopeMatroid χ` and whose sign products satisfy
`X i * X j = -χ (prependOne i u) * χ (prependOne j u)` on extending bases. -/
def chirotopeCircuits (χ : Chirotope E r) : Set (SignedSet E) :=
  {X | (chirotopeMatroid χ).IsCircuit X.support ∧
    ∀ i ∈ X.support, ∀ j ∈ X.support, i ≠ j → ∀ u : Fin (r - 1) → E,
      X.support ⊆ insert i (insert j (Set.range u)) → χ (prependOne j u) ≠ 0 →
      X i * X j = -χ (prependOne i u) * χ (prependOne j u)}

theorem chirotopeCircuits_def (χ : Chirotope E r) :
    chirotopeCircuits χ =
      {X | (chirotopeMatroid χ).IsCircuit X.support ∧
        ∀ i ∈ X.support, ∀ j ∈ X.support, i ≠ j → ∀ u : Fin (r - 1) → E,
          X.support ⊆ insert i (insert j (Set.range u)) → χ (prependOne j u) ≠ 0 →
          X i * X j = -χ (prependOne i u) * χ (prependOne j u)} := by rfl

private lemma one_le_of_circuit_pair {χ : Chirotope E r} {C : Set E}
    (hC : (chirotopeMatroid χ).IsCircuit C) {i j : E} (hi : i ∈ C) (hj : j ∈ C) (hij : i ≠ j) :
    1 ≤ r := by
  by_contra! hr0
  have hind := hC.sdiff_singleton_indep hj
  have hle : (C \ {j}).ncard ≤ r := by
    rw [← chirotopeMatroid_rank χ, ← hind.rk_eq_ncard]; exact (chirotopeMatroid χ).rk_le_rank _
  have hpos : 0 < (C \ {j}).ncard := (ncard_pos (toFinite _)).mpr ⟨i, hi, hij⟩
  omega

private lemma prependOne_partner_ne_zero {χ : Chirotope E r} {C : Set E}
    (hC : (chirotopeMatroid χ).IsCircuit C) {i j : E} (hi : i ∈ C) (hj : j ∈ C) (hij : i ≠ j)
    {u : Fin (r - 1) → E} (hCu : C ⊆ insert i (insert j (Set.range u)))
    (hj_ne : χ (prependOne j u) ≠ 0) :
    1 ≤ r ∧ Function.Injective u ∧ i ∉ Set.range u ∧ j ∉ Set.range u ∧ χ (prependOne i u) ≠ 0 := by
  have hr := one_le_of_circuit_pair hC hi hj hij
  obtain ⟨hu, hj_not, hBj⟩ := (chirotope_prependOne_ne_zero_iff χ hr).mp hj_ne
  have hi_not : i ∉ Set.range u := fun hi_in ↦ hC.not_indep (hBj.indep.subset
    (hCu.trans (insert_subset (Or.inr hi_in) Subset.rfl)))
  refine ⟨hr, hu, hi_not, hj_not, (chirotope_prependOne_ne_zero_iff χ hr).mpr ⟨hu, hi_not, ?_⟩⟩
  rw [isBase_iff_indep_closure_eq]
  have hcl_j : j ∈ (chirotopeMatroid χ).closure (insert i (Set.range u)) :=
    (chirotopeMatroid χ).closure_mono
      (fun z (hz : z ∈ C \ {j}) ↦ (hCu hz.1).elim Or.inl fun h ↦ Or.inr (h.resolve_left hz.2))
      (hC.mem_closure_sdiff_singleton_of_mem hj)
  have hcl_eq : (chirotopeMatroid χ).closure (insert i (Set.range u)) = Set.univ :=
    Subset.antisymm (subset_univ _) (by
      rw [← chirotopeMatroid_E χ, ← hBj.closure_eq,
        ← (chirotopeMatroid χ).closure_closure (insert i (Set.range u))]
      exact (chirotopeMatroid χ).closure_subset_closure
        (insert_subset hcl_j ((subset_insert i _).trans ((chirotopeMatroid χ).subset_closure _
          (subset_univ _)))))
  refine ⟨?_, hcl_eq⟩
  have hcard : (insert i (Set.range u)).ncard = r := by
    rw [ncard_insert_of_notMem hi_not (toFinite _), Set.ncard_range_of_injective hu, Nat.card_fin]
    omega
  have hrk : (chirotopeMatroid χ).rk (insert i (Set.range u)) = r := by
    rw [← rk_closure_eq, hcl_eq, ← chirotopeMatroid_E χ, rk_ground, chirotopeMatroid_rank]
  rw [← (chirotopeMatroid χ).nullity_eq_zero_iff_indep (subset_univ _) (toFinite _)]
  have hsum := (chirotopeMatroid χ).rk_add_nullity (X := insert i (Set.range u) ∩
    (chirotopeMatroid χ).E) (toFinite _)
  simp only [chirotopeMatroid_E, inter_univ] at hsum; omega

private lemma chirotope_ratio_eq_of_range_eq (χ : Chirotope E r) (hr : 1 ≤ r) (i j : E)
    {u v : Fin (r - 1) → E} (_hu : Function.Injective u) (hv : Function.Injective v)
    (hrange : Set.range u = Set.range v) :
    χ (prependOne i u) * χ (prependOne j u) = χ (prependOne i v) * χ (prependOne j v) := by
  obtain ⟨τ, rfl⟩ := exists_perm_of_injective_range_eq hv hrange
  let e : Fin r ≃ Option (Fin (r - 1)) :=
    { toFun := fun k ↦ if h : k.val = 0 then none else
        some ⟨k.val - 1, Nat.sub_lt_sub_right (Nat.one_le_iff_ne_zero.mpr h) k.isLt⟩
      invFun := fun o ↦ match o with
        | none => ⟨0, hr⟩
        | some t => ⟨t.val + 1, Nat.add_lt_of_lt_sub t.isLt⟩
      left_inv := fun k ↦ by
        by_cases h : k.val = 0
        · exact Fin.ext (by simp [h])
        · simp only [h, ↓reduceDIte]; have _ := k.isLt; exact Fin.ext (by dsimp; omega)
      right_inv := fun o ↦ by cases o <;> simp }
  let σ : Equiv.Perm (Fin r) := e.trans ((Equiv.optionCongr τ).trans e.symm)
  have hcomp : ∀ a : E, prependOne a (u ∘ τ) = prependOne a u ∘ σ := fun a ↦ by
    ext k; by_cases hk : k.val = 0 <;> simp [σ, e, prependOne, hk]
  rw [hcomp i, hcomp j, χ.alternating σ, χ.alternating σ]
  have hs : SignType.sign (Equiv.Perm.sign σ : ℤ) ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  calc
    χ (prependOne i u) * χ (prependOne j u) =
        (SignType.sign (Equiv.Perm.sign σ : ℤ) * SignType.sign (Equiv.Perm.sign σ : ℤ)) *
          (χ (prependOne i u) * χ (prependOne j u)) := by rw [sign_mul_self' hs, one_mul]
    _ = _ := by ac_rfl

private lemma chirotope_ratio_invariant {χ : Chirotope E r} {C : Set E}
    (hC : (chirotopeMatroid χ).IsCircuit C) {i j : E} (hi : i ∈ C) (hj : j ∈ C) (hij : i ≠ j)
    {u v : Fin (r - 1) → E} (hCu : C ⊆ insert i (insert j (Set.range u)))
    (hju : χ (prependOne j u) ≠ 0) (hCv : C ⊆ insert i (insert j (Set.range v)))
    (hjv : χ (prependOne j v) ≠ 0) :
    χ (prependOne i u) * χ (prependOne j u) = χ (prependOne i v) * χ (prependOne j v) := by
  suffices hstep : ∀ (d : ℕ) (u : Fin (r - 1) → E),
      C ⊆ insert i (insert j (Set.range u)) → χ (prependOne j u) ≠ 0 →
      (Set.range v \ Set.range u).ncard = d →
      χ (prependOne i u) * χ (prependOne j u) = χ (prependOne i v) * χ (prependOne j v) from
    hstep _ u hCu hju rfl
  obtain ⟨hr, hv_inj, _, _, _⟩ := prependOne_partner_ne_zero hC hi hj hij hCv hjv
  intro d; induction d using Nat.strongRecOn with
  | ind d ih =>
    intro u hCu hju hd
    obtain ⟨_, hu_inj, hiu, hju_not, hiu_ne⟩ := prependOne_partner_ne_zero hC hi hj hij hCu hju
    have hcard_u : (Set.range u).ncard = r - 1 := by
      rw [Set.ncard_range_of_injective hu_inj, Nat.card_fin]
    have hcard_v : (Set.range v).ncard = r - 1 := by
      rw [Set.ncard_range_of_injective hv_inj, Nat.card_fin]
    by_cases hvu : Set.range v ⊆ Set.range u
    · have hEq := eq_of_subset_of_ncard_le hvu (by rw [hcard_u, hcard_v]) (toFinite _)
      exact chirotope_ratio_eq_of_range_eq χ hr i j hu_inj hv_inj hEq.symm
    · obtain ⟨p, hxp_not_v⟩ : ∃ p : Fin (r - 1), u p ∉ Set.range v := by
        obtain ⟨x, ⟨p, rfl⟩, hxv⟩ := not_subset.mp fun hsub ↦ hvu
          (eq_of_subset_of_ncard_le hsub (by rw [hcard_v, hcard_u]) (toFinite _)).symm.subset
        exact ⟨p, hxv⟩
      have hp_lt := p.isLt
      have hr2 : 2 ≤ r := by omega
      let p' : Fin r := ⟨p.val + 1, Nat.add_lt_of_lt_sub hp_lt⟩
      obtain ⟨q, hq_ne, _⟩ := χ.hasBasisExchange hju hjv p'
      let y := prependOne j v q
      have hupd_eq :
          Function.update (prependOne j u) p' y = prependOne j (Function.update u p y) := by
        ext k
        by_cases hk0 : k.val = 0
        · have hkp : k ≠ p' := fun h ↦ by have := congrArg Fin.val h; simp [p'] at this; omega
          simp [prependOne, hk0, Function.update_of_ne hkp]
        · by_cases hkp : k = p'
          · subst hkp; simp [prependOne, p']
          · have hne : (⟨k.val - 1,
                Nat.sub_lt_sub_right (Nat.one_le_iff_ne_zero.mpr hk0) k.isLt⟩ : Fin (r - 1)) ≠ p :=
              fun h ↦ hkp (Fin.ext (by
                have h1 := congrArg Fin.val h; have _ := k.isLt; dsimp [p'] at h1 ⊢; omega))
            simp [prependOne, hk0, Function.update_of_ne hkp, Function.update_of_ne hne]
      let u' := Function.update u p y
      have hju' : χ (prependOne j u') ≠ 0 := hupd_eq ▸ hq_ne
      have hCu' : C ⊆ insert i (insert j (Set.range u')) := fun z hz ↦ by
        rcases hCu hz with rfl | rfl | ⟨t, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · have htp : t ≠ p := fun h ↦ by
            subst h
            rcases hCv hz with h1 | h2 | hzv
            · exact hiu ⟨t, h1⟩
            · exact hju_not ⟨t, h2⟩
            · exact hxp_not_v hzv
          exact Or.inr (Or.inr ⟨t, by simp [u', Function.update_of_ne htp]⟩)
      obtain ⟨_, hu'_inj, _, hju'_not, hiu'_ne⟩ :=
        prependOne_partner_ne_zero hC hi hj hij hCu' hju'
      have hy_in_v : y ∈ Set.range v := by
        have hy_mem : y ∈ Set.range (prependOne j v) := ⟨q, rfl⟩
        rw [range_prependOne hr] at hy_mem
        exact hy_mem.resolve_left fun hyj ↦ hju'_not ⟨p, by simp [u', hyj]⟩
      have hy_not_u : y ∉ Set.range u := by
        rintro ⟨t, hyt⟩
        have htp : t ≠ p := fun h ↦ hxp_not_v (h ▸ hyt ▸ hy_in_v)
        exact htp (hu'_inj (by simp [u', Function.update_of_ne htp, hyt]))
      have hrange_u' : Set.range u' = insert y (Set.range u \ {u p}) := by
        ext z; simp only [u', mem_range, mem_insert_iff, mem_sdiff, mem_singleton_iff]
        constructor
        · rintro ⟨t, rfl⟩
          by_cases h : t = p
          · exact Or.inl (by simp [h])
          · exact Or.inr ⟨⟨t, by simp [Function.update_of_ne h]⟩,
              fun hEq ↦ h (hu_inj (by simpa [Function.update_of_ne h] using hEq))⟩
        · rintro (rfl | ⟨⟨t, rfl⟩, hne⟩)
          · exact ⟨p, by simp⟩
          · exact ⟨t, by simp [Function.update_of_ne (fun h : t = p ↦ hne (congrArg u h))]⟩
      have hdiff_ssub : Set.range v \ Set.range u' ⊂ Set.range v \ Set.range u := by
        refine ssubset_iff_subset_not_subset.mpr ⟨fun z ⟨hzv, hzu'⟩ ↦ ⟨hzv, fun hzu ↦ hzu' ?_⟩,
          fun hsub ↦ (hsub ⟨hy_in_v, hy_not_u⟩).2 (hrange_u' ▸ mem_insert y _)⟩
        rw [hrange_u']; exact Or.inr ⟨hzu, fun hzx ↦ hxp_not_v (hzx ▸ hzv)⟩
      suffices h1 : χ (prependOne i u) * χ (prependOne j u) =
          χ (prependOne i u') * χ (prependOne j u') from
        h1.trans (ih _ (hd ▸ ncard_lt_ncard hdiff_ssub (toFinite _)) u' hCu' hju' rfl)
      let U₀ := Set.range u \ {u p}
      have hU₀_card : U₀.ncard = r - 2 := by
        have h1 : U₀.ncard + 1 = (Set.range u).ncard :=
          ncard_sdiff_singleton_add_one (mem_range_self p) (toFinite (Set.range u))
        omega
      let γ := tupleOfCard U₀ hU₀_card
      let γ' := castFinSubTwo γ
      have hγ'_inj : Function.Injective γ' := injective_castFinSubTwo (injective_tupleOfCard _)
      have hγ'_range : Set.range γ' = U₀ :=
        (range_castFinSubTwo γ).trans (range_tupleOfCard hU₀_card)
      let w := prependOne (r := r - 1) (u p) γ'
      let w' := prependOne (r := r - 1) y γ'
      have hw_inj : Function.Injective w :=
        injective_prependOne hγ'_inj (by rw [hγ'_range]; exact fun h ↦ h.2 rfl)
      have hw'_inj : Function.Injective w' := injective_prependOne hγ'_inj
        (by rw [hγ'_range]; exact fun h ↦ hy_not_u h.1)
      have hw_range : Set.range u = Set.range w := by
        rw [range_prependOne (by omega), hγ'_range, insert_sdiff_singleton,
          insert_eq_of_mem (mem_range_self p)]
      have hw'_range : Set.range u' = Set.range w' := by
        rw [hrange_u', range_prependOne (by omega), hγ'_range]
      rw [chirotope_ratio_eq_of_range_eq χ hr i j hu_inj hw_inj hw_range,
        chirotope_ratio_eq_of_range_eq χ hr i j hu'_inj hw'_inj hw'_range]
      have hp_iw : prependOne i w = prependTwo i (u p) γ :=
        prependOne_prependOne_eq_prependTwo hr2 i (u p) γ
      have hp_jw : prependOne j w = prependTwo j (u p) γ :=
        prependOne_prependOne_eq_prependTwo hr2 j (u p) γ
      have hp_iw' : prependOne i w' = prependTwo i y γ :=
        prependOne_prependOne_eq_prependTwo hr2 i y γ
      have hp_jw' : prependOne j w' = prependTwo j y γ :=
        prependOne_prependOne_eq_prependTwo hr2 j y γ
      have hij_zero : χ (prependTwo i j γ) = 0 := by
        by_contra hij_ne
        have hBij : (chirotopeMatroid χ).IsBase (Set.range (prependTwo i j γ)) :=
          ⟨_, rfl, hij_ne⟩
        have hC_sub : C ⊆ Set.range (prependTwo i j γ) := by
          rw [← prependOne_prependOne_eq_prependTwo hr2 i j γ, range_prependOne hr,
            range_prependOne (by omega), hγ'_range]
          intro z hz
          rcases hCu hz with rfl | rfl | hzu
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · refine Or.inr (Or.inr ⟨hzu, fun hzx ↦ ?_⟩)
            rcases hCv hz with rfl | rfl | hzv
            · exact hiu (hzx ▸ hzu)
            · exact hju_not (hzx ▸ hzu)
            · exact hxp_not_v (hzx ▸ hzv)
        exact hC.not_indep (hBij.indep.subset hC_sub)
      have hA : χ (prependTwo i (u p) γ) ≠ 0 := by
        have := chirotope_ratio_eq_of_range_eq χ hr i j hu_inj hw_inj hw_range
        rw [hp_iw, hp_jw] at this
        intro h0; rw [h0, zero_mul] at this
        exact (mul_ne_zero hiu_ne hju) this
      have hB : χ (prependTwo j (u p) γ) ≠ 0 := by
        have := chirotope_ratio_eq_of_range_eq χ hr i j hu_inj hw_inj hw_range
        rw [hp_iw, hp_jw] at this
        intro h0; rw [h0, mul_zero] at this
        exact (mul_ne_zero hiu_ne hju) this
      have hA' : χ (prependTwo i y γ) ≠ 0 := by
        have := chirotope_ratio_eq_of_range_eq χ hr i j hu'_inj hw'_inj hw'_range
        rw [hp_iw', hp_jw'] at this
        intro h0; rw [h0, zero_mul] at this
        exact (mul_ne_zero hiu'_ne hju') this
      have hB' : χ (prependTwo j y γ) ≠ 0 := by
        have := chirotope_ratio_eq_of_range_eq χ hr i j hu'_inj hw'_inj hw'_range
        rw [hp_iw', hp_jw'] at this
        intro h0; rw [h0, mul_zero] at this
        exact (mul_ne_zero hiu'_ne hju') this
      have hgp1 : 0 ≤ χ (prependTwo i y γ) * χ (prependTwo j (u p) γ) →
          0 ≤ χ (prependTwo i (u p) γ) * χ (prependTwo j y γ) := fun h1 ↦
        χ.grassmannPlucker hr2 i j (u p) y γ h1 (by simp [hij_zero])
      have hgp2 : 0 ≤ χ (prependTwo i (u p) γ) * χ (prependTwo j y γ) →
          0 ≤ χ (prependTwo i y γ) * χ (prependTwo j (u p) γ) := fun h1 ↦
        χ.grassmannPlucker hr2 i j y (u p) γ h1 (by simp [hij_zero])
      rw [hp_iw, hp_jw, hp_iw', hp_jw']
      revert hA hB hA' hB' hgp1 hgp2
      generalize χ (prependTwo i (u p) γ) = a
      generalize χ (prependTwo j (u p) γ) = b
      generalize χ (prependTwo i y γ) = a'
      generalize χ (prependTwo j y γ) = b'
      cases a <;> cases b <;> cases a' <;> cases b' <;> decide

private lemma prependTwo_swap_first (χ : Chirotope E r) (hr : 2 ≤ r) (a b : E)
    (γ : Fin (r - 2) → E) :
    χ (prependTwo b a γ) = -χ (prependTwo a b γ) := by
  let i₀ : Fin r := ⟨0, by omega⟩
  let i₁ : Fin r := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hcomp : prependTwo b a γ = prependTwo a b γ ∘ Equiv.swap i₀ i₁ := by
    ext k
    rw [Function.comp_apply, prependTwo_def, prependTwo_def]
    by_cases hk0 : k = i₀
    · subst hk0; simp [i₀, i₁]
    by_cases hk1 : k = i₁
    · subst hk1; simp [i₀, i₁]
    · have h0 : k.val ≠ 0 := fun h ↦ hk0 (Fin.ext h)
      have h1 : k.val ≠ 1 := fun h ↦ hk1 (Fin.ext h)
      simp [Equiv.swap_apply_of_ne_of_ne hk0 hk1, h0, h1]
  rw [hcomp, χ.apply_comp_swap h01]

/-- `chirotopeCircuits χ` is a circuit signature of `chirotopeMatroid χ` (Björner et al.
Lemma 3.5.7). -/
theorem isCircuitSignature_chirotopeCircuits (χ : Chirotope E r) :
    IsCircuitSignature (chirotopeMatroid χ) (chirotopeCircuits χ) := by
  classical
  rw [isCircuitSignature_def]
  refine ⟨fun X hX ↦ ⟨hX.1, SignedSet.support_neg X ▸ hX.1, fun i hi j hj hij u hCu hju ↦ ?_⟩,
    fun C hC ↦ ?_, fun X hX Y hY hsupp ↦ ?_⟩
  · rw [SignedSet.neg_apply, SignedSet.neg_apply, neg_mul_neg]
    exact hX.2 i (SignedSet.support_neg X ▸ hi) j (SignedSet.support_neg X ▸ hj) hij u
      (SignedSet.support_neg X ▸ hCu) hju
  · obtain ⟨c₀, hc₀⟩ := hC.nonempty
    obtain ⟨B₀, hB₀_bas, hCB₀⟩ := (hC.sdiff_singleton_indep hc₀).subset_isBasis_of_subset
      (subset_univ _) (subset_univ _)
    have hB₀ : (chirotopeMatroid χ).IsBase B₀ := isBase_iff_indep_closure_eq.mpr
      ⟨hB₀_bas.indep, Subset.antisymm (subset_univ _) (by
        rw [hB₀_bas.closure_eq_closure, ← chirotopeMatroid_E χ, closure_ground])⟩
    have hc₀B₀ : c₀ ∉ B₀ := fun hc₀_in ↦ hC.not_indep (hB₀.indep.subset fun z hz ↦
      by_cases (fun hzc : z = c₀ ↦ hzc ▸ hc₀_in) fun hzc ↦ hCB₀ ⟨hz, hzc⟩)
    have hC_sub_B₀ : C ⊆ insert c₀ B₀ := fun z hz ↦
      by_cases (fun hzc : z = c₀ ↦ Or.inl hzc) fun hzc ↦ Or.inr (hCB₀ ⟨hz, hzc⟩)
    have hcard_minus : ∀ {x : E}, x ∈ C → x ≠ c₀ → (B₀ \ {x}).ncard = r - 1 := fun {x} hx hxc ↦ by
      have hxB₀ : x ∈ B₀ := hCB₀ ⟨hx, hxc⟩
      have h1 := ncard_sdiff_singleton_add_one hxB₀ (toFinite B₀)
      have h2 : B₀.ncard = r := hB₀.ncard_eq_rank.trans (chirotopeMatroid_rank χ)
      omega
    let X : SignedSet E := ⟨fun x ↦
      if hx : x ∈ C then
        if hxc : x = c₀ then 1
        else -χ (prependOne c₀ (tupleOfCard (B₀ \ {x}) (hcard_minus hx hxc))) *
          χ (prependOne x (tupleOfCard (B₀ \ {x}) (hcard_minus hx hxc)))
      else 0⟩
    have hX_spec : ∀ {x : E} (hx : x ∈ C) (hxc : x ≠ c₀),
        let u := tupleOfCard (B₀ \ {x}) (hcard_minus hx hxc)
        χ (prependOne x u) ≠ 0 ∧ χ (prependOne c₀ u) ≠ 0 ∧
          X x = -χ (prependOne c₀ u) * χ (prependOne x u) := by
      intro x hx hxc
      have hr := one_le_of_circuit_pair hC hx hc₀ hxc
      let u := tupleOfCard (B₀ \ {x}) (hcard_minus hx hxc)
      have hu_inj : Function.Injective u := injective_tupleOfCard _
      have hu_range : Set.range u = B₀ \ {x} := range_tupleOfCard _
      have hxB₀ : x ∈ B₀ := hCB₀ ⟨hx, hxc⟩
      have hxu : χ (prependOne x u) ≠ 0 := (chirotope_prependOne_ne_zero_iff χ hr).mpr
        ⟨hu_inj, hu_range ▸ fun h ↦ h.2 rfl,
          by rwa [hu_range, insert_sdiff_singleton, insert_eq_of_mem hxB₀]⟩
      have hCu : C ⊆ insert c₀ (insert x (Set.range u)) := by
        rwa [hu_range, insert_sdiff_singleton, insert_eq_of_mem hxB₀]
      have hc₀u : χ (prependOne c₀ u) ≠ 0 :=
        (prependOne_partner_ne_zero hC hc₀ hx hxc.symm hCu hxu).2.2.2.2
      exact ⟨hxu, hc₀u, by simp [X, hx, hxc]⟩
    have hX_supp : X.support = C := by
      ext x; by_cases hx : x ∈ C
      · refine ⟨fun _ ↦ hx, fun _ ↦ ?_⟩
        by_cases hxc : x = c₀
        · rw [hxc]; simp [X, hc₀]
        · obtain ⟨hxu, hc₀u, hEq⟩ := hX_spec hx hxc
          rw [SignedSet.mem_support_iff, hEq]; exact sign_ne_zero_mul hc₀u hxu
      · simp [X, hx]
    refine ⟨X, ⟨hX_supp ▸ hC, fun i hi j hj hij u hCu hju ↦ ?_⟩, hX_supp⟩
    rw [hX_supp] at hi hj hCu
    have hXc₀ : X c₀ = 1 := by simp [X, hc₀]
    rcases eq_or_ne j c₀ with hjc | hjc
    · rw [hjc] at hij hCu hju ⊢
      obtain ⟨_, hc₀u₀, hXi⟩ := hX_spec hi hij
      let u₀ := tupleOfCard (B₀ \ {i}) (hcard_minus hi hij)
      have hCu₀ : C ⊆ insert i (insert c₀ (Set.range u₀)) := by
        rw [insert_comm, range_tupleOfCard, insert_sdiff_singleton,
          insert_eq_of_mem (hCB₀ ⟨hi, hij⟩)]
        exact hC_sub_B₀
      have hinv := chirotope_ratio_invariant hC hi hc₀ hij hCu₀ hc₀u₀ hCu hju
      rw [hXi, hXc₀, mul_one, neg_mul, mul_comm (χ (prependOne c₀ u₀)), hinv, ← neg_mul]
    rcases eq_or_ne i c₀ with hic | hic
    · rw [hic] at hij hCu ⊢
      obtain ⟨hju₀, _, hXj⟩ := hX_spec hj hjc
      let u₀ := tupleOfCard (B₀ \ {j}) (hcard_minus hj hjc)
      have hCu₀ : C ⊆ insert c₀ (insert j (Set.range u₀)) := by
        rw [range_tupleOfCard, insert_sdiff_singleton, insert_eq_of_mem (hCB₀ ⟨hj, hjc⟩)]
        exact hC_sub_B₀
      have hinv := chirotope_ratio_invariant hC hc₀ hj hij hCu₀ hju₀ hCu hju
      rw [hXc₀, one_mul, hXj, neg_mul, hinv, ← neg_mul]
    · have hiB₀ : i ∈ B₀ := hCB₀ ⟨hi, hic⟩
      have hjB₀ : j ∈ B₀ := hCB₀ ⟨hj, hjc⟩
      have hr2 : 2 ≤ r := by
        have hle : ({i, j} : Set E).ncard ≤ B₀.ncard :=
          ncard_le_ncard (insert_subset hiB₀ (singleton_subset_iff.mpr hjB₀)) (toFinite B₀)
        rw [ncard_pair hij, hB₀.ncard_eq_rank, chirotopeMatroid_rank] at hle; exact hle
      let U := B₀ \ {i, j}
      have hU_card : U.ncard = r - 2 := by
        rw [ncard_sdiff (insert_subset hiB₀ (singleton_subset_iff.mpr hjB₀)) (toFinite _),
          ncard_pair hij, hB₀.ncard_eq_rank, chirotopeMatroid_rank]
      let γ := tupleOfCard U hU_card
      let γ' := castFinSubTwo γ
      have hγ'_inj : Function.Injective γ' := injective_castFinSubTwo (injective_tupleOfCard _)
      have hγ'_range : Set.range γ' = U :=
        (range_castFinSubTwo γ).trans (range_tupleOfCard hU_card)
      let wi := prependOne (r := r - 1) j γ'
      let wj := prependOne (r := r - 1) i γ'
      let wc := prependOne (r := r - 1) c₀ γ'
      have hwi_inj : Function.Injective wi :=
        injective_prependOne hγ'_inj (by rw [hγ'_range]; exact fun h ↦ h.2 (Or.inr rfl))
      have hwj_inj : Function.Injective wj :=
        injective_prependOne hγ'_inj (by rw [hγ'_range]; exact fun h ↦ h.2 (Or.inl rfl))
      have hwi_range : Set.range (tupleOfCard (B₀ \ {i}) (hcard_minus hi hic)) = Set.range wi := by
        rw [range_tupleOfCard, range_prependOne (by omega), hγ'_range]
        ext z; simp only [U, mem_sdiff, mem_insert_iff, mem_singleton_iff]
        exact ⟨fun ⟨hzB, hzi⟩ ↦ by_cases (fun hzj : z = j ↦ Or.inl hzj)
            fun hzj ↦ Or.inr ⟨hzB, not_or.mpr ⟨hzi, hzj⟩⟩,
          fun h ↦ h.elim (fun hzj ↦ ⟨hzj ▸ hjB₀, hzj ▸ hij.symm⟩) fun ⟨hzB, hnot⟩ ↦
            ⟨hzB, fun hzi ↦ hnot (Or.inl hzi)⟩⟩
      have hwj_range : Set.range (tupleOfCard (B₀ \ {j}) (hcard_minus hj hjc)) = Set.range wj := by
        rw [range_tupleOfCard, range_prependOne (by omega), hγ'_range]
        ext z; simp only [U, mem_sdiff, mem_insert_iff, mem_singleton_iff]
        exact ⟨fun ⟨hzB, hzj⟩ ↦ by_cases (fun hzi : z = i ↦ Or.inl hzi)
            fun hzi ↦ Or.inr ⟨hzB, not_or.mpr ⟨hzi, hzj⟩⟩,
          fun h ↦ h.elim (fun hzi ↦ ⟨hzi ▸ hiB₀, hzi ▸ hij⟩) fun ⟨hzB, hnot⟩ ↦
            ⟨hzB, fun hzj ↦ hnot (Or.inr hzj)⟩⟩
      obtain ⟨hiu₀, hc₀u₀, hXi⟩ := hX_spec hi hic
      obtain ⟨_, _, hXj⟩ := hX_spec hj hjc
      have hXi' : X i = -χ (prependTwo c₀ j γ) * χ (prependTwo i j γ) := by
        rw [hXi, neg_mul, chirotope_ratio_eq_of_range_eq χ (by omega) c₀ i
          (injective_tupleOfCard _) hwi_inj hwi_range,
          prependOne_prependOne_eq_prependTwo hr2 c₀ j γ,
          prependOne_prependOne_eq_prependTwo hr2 i j γ, ← neg_mul]
      have hXj' : X j = -χ (prependTwo c₀ i γ) * χ (prependTwo j i γ) := by
        rw [hXj, neg_mul, chirotope_ratio_eq_of_range_eq χ (by omega) c₀ j
          (injective_tupleOfCard _) hwj_inj hwj_range,
          prependOne_prependOne_eq_prependTwo hr2 c₀ i γ,
          prependOne_prependOne_eq_prependTwo hr2 j i γ, ← neg_mul]
      have hij_ne : χ (prependTwo i j γ) ≠ 0 := by
        have h := chirotope_ratio_eq_of_range_eq χ (by omega) c₀ i
          (injective_tupleOfCard _) hwi_inj hwi_range
        rw [prependOne_prependOne_eq_prependTwo hr2 c₀ j γ,
          prependOne_prependOne_eq_prependTwo hr2 i j γ] at h
        intro h0; rw [h0, mul_zero] at h; exact (mul_ne_zero hc₀u₀ hiu₀) h
      have hCwc : C ⊆ insert i (insert j (Set.range wc)) := by
        rw [range_prependOne (by omega), hγ'_range]
        intro z hz; rcases hC_sub_B₀ hz with rfl | hzB
        · exact Or.inr (Or.inr (Or.inl rfl))
        · by_cases hzi : z = i
          · exact Or.inl hzi
          by_cases hzj : z = j
          · exact Or.inr (Or.inl hzj)
          · exact Or.inr (Or.inr (Or.inr ⟨hzB, not_or.mpr ⟨hzi, hzj⟩⟩))
      have hjwc : χ (prependOne j wc) ≠ 0 := by
        rw [prependOne_prependOne_eq_prependTwo hr2 j c₀ γ, prependTwo_swap_first χ hr2 c₀ j γ]
        have h := chirotope_ratio_eq_of_range_eq χ (by omega) c₀ i
          (injective_tupleOfCard _) hwi_inj hwi_range
        rw [prependOne_prependOne_eq_prependTwo hr2 c₀ j γ] at h
        intro h0
        have hc0 : χ (prependTwo c₀ j γ) = 0 := by
          revert h0; generalize χ (prependTwo c₀ j γ) = s; cases s <;> decide
        rw [hc0, zero_mul] at h; exact (mul_ne_zero hc₀u₀ hiu₀) h
      have hinv := chirotope_ratio_invariant hC hi hj hij hCwc hjwc hCu hju
      rw [neg_mul, ← hinv, prependOne_prependOne_eq_prependTwo hr2 i c₀ γ,
        prependOne_prependOne_eq_prependTwo hr2 j c₀ γ,
        prependTwo_swap_first χ hr2 c₀ i γ, prependTwo_swap_first χ hr2 c₀ j γ,
        hXi', hXj', prependTwo_swap_first χ hr2 i j γ]
      revert hij_ne
      generalize χ (prependTwo i j γ) = sij
      generalize χ (prependTwo c₀ i γ) = sci
      generalize χ (prependTwo c₀ j γ) = scj
      cases sij <;> cases sci <;> cases scj <;> decide
  · obtain ⟨c₀, hc₀⟩ := hX.1.nonempty
    have hc₀Y : c₀ ∈ Y.support := hsupp ▸ hc₀
    have heq_or_neg : X c₀ = Y c₀ ∨ X c₀ = -Y c₀ := by
      have hx0 : X c₀ ≠ 0 := SignedSet.mem_support_iff.mp hc₀
      have hy0 : Y c₀ ≠ 0 := SignedSet.mem_support_iff.mp hc₀Y
      revert hx0 hy0; generalize X c₀ = a; generalize Y c₀ = b; cases a <;> cases b <;> decide
    have hrel : ∀ x ∈ X.support, x ≠ c₀ → X x * X c₀ = Y x * Y c₀ := fun x hx hxc ↦ by
      have hr := one_le_of_circuit_pair hX.1 hx hc₀ hxc
      obtain ⟨B₀, hB₀_bas, hCB₀⟩ := (hX.1.sdiff_singleton_indep hc₀).subset_isBasis_of_subset
        (subset_univ _) (subset_univ _)
      have hB₀ : (chirotopeMatroid χ).IsBase B₀ := isBase_iff_indep_closure_eq.mpr
        ⟨hB₀_bas.indep, Subset.antisymm (subset_univ _) (by
          rw [hB₀_bas.closure_eq_closure, ← chirotopeMatroid_E χ, closure_ground])⟩
      have hxB₀ : x ∈ B₀ := hCB₀ ⟨hx, hxc⟩
      have hcard : (B₀ \ {x}).ncard = r - 1 := by
        have h1 := ncard_sdiff_singleton_add_one hxB₀ (toFinite B₀)
        have h2 : B₀.ncard = r := hB₀.ncard_eq_rank.trans (chirotopeMatroid_rank χ); omega
      let u := tupleOfCard (B₀ \ {x}) hcard
      have hxu : χ (prependOne x u) ≠ 0 := (chirotope_prependOne_ne_zero_iff χ hr).mpr
        ⟨injective_tupleOfCard hcard, range_tupleOfCard hcard ▸ fun h ↦ h.2 rfl,
          by rwa [range_tupleOfCard, insert_sdiff_singleton, insert_eq_of_mem hxB₀]⟩
      have hCu : X.support ⊆ insert c₀ (insert x (Set.range u)) := by
        rw [range_tupleOfCard, insert_sdiff_singleton, insert_eq_of_mem hxB₀]
        exact fun z hz ↦ by_cases (fun hzc : z = c₀ ↦ Or.inl hzc) fun hzc ↦ Or.inr (hCB₀ ⟨hz, hzc⟩)
      have hc₀u : χ (prependOne c₀ u) ≠ 0 :=
        (prependOne_partner_ne_zero hX.1 hc₀ hx hxc.symm hCu hxu).2.2.2.2
      have hCu' : X.support ⊆ insert x (insert c₀ (Set.range u)) := insert_comm c₀ x _ ▸ hCu
      exact (hX.2 x hx c₀ hc₀ hxc u hCu' hc₀u).trans
        (hY.2 x (hsupp ▸ hx) c₀ hc₀Y hxc u (hsupp ▸ hCu') hc₀u).symm
    rcases heq_or_neg with hsame | hopp
    · left; refine SignedSet.ext_of_support_subset Subset.rfl hsupp.symm.subset fun x hx ↦ ?_
      by_cases hxc : x = c₀
      · exact hxc ▸ hsame
      · have h := hrel x hx hxc; rw [hsame] at h
        have hy0 : Y c₀ ≠ 0 := SignedSet.mem_support_iff.mp hc₀Y
        revert h hy0; generalize X x = a; generalize Y x = b; generalize Y c₀ = c
        cases a <;> cases b <;> cases c <;> decide
    · right; refine SignedSet.ext_of_support_subset Subset.rfl
        ((SignedSet.support_neg Y).trans hsupp.symm).subset fun x hx ↦ ?_
      simp only [SignedSet.neg_apply]
      by_cases hxc : x = c₀
      · exact hxc ▸ hopp
      · have h := hrel x hx hxc; rw [hopp] at h
        have hy0 : Y c₀ ≠ 0 := SignedSet.mem_support_iff.mp hc₀Y
        revert h hy0; generalize X x = a; generalize Y x = b; generalize Y c₀ = c
        cases a <;> cases b <;> cases c <;> decide

private lemma sign_neg_eq_of_ne {a b : SignType} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≠ b) :
    -a = b := by revert h ha hb; cases a <;> cases b <;> decide

private lemma sign_eq_neg_of_ne' {a b : SignType} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≠ b) :
    a = -b := by revert h ha hb; cases a <;> cases b <;> decide

private lemma sign_cancel_left {a b c : SignType} (hc : c ≠ 0) (h : c * a = c * b) : a = b := by
  revert h hc; cases a <;> cases b <;> cases c <;> decide

private lemma sign_cancel_right {a b c : SignType} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  revert h hc; cases a <;> cases b <;> cases c <;> decide

private lemma sign_sdiff_algebra {sp sq se yq : SignType} (hse : se ≠ 0)
    (hy : yq * -1 = -sq * se) : -sp * sq = -sp * se * yq := by
  revert hy hse; cases sp <;> cases sq <;> cases se <;> cases yq <;> decide

private lemma sign_gp_contra {sfg szg szf sef seg sez zz zf zg : SignType}
    (hfg_ne : sfg ≠ 0) (hzg_ne : szg ≠ 0) (hzf_ne : szf ≠ 0) (hez_ne : sez ≠ 0)
    (eq1 : zz * zf = -szg * sfg) (eq2 : zz * zg = -szf * -sfg)
    (eq3 : -zz * 1 = -szf * sef) (eq4 : zf * 1 = szf * sez)
    (eq5 : -zz * -1 = -szg * seg) (eq6 : zg * -1 = szg * sez)
    (hgp_pos : 0 ≤ seg * szf → 0 ≤ sfg * sez → 0 ≤ sef * szg)
    (hgp_neg : 0 ≤ szg * sef → 0 ≤ sfg * -sez → 0 ≤ szf * seg) : False := by
  have hzz1 : zz = szf * sef := by revert eq3; cases zz <;> cases szf <;> cases sef <;> decide
  have hzf1 : zf = szf * sez := by revert eq4; cases zf <;> cases szf <;> cases sez <;> decide
  have hzz2 : zz = -szg * seg := by revert eq5; cases zz <;> cases szg <;> cases seg <;> decide
  have hzg2 : zg = -szg * sez := by revert eq6; cases zg <;> cases szg <;> cases sez <;> decide
  have hprod1 : sef * sez = -szg * sfg := by
    rw [hzz1, hzf1] at eq1
    have hsq : (szf * sef) * (szf * sez) = (szf * szf) * (sef * sez) := by ac_rfl
    rwa [hsq, sign_mul_self' hzf_ne, one_mul] at eq1
  have hprod2 : seg * sez = -szf * -sfg := by
    rw [hzz2, hzg2] at eq2
    have hsq : (-szg * seg) * (-szg * sez) = ((-szg) * (-szg)) * (seg * sez) := by ac_rfl
    have hnzg : -szg ≠ 0 := fun h ↦ hzg_ne (SignType.neg_eq_zero_iff.mp h)
    rwa [hsq, sign_mul_self' hnzg, one_mul] at eq2
  have hrel1 : sef * szg = -(sfg * sez) := by
    revert hprod1 hez_ne hzg_ne
    cases sef <;> cases sez <;> cases szg <;> cases sfg <;> decide
  have hrel2 : seg * szf = sfg * sez := by
    revert hprod2 hez_ne hzf_ne
    cases seg <;> cases sez <;> cases szf <;> cases sfg <;> decide
  rw [mul_comm szg sef, mul_comm szf seg, mul_neg] at hgp_neg
  rw [hrel1, hrel2] at hgp_pos hgp_neg
  have hp_ne : sfg * sez ≠ 0 := mul_ne_zero hfg_ne hez_ne
  revert hp_ne hgp_pos hgp_neg
  generalize sfg * sez = p
  cases p <;> decide

omit [Fintype E] [DecidableEq E] in
private lemma quad_fgez (e f g z : E) : ({f, g, e, z} : Set E) = {e, f, g, z} := by
  ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto
omit [Fintype E] [DecidableEq E] in
private lemma quad_zgef (e f g z : E) : ({z, g, e, f} : Set E) = {e, f, g, z} := by
  ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto
omit [Fintype E] [DecidableEq E] in
private lemma quad_zfeg (e f g z : E) : ({z, f, e, g} : Set E) = {e, f, g, z} := by
  ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto
omit [Fintype E] [DecidableEq E] in
private lemma quad_zefg (e f g z : E) : ({z, e, f, g} : Set E) = {e, f, g, z} := by
  ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto
omit [Fintype E] [DecidableEq E] in
private lemma quad_zegf (e f g z : E) : ({z, e, g, f} : Set E) = {e, f, g, z} := by
  ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto
omit [Fintype E] [DecidableEq E] in
private lemma quad_egfz (e f g z : E) : ({e, g, f, z} : Set E) = {e, f, g, z} := by
  ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto
omit [Fintype E] [DecidableEq E] in
private lemma quad_ezfg (e f g z : E) : ({e, z, f, g} : Set E) = {e, f, g, z} := by
  ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto
omit [Fintype E] [DecidableEq E] in
private lemma quad_zfge (e f g z : E) : ({z, f, g, e} : Set E) = {e, f, g, z} := by
  ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto
omit [Fintype E] [DecidableEq E] in
private lemma quad_zgfe (e f g z : E) : ({z, g, f, e} : Set E) = {e, f, g, z} := by
  ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto
omit [Fintype E] [DecidableEq E] in
private lemma quad_fezg (e f g z : E) : ({f, e, z, g} : Set E) = {e, f, g, z} := by
  ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto
omit [Fintype E] [DecidableEq E] in
private lemma quad_gezf (e f g z : E) : ({g, e, z, f} : Set E) = {e, f, g, z} := by
  ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto

omit [Fintype E] [DecidableEq E] in
private lemma isBase_sdiff_two_of_rk_card {M : Matroid E} [M.Finite] (hME : M.E = Set.univ)
    (hrank : M.rank = r) {S : Set E} (hrkS : M.rk S = r) (hS_card : S.ncard = r + 2)
    {p q : E} {C₀ : Set E} (hpS : p ∈ S) (hqC₀ : q ∈ C₀) (hC₀_sub : C₀ ⊆ S \ {p})
    (hC₀ : M.IsCircuit C₀) (hp_cl : p ∈ M.closure (S \ {p})) : M.IsBase (S \ {p, q}) := by
  classical
  have hcard_Sp : (S \ {p}).ncard = r + 1 := by
    have := ncard_sdiff_singleton_add_one hpS (M.ground_finite.subset (hME.symm ▸ subset_univ _))
    omega
  have hrk_Sp : M.rk (S \ {p}) = r := by
    rw [← rk_closure_eq, ← closure_insert_eq_of_mem_closure hp_cl,
      insert_sdiff_singleton, insert_eq_of_mem hpS, rk_closure_eq, hrkS]
  have hcard_Spq : (S \ {p, q}).ncard = r := by
    have h1 : S \ {p, q} = (S \ {p}) \ {q} := by ext x; simp [and_assoc, not_or]
    rw [h1]
    have h2 := ncard_sdiff_singleton_add_one (hC₀_sub hqC₀)
      (M.ground_finite.subset (hME.symm ▸ subset_univ _))
    omega
  have hind : M.Indep (S \ {p, q}) := by
    by_contra hni
    obtain ⟨C', hC'sub, hC'⟩ :=
      ((not_indep_iff (hME.symm ▸ subset_univ _)).mp hni).exists_isCircuit_subset
    have hC'Sp : C' ⊆ S \ {p} := hC'sub.trans fun x hx ↦ ⟨hx.1, fun hxp ↦ hx.2 (Or.inl hxp)⟩
    have hne' : C' ≠ C₀ := fun hEq ↦ (hC'sub (hEq ▸ hqC₀)).2 (Or.inr rfl)
    have hss : C' ∩ C₀ ⊂ C' := ssubset_iff_subset_ne.mpr ⟨inter_subset_left,
      fun hEq ↦ hne' (hC'.eq_of_subset_isCircuit hC₀ (hEq ▸ inter_subset_right))⟩
    have hfinE : (Set.univ : Set E).Finite := hME ▸ M.ground_finite
    have hcard_u := ncard_union_add_ncard_inter C' C₀ (hfinE.subset (subset_univ _))
      (hfinE.subset (subset_univ _))
    obtain ⟨x₁, hx₁⟩ := hC'.nonempty; obtain ⟨x₂, hx₂⟩ := hC₀.nonempty
    have hrk1 : M.rk C' + 1 = C'.ncard := by
      rw [(hC'.sdiff_singleton_isBasis hx₁).rk_eq_ncard,
        ncard_sdiff_singleton_add_one hx₁ (hfinE.subset (subset_univ _))]
    have hrk2 : M.rk C₀ + 1 = C₀.ncard := by
      rw [(hC₀.sdiff_singleton_isBasis hx₂).rk_eq_ncard,
        ncard_sdiff_singleton_add_one hx₂ (hfinE.subset (subset_univ _))]
    have hrki : M.rk (C' ∩ C₀) = (C' ∩ C₀).ncard := (hC'.ssubset_indep hss).rk_eq_ncard
    have hsubm := M.rk_submod C' C₀
    have hsub_u : C' ∪ C₀ ⊆ S \ {p} := union_subset hC'Sp hC₀_sub
    have hsm2 := M.rk_submod (C' ∪ C₀) ((S \ {p}) \ (C' ∪ C₀))
    rw [inter_sdiff_self, rk_empty, zero_add, union_sdiff_cancel hsub_u, hrk_Sp] at hsm2
    have hsm3 := hsm2.trans (Nat.add_le_add_left (rk_le_ncard (hfinE.subset (subset_univ _))) _)
    have hcard_split : ((S \ {p}) \ (C' ∪ C₀)).ncard = (r + 1) - (C' ∪ C₀).ncard := by
      rw [ncard_sdiff hsub_u (hfinE.subset (subset_univ _)), hcard_Sp]
    have hle_u := ncard_le_ncard hsub_u (hfinE.subset (subset_univ _))
    omega
  obtain ⟨B', hB', hsubB'⟩ := hind.exists_isBase_superset
  have hfin_B' : B'.Finite := M.ground_finite.subset hB'.subset_ground
  rwa [eq_of_subset_of_ncard_le hsubB' (by rw [hB'.ncard_eq_rank, hrank, hcard_Spq]) hfin_B']

/-- `chirotopeCircuits χ` satisfies modular-pair circuit elimination in `chirotopeMatroid χ`
(Björner et al. Lemma 3.5.8 / Theorem 3.5.5). -/
theorem satisfiesModularElim_chirotopeCircuits (χ : Chirotope E r) :
    SatisfiesModularElim (chirotopeMatroid χ) (chirotopeCircuits χ) := by
  have hSig := isCircuitSignature_chirotopeCircuits χ
  rw [isCircuitSignature_def] at hSig
  rw [satisfiesModularElim_def]
  intro X hX Y hY hne hmod e he
  have hME : (chirotopeMatroid χ).E = Set.univ := chirotopeMatroid_E χ
  have hrank : (chirotopeMatroid χ).rank = r := chirotopeMatroid_rank χ
  have hC₁ : (chirotopeMatroid χ).IsCircuit X.support := hX.1
  have hC₂ : (chirotopeMatroid χ).IsCircuit Y.support := hY.1
  have hne_supp : X.support ≠ Y.support := fun hEq ↦
    (hSig.2.2 X hX Y hY hEq).elim
      (fun h ↦ (SignedSet.disjoint_posSupport_negSupport X).le_bot ⟨he.1, h ▸ he.2⟩) hne
  have he₁ : e ∈ X.support := by simp [SignedSet.mem_posSupport_iff.mp he.1]
  have he₂ : e ∈ Y.support := by simp [SignedSet.mem_negSupport_iff.mp he.2]
  obtain ⟨⟨C, ⟨hC, hCS⟩, _⟩, hprops⟩ :=
    existsUnique_circuit_of_modularCircuitPair hC₁ hC₂ hne_supp hmod ⟨he₁, he₂⟩
  obtain ⟨hsub₁, hsub₂, _⟩ := hprops C hC hCS
  obtain ⟨f, hf₁, hf₂⟩ := not_subset.mp fun h ↦ hne_supp (hC₁.eq_of_subset_isCircuit hC₂ h)
  obtain ⟨g, hg₂, hg₁⟩ := not_subset.mp fun h ↦ hne_supp (hC₂.eq_of_subset_isCircuit hC₁ h).symm
  have hfC : f ∈ C := hsub₁ ⟨hf₁, hf₂⟩
  have hgC : g ∈ C := hsub₂ ⟨hg₂, hg₁⟩
  obtain ⟨Z₀, hZ₀, hZ₀s⟩ := hSig.2.1 C hC
  obtain ⟨Z, hZ, hZs, hZf⟩ : ∃ Z ∈ chirotopeCircuits χ, Z.support = C ∧ Z f = X f := by
    by_cases h : Z₀ f = X f
    · exact ⟨Z₀, hZ₀, hZ₀s, h⟩
    · refine ⟨-Z₀, (hSig.1 Z₀ hZ₀).2, (SignedSet.support_neg Z₀).trans hZ₀s, ?_⟩
      exact sign_neg_eq_of_ne (SignedSet.mem_support_iff.mp (hZ₀s ▸ hfC))
        (SignedSet.mem_support_iff.mp hf₁) h
  let U₁₂ := X.support ∪ Y.support
  obtain ⟨I₀, hI₀⟩ := (chirotopeMatroid χ).exists_isBasis U₁₂ (subset_univ _)
  obtain ⟨B, hB_bas, hI₀B⟩ := hI₀.indep.subset_isBasis_of_subset (subset_univ _) (subset_univ _)
  have hB : (chirotopeMatroid χ).IsBase B := isBase_iff_indep_closure_eq.mpr ⟨hB_bas.indep,
    Subset.antisymm (subset_univ _)
      (by rw [hB_bas.closure_eq_closure, ← chirotopeMatroid_E χ, closure_ground])⟩
  let A := B \ I₀
  have hdisj_UA : Disjoint U₁₂ A := disjoint_left.mpr fun x hxU ⟨hxB, hxI₀⟩ ↦
    hxI₀ (hI₀.mem_of_insert_indep hxU (hB.indep.subset (insert_subset hxB hI₀B)))
  let S := U₁₂ ∪ A
  have hBS : B ⊆ S := by
    rw [← union_sdiff_cancel hI₀B]; exact union_subset_union hI₀.subset Subset.rfl
  have hrkS : (chirotopeMatroid χ).rk S = r := by
    refine le_antisymm ?_ ?_
    · calc
        (chirotopeMatroid χ).rk S ≤ (chirotopeMatroid χ).rank :=
          (chirotopeMatroid χ).rk_le_rank S
        _ = r := hrank
    · calc
        r = (chirotopeMatroid χ).rank := hrank.symm
        _ = B.ncard := hB.ncard_eq_rank.symm
        _ = (chirotopeMatroid χ).rk B := hB.indep.rk_eq_ncard.symm
        _ ≤ (chirotopeMatroid χ).rk S := (chirotopeMatroid χ).rk_mono hBS
  have hnull_U₁₂ : (chirotopeMatroid χ).nullity U₁₂ = 2 :=
    (isModularCircuitPair_iff_nullity_eq_two hC₁ hC₂ hne_supp).mp hmod
  have hS_card : S.ncard = r + 2 := by
    have h1 := (chirotopeMatroid χ).rk_add_nullity (X := U₁₂ ∩ (chirotopeMatroid χ).E) (toFinite _)
    simp only [hME, inter_univ] at h1
    have h2 : A.ncard = r - I₀.ncard := by
      rw [ncard_sdiff hI₀B (toFinite _), hB.ncard_eq_rank, hrank]
    have hle : I₀.ncard ≤ r := by
      rw [← hrank, ← hB.ncard_eq_rank]; exact ncard_le_ncard hI₀B (toFinite _)
    have h3 := hI₀.rk_eq_ncard
    rw [ncard_union_eq hdisj_UA (toFinite _) (toFinite _)]; omega
  have hr1 : 1 ≤ r := by
    have h3sub : ({e, f, g} : Set E) ⊆ S := insert_subset (Or.inl (Or.inl he₁))
      (insert_subset (Or.inl (Or.inl hf₁)) (singleton_subset_iff.mpr (Or.inl (Or.inr hg₂))))
    have hfe : f ≠ e := fun h ↦ hf₂ (h ▸ he₂)
    have hge : g ≠ e := fun h ↦ hg₁ (h ▸ he₁)
    have hfg : f ≠ g := fun h ↦ hf₂ (h ▸ hg₂)
    have hle := ncard_le_ncard h3sub (toFinite S)
    rw [ncard_insert_of_notMem (by simp [hfe.symm, hge.symm]) (toFinite _),
      ncard_pair hfg, hS_card] at hle
    omega
  have hX_sdiff : ∀ {p : E}, X.support \ {p} ⊆ S \ {p} := fun {p} x hx ↦
    ⟨Or.inl (Or.inl hx.1), hx.2⟩
  have hY_sdiff : ∀ {q : E}, Y.support \ {q} ⊆ S \ {q} := fun {q} x hx ↦
    ⟨Or.inl (Or.inr hx.1), hx.2⟩
  have he_cl : e ∈ (chirotopeMatroid χ).closure (S \ {e}) :=
    (chirotopeMatroid χ).closure_mono hX_sdiff (hC₁.mem_closure_sdiff_singleton_of_mem he₁)
  have hp_cl₁ : ∀ {p}, p ∈ X.support \ Y.support → p ∈ (chirotopeMatroid χ).closure (S \ {p}) :=
    fun hp ↦ (chirotopeMatroid χ).closure_mono hX_sdiff
      (hC₁.mem_closure_sdiff_singleton_of_mem hp.1)
  have hq_cl₂ : ∀ {q}, q ∈ Y.support \ X.support → q ∈ (chirotopeMatroid χ).closure (S \ {q}) :=
    fun hq ↦ (chirotopeMatroid χ).closure_mono hY_sdiff
      (hC₂.mem_closure_sdiff_singleton_of_mem hq.1)
  have hCS_S : C ⊆ S \ {e} := hCS.trans fun x hx ↦ ⟨Or.inl hx.1, hx.2⟩
  have hsdiff_rel : ∀ {p q : E}, p ∈ X.support \ Y.support → q ∈ Y.support \ X.support →
      Z p * Z q = X p * Y q := by
    intro p q hp hq
    have hpC : p ∈ C := hsub₁ hp; have hqC : q ∈ C := hsub₂ hq
    have hpq : p ≠ q := fun h ↦ hp.2 (h ▸ hq.1)
    have hpe : p ≠ e := fun h ↦ hp.2 (h ▸ he₂)
    have hqe : q ≠ e := fun h ↦ hq.2 (h ▸ he₁)
    let U := S \ {e, p, q}
    have hU_card : U.ncard = r - 1 := by
      have h3 : ({e, p, q} : Set E) ⊆ S := insert_subset (Or.inl (Or.inl he₁))
        (insert_subset (Or.inl (Or.inl hp.1)) (singleton_subset_iff.mpr (Or.inl (Or.inr hq.1))))
      rw [ncard_sdiff h3 (toFinite _),
        ncard_insert_of_notMem (by simp [hpe.symm, hqe.symm]) (toFinite _),
        ncard_pair hpq, hS_card]
      omega
    let u := tupleOfCard U hU_card
    have hu_inj := injective_tupleOfCard hU_card
    have hu_range := range_tupleOfCard hU_card
    have hB_ep : (chirotopeMatroid χ).IsBase (insert q U) := by
      have hEq : insert q U = S \ {e, p} := by
        ext x; simp only [U, mem_insert_iff, mem_sdiff, mem_singleton_iff]
        constructor
        · rintro (rfl | ⟨hxS, hnot⟩)
          · exact ⟨Or.inl (Or.inr hq.1), not_or.mpr ⟨hqe, hpq.symm⟩⟩
          · exact ⟨hxS, not_or.mpr ⟨fun h1 ↦ hnot (Or.inl h1), fun h2 ↦ hnot (Or.inr (Or.inl h2))⟩⟩
        · rintro ⟨hxS, hnot⟩
          by_cases hxq : x = q
          · exact Or.inl hxq
          · exact Or.inr ⟨hxS, fun h ↦ h.elim (fun h1 ↦ hnot (Or.inl h1))
              fun h' ↦ h'.elim (fun h2 ↦ hnot (Or.inr h2)) hxq⟩
      rw [hEq]; exact isBase_sdiff_two_of_rk_card hME hrank hrkS hS_card
        (Or.inl (Or.inl he₁)) hpC hCS_S hC he_cl
    have hB_pq : (chirotopeMatroid χ).IsBase (insert e U) := by
      have hEq : insert e U = S \ {q, p} := by
        ext x; simp only [U, mem_insert_iff, mem_sdiff, mem_singleton_iff]
        constructor
        · rintro (rfl | ⟨hxS, hnot⟩)
          · exact ⟨Or.inl (Or.inl he₁), not_or.mpr ⟨hqe.symm, hpe.symm⟩⟩
          · exact ⟨hxS, not_or.mpr ⟨fun h1 ↦ hnot (Or.inr (Or.inr h1)),
              fun h2 ↦ hnot (Or.inr (Or.inl h2))⟩⟩
        · rintro ⟨hxS, hnot⟩
          by_cases hxe : x = e
          · exact Or.inl hxe
          · exact Or.inr ⟨hxS, fun h ↦ h.elim hxe fun h' ↦ h'.elim
              (fun h2 ↦ hnot (Or.inr h2)) (fun h1 ↦ hnot (Or.inl h1))⟩
      rw [hEq]; exact isBase_sdiff_two_of_rk_card hME hrank hrkS hS_card
        (Or.inl (Or.inr hq.1)) hp.1
        (fun x hx ↦ ⟨Or.inl (Or.inl hx), fun hxq ↦ hq.2 (hxq ▸ hx)⟩) hC₁ (hq_cl₂ hq)
    have hqu : χ (prependOne q u) ≠ 0 := (chirotope_prependOne_ne_zero_iff χ hr1).mpr
      ⟨hu_inj, hu_range ▸ fun h ↦ h.2 (Or.inr (Or.inr rfl)), hu_range.symm ▸ hB_ep⟩
    have heu : χ (prependOne e u) ≠ 0 := (chirotope_prependOne_ne_zero_iff χ hr1).mpr
      ⟨hu_inj, hu_range ▸ fun h ↦ h.2 (Or.inl rfl), hu_range.symm ▸ hB_pq⟩
    have hZpq : Z p * Z q = -χ (prependOne p u) * χ (prependOne q u) :=
      hZ.2 p (hZs ▸ hpC) q (hZs ▸ hqC) hpq u (by
        rw [hZs, hu_range]; intro x hx; have hxS := hCS_S hx
        by_cases hxp : x = p
        · exact Or.inl hxp
        by_cases hxq : x = q
        · exact Or.inr (Or.inl hxq)
        · exact Or.inr (Or.inr ⟨hxS.1, fun h ↦ h.elim hxS.2 fun h' ↦ h'.elim hxp hxq⟩)) hqu
    have hXpe : X p * X e = -χ (prependOne p u) * χ (prependOne e u) :=
      hX.2 p hp.1 e he₁ hpe u (by
        rw [hu_range]; intro x hx
        by_cases hxp : x = p
        · exact Or.inl hxp
        by_cases hxe : x = e
        · exact Or.inr (Or.inl hxe)
        · exact Or.inr (Or.inr ⟨Or.inl (Or.inl hx), fun h ↦ h.elim hxe fun h' ↦
            h'.elim hxp fun hxq ↦ hq.2 (hxq ▸ hx)⟩)) heu
    have hYqe : Y q * Y e = -χ (prependOne q u) * χ (prependOne e u) :=
      hY.2 q hq.1 e he₂ hqe u (by
        rw [hu_range]; intro x hx
        by_cases hxq : x = q
        · exact Or.inl hxq
        by_cases hxe : x = e
        · exact Or.inr (Or.inl hxe)
        · exact Or.inr (Or.inr ⟨Or.inl (Or.inr hx), fun h ↦ h.elim hxe fun h' ↦
            h'.elim (fun hxp ↦ hp.2 (hxp ▸ hx)) hxq⟩)) heu
    rw [SignedSet.mem_posSupport_iff.mp he.1, mul_one] at hXpe
    rw [SignedSet.mem_negSupport_iff.mp he.2] at hYqe
    rw [hZpq, hXpe]
    exact sign_sdiff_algebra heu hYqe
  have hZg : Z g = Y g := sign_cancel_left (SignedSet.mem_support_iff.mp hf₁)
    (by have h := hsdiff_rel ⟨hf₁, hf₂⟩ ⟨hg₂, hg₁⟩; rwa [hZf] at h)
  have hZ_mem_XY : ∀ z ∈ C, Z z = X z ∨ Z z = Y z := by
    intro z hzC
    by_cases hz₂ : z ∈ Y.support
    · by_cases hz₁ : z ∈ X.support
      · by_contra! hboth
        have hXz : X z = -Z z := sign_eq_neg_of_ne' (SignedSet.mem_support_iff.mp hz₁)
          (SignedSet.mem_support_iff.mp (hZs ▸ hzC)) hboth.1.symm
        have hYz : Y z = -Z z := sign_eq_neg_of_ne' (SignedSet.mem_support_iff.mp hz₂)
          (SignedSet.mem_support_iff.mp (hZs ▸ hzC)) hboth.2.symm
        have hfe : f ≠ e := fun h ↦ hf₂ (h ▸ he₂)
        have hge : g ≠ e := fun h ↦ hg₁ (h ▸ he₁)
        have hfg : f ≠ g := fun h ↦ hf₂ (h ▸ hg₂)
        have hze : z ≠ e := (hCS hzC).2
        have hzf : z ≠ f := fun h ↦ hf₂ (h ▸ hz₂)
        have hzg : z ≠ g := fun h ↦ hg₁ (h ▸ hz₁)
        have h4sub : ({e, f, g, z} : Set E) ⊆ S :=
          insert_subset (Or.inl (Or.inl he₁)) (insert_subset (Or.inl (Or.inl hf₁))
            (insert_subset (Or.inl (Or.inr hg₂))
              (singleton_subset_iff.mpr (Or.inl (Or.inl hz₁)))))
        have h4card : ({e, f, g, z} : Set E).ncard = 4 := by
          rw [ncard_insert_of_notMem (by simp [hfe.symm, hge.symm, hze.symm]) (toFinite _),
            ncard_insert_of_notMem (by simp [hfg, hzf.symm]) (toFinite _), ncard_pair hzg.symm]
        have hr2 : 2 ≤ r := by have := ncard_le_ncard h4sub (toFinite S); omega
        let U₀ := S \ {e, f, g, z}
        have hU₀_card : U₀.ncard = r - 2 := by
          rw [ncard_sdiff h4sub (toFinite _), hS_card, h4card]; omega
        let γ := tupleOfCard U₀ hU₀_card
        let γ' := castFinSubTwo γ
        have hγ'_inj : Function.Injective γ' := injective_castFinSubTwo (injective_tupleOfCard _)
        have hγ'_range : Set.range γ' = U₀ :=
          (range_castFinSubTwo γ).trans (range_tupleOfCard hU₀_card)
        have htwo_ne : ∀ {a b p q : E}, ({a, b, p, q} : Set E) = {e, f, g, z} →
            a ≠ b → a ∉ ({p, q} : Set E) → b ∉ ({p, q} : Set E) →
            (chirotopeMatroid χ).IsBase (S \ {p, q}) → χ (prependTwo a b γ) ≠ 0 := by
          intro a b p q hEq hab hap hbp hBpq
          rw [← prependOne_prependOne_eq_prependTwo hr2 a b γ]
          refine (chirotope_prependOne_ne_zero_iff χ hr1).mpr ⟨injective_prependOne
            hγ'_inj (by rw [hγ'_range]; exact fun h ↦ h.2 (hEq ▸ Or.inr (Or.inl rfl))),
            by rw [range_prependOne (by omega), hγ'_range]
               exact fun h ↦ h.elim hab fun h' ↦ h'.2 (hEq ▸ Or.inl rfl), ?_⟩
          rw [range_prependOne (by omega), hγ'_range]
          have hSet : insert a (insert b U₀) = S \ {p, q} := by
            ext x; simp only [U₀, ← hEq, mem_insert_iff, mem_sdiff, mem_singleton_iff]
            simp only [mem_insert_iff, mem_singleton_iff] at hap hbp
            constructor
            · rintro (rfl | rfl | ⟨hxS, hnot⟩)
              · have ha4 : x ∈ ({e, f, g, z} : Set E) := hEq ▸ Or.inl rfl
                exact ⟨h4sub ha4, hap⟩
              · have hb4 : x ∈ ({e, f, g, z} : Set E) := hEq ▸ Or.inr (Or.inl rfl)
                exact ⟨h4sub hb4, hbp⟩
              · exact ⟨hxS, fun h ↦ hnot (Or.inr (Or.inr h))⟩
            · rintro ⟨hxS, hnot⟩
              by_cases hxa : x = a
              · exact Or.inl hxa
              by_cases hxb : x = b
              · exact Or.inr (Or.inl hxb)
              · exact Or.inr (Or.inr ⟨hxS, fun h ↦ h.elim hxa fun h' ↦ h'.elim hxb hnot⟩)
          rwa [hSet]
        have hfg_ne : χ (prependTwo f g γ) ≠ 0 := htwo_ne (quad_fgez e f g z) hfg
          (by simp [hfe, hzf.symm]) (by simp [hge, hzg.symm])
          (isBase_sdiff_two_of_rk_card hME hrank hrkS hS_card
            (Or.inl (Or.inl he₁)) hzC hCS_S hC he_cl)
        have hzg_ne : χ (prependTwo z g γ) ≠ 0 := htwo_ne (quad_zgef e f g z) hzg
          (by simp [hze, hzf]) (by simp [hge, hfg.symm])
          (isBase_sdiff_two_of_rk_card hME hrank hrkS hS_card
            (Or.inl (Or.inl he₁)) hfC hCS_S hC he_cl)
        have hzf_ne : χ (prependTwo z f γ) ≠ 0 := htwo_ne (quad_zfeg e f g z) hzf
          (by simp [hze, hzg]) (by simp [hfe, hfg])
          (isBase_sdiff_two_of_rk_card hME hrank hrkS hS_card
            (Or.inl (Or.inl he₁)) hgC hCS_S hC he_cl)
        have hef_ne : χ (prependTwo e f γ) ≠ 0 := htwo_ne rfl hfe.symm
          (by simp [hge.symm, hze.symm]) (by simp [hfg, hzf.symm])
          (isBase_sdiff_two_of_rk_card hME hrank hrkS hS_card (Or.inl (Or.inr hg₂)) hz₁
            (fun x hx ↦ ⟨Or.inl (Or.inl hx), fun hxg ↦ hg₁ (hxg ▸ hx)⟩) hC₁ (hq_cl₂ ⟨hg₂, hg₁⟩))
        have heg_ne : χ (prependTwo e g γ) ≠ 0 := htwo_ne (quad_egfz e f g z) hge.symm
          (by simp [hfe.symm, hze.symm]) (by simp [hfg.symm, hzg.symm])
          (isBase_sdiff_two_of_rk_card hME hrank hrkS hS_card (Or.inl (Or.inl hf₁)) hz₂
            (fun x hx ↦ ⟨Or.inl (Or.inr hx), fun hxf ↦ hf₂ (hxf ▸ hx)⟩) hC₂ (hp_cl₁ ⟨hf₁, hf₂⟩))
        have hez_ne : χ (prependTwo e z γ) ≠ 0 := htwo_ne (quad_ezfg e f g z) hze.symm
          (by simp [hfe.symm, hge.symm]) (by simp [hzf, hzg])
          (isBase_sdiff_two_of_rk_card hME hrank hrkS hS_card (Or.inl (Or.inl hf₁)) hg₂
            (fun x hx ↦ ⟨Or.inl (Or.inr hx), fun hxf ↦ hf₂ (hxf ▸ hx)⟩) hC₂ (hp_cl₁ ⟨hf₁, hf₂⟩))
        have hsub4 : ∀ {W : Set E} {a b c d : E}, W ⊆ S \ {d} →
            ({a, b, c, d} : Set E) = {e, f, g, z} →
            W ⊆ insert a (insert b (Set.range (prependOne (r := r - 1) c γ'))) := by
          intro W a b c d hWd hEq x hx
          rw [range_prependOne (by omega), hγ'_range]
          have ⟨hxS, hxd⟩ := hWd hx
          by_cases hxa : x = a
          · exact Or.inl hxa
          by_cases hxb : x = b
          · exact Or.inr (Or.inl hxb)
          by_cases hxc : x = c
          · exact Or.inr (Or.inr (Or.inl hxc))
          · refine Or.inr (Or.inr (Or.inr ⟨hxS, fun hm ↦ ?_⟩))
            rw [← hEq] at hm
            rcases hm with rfl | rfl | rfl | rfl <;> contradiction
        have hXSg : X.support ⊆ S \ {g} := fun x hx ↦
          ⟨Or.inl (Or.inl hx), fun hxg ↦ hg₁ (mem_singleton_iff.mp hxg ▸ hx)⟩
        have hYSf : Y.support ⊆ S \ {f} := fun x hx ↦
          ⟨Or.inl (Or.inr hx), fun hxf ↦ hf₂ (mem_singleton_iff.mp hxf ▸ hx)⟩
        have eq1 : Z z * Z f = -χ (prependTwo z g γ) * χ (prependTwo f g γ) := by
          have h := hZ.2 z (hZs ▸ hzC) f (hZs ▸ hfC) hzf _ (hZs ▸ hsub4 hCS_S (quad_zfge e f g z))
            (by rw [prependOne_prependOne_eq_prependTwo hr2]; exact hfg_ne)
          rwa [prependOne_prependOne_eq_prependTwo hr2,
            prependOne_prependOne_eq_prependTwo hr2] at h
        have eq2 : Z z * Z g = -χ (prependTwo z f γ) * (-χ (prependTwo f g γ)) := by
          have h := hZ.2 z (hZs ▸ hzC) g (hZs ▸ hgC) hzg _ (hZs ▸ hsub4 hCS_S (quad_zgfe e f g z))
            (by rw [prependOne_prependOne_eq_prependTwo hr2, prependTwo_swap_first χ hr2 f g γ]
                exact fun h0 ↦ hfg_ne (SignType.neg_eq_zero_iff.mp h0))
          rwa [prependOne_prependOne_eq_prependTwo hr2, prependOne_prependOne_eq_prependTwo hr2,
            prependTwo_swap_first χ hr2 f g γ] at h
        have eq3 : -Z z * 1 = -χ (prependTwo z f γ) * χ (prependTwo e f γ) := by
          rw [← hXz, ← SignedSet.mem_posSupport_iff.mp he.1]
          have h := hX.2 z hz₁ e he₁ hze _ (hsub4 hXSg (quad_zefg e f g z))
            (by rw [prependOne_prependOne_eq_prependTwo hr2]; exact hef_ne)
          rwa [prependOne_prependOne_eq_prependTwo hr2,
            prependOne_prependOne_eq_prependTwo hr2] at h
        have eq4 : Z f * 1 = χ (prependTwo z f γ) * χ (prependTwo e z γ) := by
          rw [hZf, ← SignedSet.mem_posSupport_iff.mp he.1]
          have h := hX.2 f hf₁ e he₁ hfe _ (hsub4 hXSg (quad_fezg e f g z))
            (by rw [prependOne_prependOne_eq_prependTwo hr2]; exact hez_ne)
          rwa [prependOne_prependOne_eq_prependTwo hr2, prependOne_prependOne_eq_prependTwo hr2,
            prependTwo_swap_first χ hr2 z f γ, neg_neg] at h
        have eq5 : -Z z * -1 = -χ (prependTwo z g γ) * χ (prependTwo e g γ) := by
          rw [← hYz, ← SignedSet.mem_negSupport_iff.mp he.2]
          have h := hY.2 z hz₂ e he₂ hze _ (hsub4 hYSf (quad_zegf e f g z))
            (by rw [prependOne_prependOne_eq_prependTwo hr2]; exact heg_ne)
          rwa [prependOne_prependOne_eq_prependTwo hr2,
            prependOne_prependOne_eq_prependTwo hr2] at h
        have eq6 : Z g * -1 = χ (prependTwo z g γ) * χ (prependTwo e z γ) := by
          rw [hZg, ← SignedSet.mem_negSupport_iff.mp he.2]
          have h := hY.2 g hg₂ e he₂ hge _ (hsub4 hYSf (quad_gezf e f g z))
            (by rw [prependOne_prependOne_eq_prependTwo hr2]; exact hez_ne)
          rwa [prependOne_prependOne_eq_prependTwo hr2, prependOne_prependOne_eq_prependTwo hr2,
            prependTwo_swap_first χ hr2 z g γ, neg_neg] at h
        have hgp_neg := χ.grassmannPlucker hr2 z e f g γ
        rw [prependTwo_swap_first χ hr2 e z γ] at hgp_neg
        exact sign_gp_contra hfg_ne hzg_ne hzf_ne hez_ne eq1 eq2 eq3 eq4 eq5 eq6
          (χ.grassmannPlucker hr2 e z f g γ) hgp_neg
      · right
        exact sign_cancel_left (SignedSet.mem_support_iff.mp hf₁)
          (by have h := hsdiff_rel ⟨hf₁, hf₂⟩ ⟨hz₂, hz₁⟩; rwa [hZf] at h)
    · left
      have hz₁ : z ∈ X.support := (hCS hzC).1.resolve_right hz₂
      exact sign_cancel_right (SignedSet.mem_support_iff.mp hg₂)
        (by have h := hsdiff_rel ⟨hz₁, hz₂⟩ ⟨hg₂, hg₁⟩; rwa [hZg] at h)
  refine ⟨Z, hZ, fun z hzp ↦ ?_, fun z hzn ↦ ?_⟩
  · have hzC : z ∈ C := hZs ▸ by simp [SignedSet.mem_posSupport_iff.mp hzp]
    refine ⟨?_, (hCS hzC).2⟩
    rcases hZ_mem_XY z hzC with hzx | hzy
    · exact Or.inl (SignedSet.mem_posSupport_iff.mpr <|
        hzx.symm.trans (SignedSet.mem_posSupport_iff.mp hzp))
    · exact Or.inr (SignedSet.mem_posSupport_iff.mpr <|
        hzy.symm.trans (SignedSet.mem_posSupport_iff.mp hzp))
  · have hzC : z ∈ C := hZs ▸ by simp [SignedSet.mem_negSupport_iff.mp hzn]
    refine ⟨?_, (hCS hzC).2⟩
    rcases hZ_mem_XY z hzC with hzx | hzy
    · exact Or.inl (SignedSet.mem_negSupport_iff.mpr <|
        hzx.symm.trans (SignedSet.mem_negSupport_iff.mp hzn))
    · exact Or.inr (SignedSet.mem_negSupport_iff.mpr <|
        hzy.symm.trans (SignedSet.mem_negSupport_iff.mp hzn))

/-- `chirotopeCircuits χ` satisfies the signed circuit axioms `(OC0)–(OC3)`. -/
theorem isSignedCircuitFamily_chirotopeCircuits (χ : Chirotope E r) :
    IsSignedCircuitFamily (chirotopeCircuits χ) :=
  isSignedCircuitFamily_of_satisfiesModularElim (isCircuitSignature_chirotopeCircuits χ)
    (satisfiesModularElim_chirotopeCircuits χ)

/-- The canonical oriented matroid on `E` determined by a rank-`r` chirotope `χ`. -/
def chirotopeOrientedMatroid (χ : Chirotope E r) : OrientedMatroid E where
  ground := Set.univ
  ground_finite := Set.finite_univ
  circuits := chirotopeCircuits χ
  support_subset_ground _ _ := subset_univ _
  isSignedCircuitFamily := isSignedCircuitFamily_chirotopeCircuits χ

@[simp] theorem chirotopeOrientedMatroid_ground (χ : Chirotope E r) :
    (chirotopeOrientedMatroid χ).ground = Set.univ := by rfl

@[simp] theorem chirotopeOrientedMatroid_circuits (χ : Chirotope E r) :
    (chirotopeOrientedMatroid χ).circuits = chirotopeCircuits χ := by rfl

/-- The underlying matroid of `chirotopeOrientedMatroid χ` coincides with `chirotopeMatroid χ`. -/
@[simp] theorem chirotopeOrientedMatroid_underlyingMatroid (χ : Chirotope E r) :
    (chirotopeOrientedMatroid χ).underlyingMatroid = chirotopeMatroid χ := by
  refine Matroid.ext_isCircuit (by simp) fun C _ ↦ ?_
  rw [(chirotopeOrientedMatroid χ).underlyingMatroid_isCircuit_iff,
    chirotopeOrientedMatroid_circuits]
  exact ⟨fun ⟨X, hX, hEq⟩ ↦ hEq ▸ (hX.1),
    fun hC ↦ ((isCircuitSignature_def _ _ ▸ isCircuitSignature_chirotopeCircuits χ).2.1 C hC)⟩

/-- **Chirotope Sign-Product Identity** (Björner et al. Lemma 3.5.7(i)): for any signed circuit
`X` of `chirotopeOrientedMatroid χ`, distinct `i, j ∈ X.support`, and `u : Fin (r - 1) → E` with
`X.support ⊆ insert i (insert j (Set.range u))` and `χ (prependOne j u) ≠ 0`,
`X i * X j = -χ (prependOne i u) * χ (prependOne j u)`. -/
theorem chirotopeOrientedMatroid_sign_mul (χ : Chirotope E r) {X : SignedSet E}
    (hX : X ∈ (chirotopeOrientedMatroid χ).circuits) {i j : E} (hi : i ∈ X.support)
    (hj : j ∈ X.support) (hij : i ≠ j) {u : Fin (r - 1) → E}
    (hCu : X.support ⊆ insert i (insert j (Set.range u))) (hju : χ (prependOne j u) ≠ 0) :
    X i * X j = -χ (prependOne i u) * χ (prependOne j u) :=
  hX.2 i hi j hj hij u hCu hju

/-- `Fin.cons` specialization of `chirotopeOrientedMatroid_sign_mul` for positive rank `r + 1`. -/
theorem chirotopeOrientedMatroid_sign_mul_cons (χ : Chirotope E (r + 1)) {X : SignedSet E}
    (hX : X ∈ (chirotopeOrientedMatroid χ).circuits) {i j : E} (hi : i ∈ X.support)
    (hj : j ∈ X.support) (hij : i ≠ j) {u : Fin r → E}
    (hCu : X.support ⊆ insert i (insert j (Set.range u))) (hju : χ (Fin.cons j u) ≠ 0) :
    X i * X j = -χ (Fin.cons i u) * χ (Fin.cons j u) := by
  simpa only [prependOne_eq_cons] using chirotopeOrientedMatroid_sign_mul χ hX hi hj hij hCu
    (by simpa only [prependOne_eq_cons] using hju)

end ChirotopeCircuits

end Papers.arxiv_2303_06668
