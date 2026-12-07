module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Zargar, "The union-closed sets
   conjecture for non-uniform distributions", arXiv:2305.19338,
   https://arxiv.org/abs/2305.19338v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.Order.SupClosed
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2305_19338.Algebra

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Pi
import Mathlib.Tactic.Positivity

/-!
# Coordinate Alphabets, Enlarged Families, and Weighted Frequencies

This module constructs the canonical finite alphabet `Alphabet k m l` in `R_{k,m}`, the enlarged
intersection-closed family `EnlargedFamily k m ℱ`, its cardinality formula, the weighted frequency
`weightedFreq ℱ k m i`, and the exact identity `k_i * P[X_i = 0] = f_i(k, m)` for the uniform
distribution on `EnlargedFamily k m ℱ` from `arXiv:2305.19338v2`.

## Main declarations

* `Papers.arxiv_2305_19338.Alphabet`, `alphabetZero`, `alphabetOne`, `alphabetEps`,
  `alphabetZeta`, `alphabetMul`, `alphabetEquiv`: coordinate alphabet and its algebra.
* `Papers.arxiv_2305_19338.indicatorTuple`, `weightedFreq`: binary indicators and weighted
  avoidance frequencies `f_i(k, m)`.
* `Papers.arxiv_2305_19338.EnlargedFamily`, `enlargedFamilyMul`, `nonempty_enlargedFamily`,
  `card_enlargedFamily`, `card_enlargedFamily_filter_coord_zero`,
  `prob_coord_zero_mul_eq_weightedFreq`, `weightedFreq_map_equiv`.

## Source correspondence

* Section 1 (`arXiv:2305.19338v2`, lines 198–200, 241–245, 295): `Alphabet`, `EnlargedFamily`,
  `enlargedFamilyMul`, `weightedFreq`, `card_enlargedFamily`, `prob_coord_zero_mul_eq_weightedFreq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_19338

section Alphabet

variable {n : ℕ}

/-- The coordinate alphabet `{0, 1, ε_l, …, ε_l^{k_l-1}, ζ_l, …, ζ_l^{m_l-1}} ⊆ R_{k,m}`. -/
@[expose] noncomputable def alphabetFinset (k m : Fin n → ℕ) (l : Fin n) : Finset (R_km k m) := by
  classical
  exact {0, 1} ∪
    (Finset.Ico 1 (k l)).image (fun j ↦ eps k m l ^ j) ∪
    (Finset.Ico 1 (m l)).image (fun r ↦ zeta k m l ^ r)

theorem mem_alphabetFinset_iff (k m : Fin n → ℕ) (l : Fin n)
    (hk : 1 ≤ k l) (hm : 1 ≤ m l) (x : R_km k m) :
    x ∈ alphabetFinset k m l ↔
      (∃ j : Fin (k l), x = eps k m l ^ (j.val + 1)) ∨
      (∃ r : Fin (m l), x = zeta k m l ^ r.val) := by
  classical
  simp only [alphabetFinset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_Ico]
  constructor
  · rintro (((rfl | rfl) | ⟨j, ⟨hj1, hj2⟩, rfl⟩) | ⟨r, ⟨hr1, hr2⟩, rfl⟩)
    · left; refine ⟨⟨k l - 1, Nat.sub_lt hk zero_lt_one⟩, ?_⟩
      rw [Nat.sub_add_cancel hk, eps_pow_k]
    · right; refine ⟨⟨0, hm⟩, by simp⟩
    · left; refine ⟨⟨j - 1, by omega⟩, ?_⟩
      rw [Nat.sub_add_cancel hj1]
    · right; exact ⟨⟨r, hr2⟩, rfl⟩
  · rintro (⟨j, rfl⟩ | ⟨r, rfl⟩)
    · by_cases hj : j.val + 1 = k l
      · left; left; left; rw [hj, eps_pow_k]
      · left; right; exact ⟨j.val + 1, ⟨Nat.succ_pos _, lt_of_le_of_ne j.isLt hj⟩, rfl⟩
    · by_cases hr : r.val = 0
      · left; left; right; simp [hr]
      · right; exact ⟨r.val, ⟨Nat.pos_of_ne_zero hr, r.isLt⟩, rfl⟩

/-- The finite coordinate alphabet subtype `{r : R_{k,m} // r ∈ alphabetFinset k m l}`. -/
noncomputable abbrev Alphabet (k m : Fin n → ℕ) (l : Fin n) : Type :=
  {r : R_km k m // r ∈ alphabetFinset k m l}

noncomputable instance instFintypeAlphabet (k m : Fin n → ℕ) (l : Fin n) :
    Fintype (Alphabet k m l) :=
  inferInstanceAs (Fintype {r : R_km k m // r ∈ alphabetFinset k m l})

instance instMeasurableSpaceAlphabet (k m : Fin n → ℕ) (l : Fin n) :
    MeasurableSpace (Alphabet k m l) := ⊤

instance instDiscreteMeasurableSpaceAlphabet (k m : Fin n → ℕ) (l : Fin n) :
    DiscreteMeasurableSpace (Alphabet k m l) := ⟨fun _ ↦ trivial⟩

lemma alphabet_zero_mem (k m : Fin n → ℕ) (l : Fin n) :
    (0 : R_km k m) ∈ alphabetFinset k m l := by
  classical
  simp [alphabetFinset]

lemma alphabet_one_mem (k m : Fin n → ℕ) (l : Fin n) :
    (1 : R_km k m) ∈ alphabetFinset k m l := by
  classical
  simp [alphabetFinset]

lemma alphabet_eps_pow_mem (k m : Fin n → ℕ) (l : Fin n) (hk : 1 ≤ k l) (hm : 1 ≤ m l)
    (j : Fin (k l)) : eps k m l ^ (j.val + 1) ∈ alphabetFinset k m l :=
  (mem_alphabetFinset_iff k m l hk hm _).2 (Or.inl ⟨j, rfl⟩)

lemma alphabet_zeta_pow_mem (k m : Fin n → ℕ) (l : Fin n) (hk : 1 ≤ k l) (hm : 1 ≤ m l)
    (r : Fin (m l)) : zeta k m l ^ r.val ∈ alphabetFinset k m l :=
  (mem_alphabetFinset_iff k m l hk hm _).2 (Or.inr ⟨r, rfl⟩)

/-- Canonical `0` element of `Alphabet k m l`. -/
@[expose] noncomputable def alphabetZero (k m : Fin n → ℕ) (l : Fin n) : Alphabet k m l :=
  ⟨0, alphabet_zero_mem k m l⟩

/-- Canonical `1` element of `Alphabet k m l`. -/
@[expose] noncomputable def alphabetOne (k m : Fin n → ℕ) (l : Fin n) : Alphabet k m l :=
  ⟨1, alphabet_one_mem k m l⟩

/-- Canonical nilpotent element `ε_l^{j+1}` in `Alphabet k m l` (`j = k_l - 1` is `0`). -/
@[expose] noncomputable def alphabetEps (k m : Fin n → ℕ) (l : Fin n)
    (hk : 1 ≤ k l) (hm : 1 ≤ m l) (j : Fin (k l)) : Alphabet k m l :=
  ⟨eps k m l ^ (j.val + 1), alphabet_eps_pow_mem k m l hk hm j⟩

/-- Canonical torsion element `ζ_l^r` in `Alphabet k m l` (`r = 0` is `1`). -/
@[expose] noncomputable def alphabetZeta (k m : Fin n → ℕ) (l : Fin n)
    (hk : 1 ≤ k l) (hm : 1 ≤ m l) (r : Fin (m l)) : Alphabet k m l :=
  ⟨zeta k m l ^ r.val, alphabet_zeta_pow_mem k m l hk hm r⟩

@[simp]
theorem alphabetZero_val (k m : Fin n → ℕ) (l : Fin n) :
    (alphabetZero k m l).1 = 0 := rfl

@[simp]
theorem alphabetOne_val (k m : Fin n → ℕ) (l : Fin n) :
    (alphabetOne k m l).1 = 1 := rfl

@[simp]
theorem alphabetEps_val (k m : Fin n → ℕ) (l : Fin n)
    (hk : 1 ≤ k l) (hm : 1 ≤ m l) (j : Fin (k l)) :
    (alphabetEps k m l hk hm j).1 = eps k m l ^ (j.val + 1) := rfl

@[simp]
theorem alphabetZeta_val (k m : Fin n → ℕ) (l : Fin n)
    (hk : 1 ≤ k l) (hm : 1 ≤ m l) (r : Fin (m l)) :
    (alphabetZeta k m l hk hm r).1 = zeta k m l ^ r.val := rfl

theorem alphabetEps_last (k m : Fin n → ℕ) (l : Fin n)
    (hk : 1 ≤ k l) (hm : 1 ≤ m l) :
    alphabetEps k m l hk hm ⟨k l - 1, Nat.sub_lt hk zero_lt_one⟩ = alphabetZero k m l := by
  apply Subtype.ext
  rw [alphabetEps_val, alphabetZero_val]
  simp only [Nat.sub_add_cancel hk, eps_pow_k]

theorem alphabetZeta_zero (k m : Fin n → ℕ) (l : Fin n)
    (hk : 1 ≤ k l) (hm : 1 ≤ m l) :
    alphabetZeta k m l hk hm ⟨0, hm⟩ = alphabetOne k m l := by
  apply Subtype.ext
  rw [alphabetZeta_val, alphabetOne_val, pow_zero]

theorem alphabet_mul_mem (k m : Fin n → ℕ) (l : Fin n) (hk : 1 ≤ k l) (hm : 1 ≤ m l)
    {x y : R_km k m} (hx : x ∈ alphabetFinset k m l) (hy : y ∈ alphabetFinset k m l) :
    x * y ∈ alphabetFinset k m l := by
  rw [mem_alphabetFinset_iff k m l hk hm] at hx hy ⊢
  rcases hx with ⟨j₁, rfl⟩ | ⟨r₁, rfl⟩
  · rcases hy with ⟨j₂, rfl⟩ | ⟨r₂, rfl⟩
    · by_cases hsum : j₁.val + 1 + (j₂.val + 1) < k l
      · left; refine ⟨⟨j₁.val + 1 + j₂.val, by omega⟩, ?_⟩
        rw [← pow_add]; congr 1
      · left; refine ⟨⟨k l - 1, Nat.sub_lt hk zero_lt_one⟩, ?_⟩
        rw [Nat.sub_add_cancel hk, eps_pow_k, ← pow_add]
        have hge : k l ≤ j₁.val + 1 + (j₂.val + 1) := not_lt.mp hsum
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge
        rw [hd, pow_add, eps_pow_k, zero_mul]
    · left; refine ⟨j₁, ?_⟩
      exact eps_pow_mul_zeta_pow k m l (Nat.succ_pos _)
  · rcases hy with ⟨j₂, rfl⟩ | ⟨r₂, rfl⟩
    · left; refine ⟨j₂, ?_⟩
      rw [mul_comm, eps_pow_mul_zeta_pow k m l (Nat.succ_pos _)]
    · right; refine ⟨⟨(r₁.val + r₂.val) % m l, Nat.mod_lt _ hm⟩, ?_⟩
      rw [← pow_add]
      have hdiv := Nat.div_add_mod (r₁.val + r₂.val) (m l)
      conv_lhs => rw [← hdiv, pow_add, pow_mul, zeta_pow_m, one_pow, one_mul]

/-- Multiplication on `Alphabet k m l` induced from `R_{k,m}`. -/
@[expose] noncomputable def alphabetMul (k m : Fin n → ℕ) (l : Fin n)
    (hk : 1 ≤ k l) (hm : 1 ≤ m l) (x y : Alphabet k m l) : Alphabet k m l :=
  ⟨x.1 * y.1, alphabet_mul_mem k m l hk hm x.2 y.2⟩

@[simp]
theorem alphabetMul_val (k m : Fin n → ℕ) (l : Fin n) (hk : 1 ≤ k l) (hm : 1 ≤ m l)
    (x y : Alphabet k m l) : (alphabetMul k m l hk hm x y).1 = x.1 * y.1 := rfl

/-- Bijection `Fin (k l) ⊕ Fin (m l) ≃ Alphabet k m l` sending `inl j ↦ ε_l^{j+1}` (so
`j = k_l - 1` maps to `0`) and `inr r ↦ ζ_l^r` (so `r = 0` maps to `1`). -/
@[expose] noncomputable def alphabetEquiv (k m : Fin n → ℕ) (l : Fin n)
    (hk : ∀ i, 1 ≤ k i) (hm : ∀ i, 1 ≤ m i) :
    Fin (k l) ⊕ Fin (m l) ≃ Alphabet k m l := by
  refine Equiv.ofBijective
    (Sum.elim (alphabetEps k m l (hk l) (hm l)) (alphabetZeta k m l (hk l) (hm l)))
    ⟨?_, ?_⟩
  · intro a b hab
    cases a with
    | inl j₁ =>
      cases b with
      | inl j₂ =>
        congr 1; apply Fin.ext
        have hval := congrArg Subtype.val hab
        dsimp [alphabetEps] at hval
        have hinj := eps_pow_injOn k m l hk
          (Finset.mem_Icc.mpr ⟨Nat.succ_pos _, j₁.isLt⟩)
          (Finset.mem_Icc.mpr ⟨Nat.succ_pos _, j₂.isLt⟩) hval
        omega
      | inr r₂ =>
        exfalso
        have hval := congrArg Subtype.val hab
        dsimp [alphabetEps, alphabetZeta] at hval
        exact eps_pow_ne_zeta_pow k m l hk (Nat.succ_pos _) hval
    | inr r₁ =>
      cases b with
      | inl j₂ =>
        exfalso
        have hval := congrArg Subtype.val hab
        dsimp [alphabetEps, alphabetZeta] at hval
        exact eps_pow_ne_zeta_pow k m l hk (Nat.succ_pos _) hval.symm
      | inr r₂ =>
        congr 1; apply Fin.ext
        have hval := congrArg Subtype.val hab
        dsimp [alphabetZeta] at hval
        exact zeta_pow_injOn k m l hk hm
          (Finset.mem_range.mpr r₁.isLt)
          (Finset.mem_range.mpr r₂.isLt) hval
  · intro ⟨x, hx⟩
    rw [mem_alphabetFinset_iff k m l (hk l) (hm l)] at hx
    rcases hx with ⟨j, rfl⟩ | ⟨r, rfl⟩
    · exact ⟨Sum.inl j, Subtype.ext rfl⟩
    · exact ⟨Sum.inr r, Subtype.ext rfl⟩

@[simp]
theorem alphabetEquiv_inl (k m : Fin n → ℕ) (l : Fin n)
    (hk : ∀ i, 1 ≤ k i) (hm : ∀ i, 1 ≤ m i) (j : Fin (k l)) :
    alphabetEquiv k m l hk hm (Sum.inl j) = alphabetEps k m l (hk l) (hm l) j := rfl

@[simp]
theorem alphabetEquiv_inr (k m : Fin n → ℕ) (l : Fin n)
    (hk : ∀ i, 1 ≤ k i) (hm : ∀ i, 1 ≤ m i) (r : Fin (m l)) :
    alphabetEquiv k m l hk hm (Sum.inr r) = alphabetZeta k m l (hk l) (hm l) r := rfl

theorem alphabetEps_injective (k m : Fin n → ℕ) (l : Fin n)
    (hk : ∀ i, 1 ≤ k i) (hm : ∀ i, 1 ≤ m i) :
    Function.Injective (alphabetEps k m l (hk l) (hm l)) := fun _ _ h ↦
  Sum.inl.inj ((alphabetEquiv k m l hk hm).injective h)

theorem alphabetZeta_injective (k m : Fin n → ℕ) (l : Fin n)
    (hk : ∀ i, 1 ≤ k i) (hm : ∀ i, 1 ≤ m i) :
    Function.Injective (alphabetZeta k m l (hk l) (hm l)) := fun _ _ h ↦
  Sum.inr.inj ((alphabetEquiv k m l hk hm).injective h)

end Alphabet

section EnlargedFamily

variable {n : ℕ}

/-- Binary `{0, 1}`-valued indicator vector of a subset `A : Finset (Fin n)`. -/
@[expose] def indicatorTuple (A : Finset (Fin n)) : Fin n → ℤ :=
  fun i ↦ if i ∈ A then 1 else 0

lemma indicatorTuple_def (A : Finset (Fin n)) :
    indicatorTuple A = fun i ↦ if i ∈ A then 1 else 0 := rfl

@[simp]
theorem indicatorTuple_apply (A : Finset (Fin n)) (i : Fin n) :
    indicatorTuple A i = if i ∈ A then 1 else 0 := rfl

theorem indicatorTuple_injective : Function.Injective (indicatorTuple (n := n)) := by
  intro A B h
  ext i
  have hi := congrFun h i
  by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp_all

theorem indicatorTuple_inter (A B : Finset (Fin n)) :
    indicatorTuple (A ∩ B) = fun i ↦ indicatorTuple A i * indicatorTuple B i := by
  ext i
  by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp [hA, hB]

/-- The weighted avoidance frequency `f_i(k, m)` of element `i : Fin n` in `ℱ`. -/
@[expose] noncomputable def weightedFreq (ℱ : Finset (Finset (Fin n))) (k m : Fin n → ℕ)
    (i : Fin n) : ℝ :=
  (∑ A ∈ ℱ with i ∉ A, ∏ j ∈ A, (m j : ℝ) / (k j : ℝ)) /
    ∑ A ∈ ℱ, ∏ j ∈ A, (m j : ℝ) / (k j : ℝ)

lemma weightedFreq_def (ℱ : Finset (Finset (Fin n))) (k m : Fin n → ℕ) (i : Fin n) :
    weightedFreq ℱ k m i =
      (∑ A ∈ ℱ with i ∉ A, ∏ j ∈ A, (m j : ℝ) / (k j : ℝ)) /
        ∑ A ∈ ℱ, ∏ j ∈ A, (m j : ℝ) / (k j : ℝ) := rfl

/-- The enlarged family `𝔉_{k,m}` of `n`-tuples in `∏ l, Alphabet k m l` projecting via `Θ` into
the binary indicator vectors of `ℱ`. -/
noncomputable abbrev EnlargedFamily (k m : Fin n → ℕ)
    (ℱ : Finset (Finset (Fin n))) : Type :=
  {x : ∀ l : Fin n, Alphabet k m l //
    ∃ hk : ∀ l, 1 ≤ k l, ∃ A ∈ ℱ, Theta k m hk (fun l ↦ (x l).1) = indicatorTuple A}

noncomputable instance instFintypeEnlargedFamily (k m : Fin n → ℕ)
    (ℱ : Finset (Finset (Fin n))) : Fintype (EnlargedFamily k m ℱ) := by
  classical
  exact Subtype.fintype _

instance instMeasurableSpaceEnlargedFamily (k m : Fin n → ℕ)
    (ℱ : Finset (Finset (Fin n))) : MeasurableSpace (EnlargedFamily k m ℱ) := ⊤

instance instDiscreteMeasurableSpaceEnlargedFamily (k m : Fin n → ℕ)
    (ℱ : Finset (Finset (Fin n))) : DiscreteMeasurableSpace (EnlargedFamily k m ℱ) :=
  ⟨fun _ ↦ trivial⟩

theorem mem_enlargedFamily_iff (k m : Fin n → ℕ) (ℱ : Finset (Finset (Fin n)))
    (hk : ∀ l, 1 ≤ k l) (x : ∀ l : Fin n, Alphabet k m l) :
    (∃ hk' : ∀ l, 1 ≤ k l, ∃ A ∈ ℱ, Theta k m hk' (fun l ↦ (x l).1) = indicatorTuple A) ↔
      ∃ A ∈ ℱ, Theta k m hk (fun l ↦ (x l).1) = indicatorTuple A := by
  constructor
  · rintro ⟨_, A, hA, hEq⟩
    exact ⟨A, hA, hEq⟩
  · intro ⟨A, hA, hEq⟩
    exact ⟨hk, A, hA, hEq⟩

/-- Component-wise multiplication on `EnlargedFamily k m ℱ` when `ℱ` is intersection-closed. -/
@[expose] noncomputable def enlargedFamilyMul {k m : Fin n → ℕ} {ℱ : Finset (Finset (Fin n))}
    (hinf : InfClosed (ℱ : Set (Finset (Fin n))))
    (hk : ∀ l, 1 ≤ k l) (hm : ∀ l, 1 ≤ m l)
    (x y : EnlargedFamily k m ℱ) : EnlargedFamily k m ℱ :=
  ⟨fun l ↦ alphabetMul k m l (hk l) (hm l) (x.1 l) (y.1 l), by
    obtain ⟨_, A, hA, hAx⟩ := x.2
    obtain ⟨_, B, hB, hBy⟩ := y.2
    refine ⟨hk, A ∩ B, hinf hA hB, ?_⟩
    simp only [alphabetMul_val]
    rw [Theta_mul, indicatorTuple_inter]
    ext l
    simpa only [Theta_apply] using congrArg₂ (· * ·) (congrFun hAx l) (congrFun hBy l)⟩

@[simp]
theorem enlargedFamilyMul_val {k m : Fin n → ℕ} {ℱ : Finset (Finset (Fin n))}
    (hinf : InfClosed (ℱ : Set (Finset (Fin n))))
    (hk : ∀ l, 1 ≤ k l) (hm : ∀ l, 1 ≤ m l)
    (x y : EnlargedFamily k m ℱ) (l : Fin n) :
    ((enlargedFamilyMul hinf hk hm x y).1 l).1 = (x.1 l).1 * (y.1 l).1 :=
  rfl

/-- Coordinate fiber of `Alphabet k m l` over `A : Finset (Fin n)`: `{ζ_l^r}` if `l ∈ A`,
and `{ε_l^{j+1}}` if `l ∉ A`. -/
@[expose] noncomputable def coordFiber (k m : Fin n → ℕ) (hk : ∀ l, 1 ≤ k l) (hm : ∀ l, 1 ≤ m l)
    (l : Fin n) (A : Finset (Fin n)) : Finset (Alphabet k m l) := by
  classical
  exact if l ∈ A
    then (Finset.univ : Finset (Fin (m l))).image (alphabetZeta k m l (hk l) (hm l))
    else (Finset.univ : Finset (Fin (k l))).image (alphabetEps k m l (hk l) (hm l))

@[simp]
theorem card_coordFiber (k m : Fin n → ℕ) (hk : ∀ l, 1 ≤ k l) (hm : ∀ l, 1 ≤ m l)
    (l : Fin n) (A : Finset (Fin n)) :
    (coordFiber k m hk hm l A).card = if l ∈ A then m l else k l := by
  classical
  dsimp [coordFiber]
  split_ifs with hl
  · rw [Finset.card_image_of_injective _ (alphabetZeta_injective k m l hk hm),
      Finset.card_univ, Fintype.card_fin]
  · rw [Finset.card_image_of_injective _ (alphabetEps_injective k m l hk hm),
      Finset.card_univ, Fintype.card_fin]

theorem mem_coordFiber_iff (k m : Fin n → ℕ) (hk : ∀ l, 1 ≤ k l) (hm : ∀ l, 1 ≤ m l)
    (l : Fin n) (A : Finset (Fin n)) (a : Alphabet k m l) :
    a ∈ coordFiber k m hk hm l A ↔
      thetaCoord k m hk a.1 = indicatorTuple A l := by
  classical
  simp only [coordFiber, indicatorTuple_apply]
  split_ifs with hl
  · constructor
    · rintro h
      rw [Finset.mem_image] at h
      obtain ⟨r, -, rfl⟩ := h
      simp [alphabetZeta]
    · intro h
      rw [Finset.mem_image]
      rcases (mem_alphabetFinset_iff k m l (hk l) (hm l) a.1).1 a.2 with ⟨j, hj⟩ | ⟨r, hr⟩
      · exfalso
        have ht := congrArg (thetaCoord k m hk) hj
        rw [h, thetaCoord_eps_pow k m hk l (Nat.succ_pos _)] at ht
        exact one_ne_zero ht
      · exact ⟨r, Finset.mem_univ r, Subtype.ext hr.symm⟩
  · constructor
    · rintro h
      rw [Finset.mem_image] at h
      obtain ⟨j, -, rfl⟩ := h
      simp [alphabetEps, thetaCoord_eps_pow k m hk l (Nat.succ_pos _)]
    · intro h
      rw [Finset.mem_image]
      rcases (mem_alphabetFinset_iff k m l (hk l) (hm l) a.1).1 a.2 with ⟨j, hj⟩ | ⟨r, hr⟩
      · exact ⟨j, Finset.mem_univ j, Subtype.ext hj.symm⟩
      · exfalso
        have ht := congrArg (thetaCoord k m hk) hr
        rw [h, thetaCoord_zeta_pow] at ht
        exact zero_ne_one ht

/-- The finset of all tuples in `∏ l, Alphabet k m l` that belong to `EnlargedFamily k m ℱ`. -/
@[expose] noncomputable def enlargedFinset (k m : Fin n → ℕ) (hk : ∀ l, 1 ≤ k l)
    (hm : ∀ l, 1 ≤ m l) (ℱ : Finset (Finset (Fin n))) : Finset (∀ l : Fin n, Alphabet k m l) := by
  classical
  exact ℱ.biUnion (fun A ↦ Fintype.piFinset (fun l ↦ coordFiber k m hk hm l A))

theorem mem_enlargedFinset_iff (k m : Fin n → ℕ) (hk : ∀ l, 1 ≤ k l) (hm : ∀ l, 1 ≤ m l)
    (ℱ : Finset (Finset (Fin n))) (x : ∀ l : Fin n, Alphabet k m l) :
    x ∈ enlargedFinset k m hk hm ℱ ↔
      ∃ A ∈ ℱ, Theta k m hk (fun l ↦ (x l).1) = indicatorTuple A := by
  classical
  simp only [enlargedFinset, Finset.mem_biUnion, Fintype.mem_piFinset]
  refine exists_congr fun A ↦ and_congr_right fun _ ↦ ?_
  simp only [mem_coordFiber_iff, funext_iff, Theta_apply]

theorem card_enlargedFamily_eq_card_enlargedFinset (k m : Fin n → ℕ) (hk : ∀ l, 1 ≤ k l)
    (hm : ∀ l, 1 ≤ m l) (ℱ : Finset (Finset (Fin n))) :
    Fintype.card (EnlargedFamily k m ℱ) = (enlargedFinset k m hk hm ℱ).card := by
  classical
  have hiff : ∀ x, (∃ hk' : ∀ l, 1 ≤ k l, ∃ A ∈ ℱ,
      Theta k m hk' (fun l ↦ (x l).1) = indicatorTuple A) ↔
      x ∈ enlargedFinset k m hk hm ℱ := fun x ↦
    (mem_enlargedFamily_iff k m ℱ hk x).trans (mem_enlargedFinset_iff k m hk hm ℱ x).symm
  rw [← Fintype.card_coe (enlargedFinset k m hk hm ℱ)]
  exact Fintype.card_congr (Equiv.subtypeEquivRight hiff)

theorem pairwiseDisjoint_piFinset_coordFiber (k m : Fin n → ℕ) (hk : ∀ l, 1 ≤ k l)
    (hm : ∀ l, 1 ≤ m l) (ℱ : Finset (Finset (Fin n))) :
    (ℱ : Set (Finset (Fin n))).PairwiseDisjoint
      (fun A ↦ Fintype.piFinset (fun l ↦ coordFiber k m hk hm l A)) := by
  classical
  intro A _ B _ hAB
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro x hxA hxB
  rw [Fintype.mem_piFinset] at hxA hxB
  have h1 : Theta k m hk (fun l ↦ (x l).1) = indicatorTuple A := by
    ext l; exact (mem_coordFiber_iff k m hk hm l A (x l)).1 (hxA l)
  have h2 : Theta k m hk (fun l ↦ (x l).1) = indicatorTuple B := by
    ext l; exact (mem_coordFiber_iff k m hk hm l B (x l)).1 (hxB l)
  exact hAB (indicatorTuple_injective (h1.symm.trans h2))

theorem nonempty_enlargedFamily (k m : Fin n → ℕ) (ℱ : Finset (Finset (Fin n)))
    (hk : ∀ l, 1 ≤ k l) (hm : ∀ l, 1 ≤ m l) (hne : ℱ.Nonempty) :
    Nonempty (EnlargedFamily k m ℱ) := by
  classical
  obtain ⟨A, hA⟩ := hne
  have hne_fib : ∀ l, (coordFiber k m hk hm l A).Nonempty := fun l ↦ by
    rw [← Finset.card_pos, card_coordFiber]
    split_ifs <;> [exact hm l; exact hk l]
  choose f hf using hne_fib
  exact ⟨⟨f, hk, A, hA, funext fun l ↦ (mem_coordFiber_iff k m hk hm l A (f l)).1 (hf l)⟩⟩

/-- Cardinality of `EnlargedFamily k m ℱ`:
`|𝔉_{k,m}| = ∑_{A ∈ ℱ} (∏_{j ∈ A} m_j) (∏_{l ∉ A} k_l)`. -/
theorem card_enlargedFamily (k m : Fin n → ℕ) (ℱ : Finset (Finset (Fin n)))
    (hk : ∀ l, 1 ≤ k l) (hm : ∀ l, 1 ≤ m l) :
    Fintype.card (EnlargedFamily k m ℱ) =
      ∑ A ∈ ℱ, (∏ j ∈ A, m j) * (∏ l ∈ Aᶜ, k l) := by
  classical
  rw [card_enlargedFamily_eq_card_enlargedFinset k m hk hm ℱ, enlargedFinset,
    Finset.card_biUnion (pairwiseDisjoint_piFinset_coordFiber k m hk hm ℱ)]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [Fintype.card_piFinset]
  have hterm : ∀ l : Fin n,
      (coordFiber k m hk hm l A).card =
        (if l ∈ A then m l else 1) * (if l ∈ Aᶜ then k l else 1) :=
    fun l ↦ by
      rw [card_coordFiber]
      by_cases hl : l ∈ A
      · have hlc : l ∉ Aᶜ := by simp [hl]
        simp [hl, hlc]
      · have hlc : l ∈ Aᶜ := by simp [hl]
        simp [hl, hlc]
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter]

theorem card_enlargedFamily_filter_coord_zero (k m : Fin n → ℕ) (ℱ : Finset (Finset (Fin n)))
    (hk : ∀ l, 1 ≤ k l) (hm : ∀ l, 1 ≤ m l) (i : Fin n) :
    Nat.card {x : EnlargedFamily k m ℱ // (x.1 i).1 = 0} =
      ∑ A ∈ ℱ with i ∉ A, (∏ j ∈ A, m j) * (∏ l ∈ Aᶜ.erase i, k l) := by
  classical
  let T : Finset (∀ l : Fin n, Alphabet k m l) :=
    (enlargedFinset k m hk hm ℱ).filter (fun x ↦ (x i).1 = 0)
  have hcard_eq : Nat.card {x : EnlargedFamily k m ℱ // (x.1 i).1 = 0} = T.card := by
    rw [← Fintype.card_coe T, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun := fun ⟨⟨x, hx⟩, hx0⟩ ↦
          ⟨x, Finset.mem_filter.mpr
            ⟨(mem_enlargedFinset_iff k m hk hm ℱ x).2 ((mem_enlargedFamily_iff k m ℱ hk x).1 hx),
             hx0⟩⟩
        invFun := fun ⟨x, hxT⟩ ↦
          ⟨⟨x, (mem_enlargedFamily_iff k m ℱ hk x).2
            ((mem_enlargedFinset_iff k m hk hm ℱ x).1 (Finset.mem_filter.mp hxT).1)⟩,
           (Finset.mem_filter.mp hxT).2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [hcard_eq]
  have hT_eq : T = (ℱ.filter (i ∉ ·)).biUnion (fun A ↦ Fintype.piFinset
      (fun l ↦ if l = i then {alphabetZero k m l} else coordFiber k m hk hm l A)) := by
    ext x
    simp only [T, Finset.mem_filter, mem_enlargedFinset_iff, Finset.mem_biUnion,
      Fintype.mem_piFinset]
    constructor
    · rintro ⟨⟨A, hA, hAx⟩, hxi⟩
      have hiA : i ∉ A := by
        intro hmem
        have hi := congrFun hAx i
        simp [Theta_apply, hxi, indicatorTuple_apply, hmem] at hi
      refine ⟨A, ⟨hA, hiA⟩, fun l ↦ ?_⟩
      split_ifs with hli
      · subst hli; rw [Finset.mem_singleton]; exact Subtype.ext hxi
      · exact (mem_coordFiber_iff k m hk hm l A (x l)).2 (congrFun hAx l)
    · rintro ⟨A, ⟨hA, hiA⟩, hx⟩
      refine ⟨⟨A, hA, funext fun l ↦ ?_⟩, ?_⟩
      · have hxl := hx l
        split_ifs at hxl with hli
        · subst hli; rw [Finset.mem_singleton] at hxl
          simp [hxl, Theta_apply, alphabetZero_val, indicatorTuple_apply, hiA]
        · exact (mem_coordFiber_iff k m hk hm l A (x l)).1 hxl
      · have hxi := hx i
        simp only [↓reduceIte, Finset.mem_singleton] at hxi
        rw [hxi, alphabetZero_val]
  rw [hT_eq, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun A hA ↦ ?_
    have hiA : i ∉ A := (Finset.mem_filter.mp hA).2
    rw [Fintype.card_piFinset]
    have hterm : ∀ l : Fin n,
        (if l = i then ({alphabetZero k m l} : Finset (Alphabet k m l))
            else coordFiber k m hk hm l A).card =
          (if l ∈ A then m l else 1) * (if l ∈ Aᶜ.erase i then k l else 1) := fun l ↦ by
      by_cases hli : l = i
      · subst hli
        simp [hiA]
      · simp only [hli, ↓reduceIte, card_coordFiber]
        by_cases hlA : l ∈ A
        · have hlc : l ∉ Aᶜ.erase i := fun h ↦ (Finset.mem_compl.1 (Finset.mem_erase.1 h).2) hlA
          simp [hlA, hlc]
        · have hlc : l ∈ Aᶜ.erase i := Finset.mem_erase.2 ⟨hli, Finset.mem_compl.2 hlA⟩
          simp [hlA, hlc]
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter]
  · intro A hA B hB hAB
    have hiA : i ∉ A := (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2
    have hiB : i ∉ B := (Finset.mem_filter.mp (Finset.mem_coe.mp hB)).2
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rw [Fintype.mem_piFinset] at hxA hxB
    have hAx : Theta k m hk (fun l ↦ (x l).1) = indicatorTuple A := by
      ext l
      have hxl := hxA l
      split_ifs at hxl with hli
      · subst hli; rw [Finset.mem_singleton] at hxl
        simp [hxl, Theta_apply, alphabetZero_val, indicatorTuple_apply, hiA]
      · exact (mem_coordFiber_iff k m hk hm l A (x l)).1 hxl
    have hBx : Theta k m hk (fun l ↦ (x l).1) = indicatorTuple B := by
      ext l
      have hxl := hxB l
      split_ifs at hxl with hli
      · subst hli; rw [Finset.mem_singleton] at hxl
        simp [hxl, Theta_apply, alphabetZero_val, indicatorTuple_apply, hiB]
      · exact (mem_coordFiber_iff k m hk hm l B (x l)).1 hxl
    exact hAB (indicatorTuple_injective (hAx.symm.trans hBx))

/-- The weighted frequency `f_i(k, m)` equals `k_i * P[X_i = 0]` under the uniform distribution on
`EnlargedFamily k m ℱ`. -/
theorem prob_coord_zero_mul_eq_weightedFreq (k m : Fin n → ℕ) (ℱ : Finset (Finset (Fin n)))
    (hk : ∀ l, 1 ≤ k l) (hm : ∀ l, 1 ≤ m l) (hne : ℱ.Nonempty) (i : Fin n) :
    (k i : ℝ) *
        ((Nat.card {x : EnlargedFamily k m ℱ // (x.1 i).1 = 0} : ℝ) /
          (Fintype.card (EnlargedFamily k m ℱ) : ℝ)) =
      weightedFreq ℱ k m i := by
  have hK_pos : ∀ l, (0 : ℝ) < k l := fun l ↦ Nat.cast_pos.mpr (hk l)
  have hden_pos : 0 < ∑ A ∈ ℱ, ∏ j ∈ A, (m j : ℝ) / (k j : ℝ) :=
    Finset.sum_pos (fun A _ ↦ Finset.prod_pos fun j _ ↦
      div_pos (Nat.cast_pos.mpr (hm j)) (hK_pos j)) hne
  have hP_pos : (0 : ℝ) < ∏ l : Fin n, (k l : ℝ) :=
    Finset.prod_pos fun l _ ↦ hK_pos l
  have hcard_num :
      (k i : ℝ) * (Nat.card {x : EnlargedFamily k m ℱ // (x.1 i).1 = 0} : ℝ) =
        (∏ l : Fin n, (k l : ℝ)) * ∑ A ∈ ℱ with i ∉ A, ∏ j ∈ A, (m j : ℝ) / (k j : ℝ) := by
    rw [card_enlargedFamily_filter_coord_zero k m ℱ hk hm i]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    have hiA : i ∉ A := (Finset.mem_filter.mp hA).2
    have hiAc : i ∈ Aᶜ := Finset.mem_compl.mpr hiA
    have hsplit_c : (k i : ℝ) * ∏ l ∈ Aᶜ.erase i, (k l : ℝ) = ∏ l ∈ Aᶜ, (k l : ℝ) :=
      Finset.mul_prod_erase Aᶜ (fun l ↦ (k l : ℝ)) hiAc
    rw [mul_left_comm, hsplit_c]
    have hsplit_all :
        (∏ l : Fin n, (k l : ℝ)) = (∏ j ∈ A, (k j : ℝ)) * (∏ l ∈ Aᶜ, (k l : ℝ)) := by
      rw [← Finset.prod_compl_mul_prod A (fun l ↦ (k l : ℝ)), mul_comm]
    rw [hsplit_all, Finset.prod_div_distrib, mul_right_comm,
      mul_div_cancel₀ _ (Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hK_pos j).ne')]
  have hcard_den :
      (Fintype.card (EnlargedFamily k m ℱ) : ℝ) =
        (∏ l : Fin n, (k l : ℝ)) * ∑ A ∈ ℱ, ∏ j ∈ A, (m j : ℝ) / (k j : ℝ) := by
    rw [card_enlargedFamily k m ℱ hk hm]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    have hsplit_all :
        (∏ l : Fin n, (k l : ℝ)) = (∏ j ∈ A, (k j : ℝ)) * (∏ l ∈ Aᶜ, (k l : ℝ)) := by
      rw [← Finset.prod_compl_mul_prod A (fun l ↦ (k l : ℝ)), mul_comm]
    rw [hsplit_all, Finset.prod_div_distrib, mul_right_comm,
      mul_div_cancel₀ _ (Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hK_pos j).ne')]
  have hcard_pos : 0 < (Fintype.card (EnlargedFamily k m ℱ) : ℝ) := by
    rw [hcard_den]
    exact mul_pos hP_pos hden_pos
  rw [← mul_div_assoc, weightedFreq_def, div_eq_div_iff hcard_pos.ne' hden_pos.ne',
    hcard_num, hcard_den]
  ring

/-- Weighted frequency `weightedFreq` is invariant under restricting an intersection-closed
family to its ground union support (expressed via a ground-set bijection `e`). -/
theorem weightedFreq_map_equiv {n m₀ : ℕ} (ℱ : Finset (Finset (Fin n)))
    (k m : Fin n → ℕ) (e : Fin m₀ ≃ {i : Fin n // i ∈ ℱ.biUnion id})
    (i : Fin m₀) :
    weightedFreq
        (ℱ.image fun A ↦ Finset.univ.filter fun j : Fin m₀ ↦ (e j).1 ∈ A)
        (fun j ↦ k (e j).1) (fun j ↦ m (e j).1) i =
      weightedFreq ℱ k m (e i).1 := by
  classical
  let f : Finset (Fin n) → Finset (Fin m₀) := fun A ↦ Finset.univ.filter fun j ↦ (e j).1 ∈ A
  have hf_inj : Set.InjOn f (ℱ : Set (Finset (Fin n))) := by
    intro A hA B hB hEq
    ext x
    constructor <;> intro hx
    · have hxU : x ∈ ℱ.biUnion id := Finset.mem_biUnion.mpr ⟨A, hA, hx⟩
      let j := e.symm ⟨x, hxU⟩
      have hjA : j ∈ f A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [j] using hx⟩
      rw [hEq, Finset.mem_filter] at hjA
      simpa [j] using hjA.2
    · have hxU : x ∈ ℱ.biUnion id := Finset.mem_biUnion.mpr ⟨B, hB, hx⟩
      let j := e.symm ⟨x, hxU⟩
      have hjB : j ∈ f B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [j] using hx⟩
      rw [← hEq, Finset.mem_filter] at hjB
      simpa [j] using hjB.2
  have hprod : ∀ A ∈ ℱ,
      (∏ j ∈ f A, (m (e j).1 : ℝ) / (k (e j).1 : ℝ)) =
        ∏ a ∈ A, (m a : ℝ) / (k a : ℝ) := fun A hA ↦ by
    have hinj : ∀ j ∈ f A, ∀ j' ∈ f A, (e j).1 = (e j').1 → j = j' := fun j _ j' _ h ↦
      e.injective (Subtype.ext h)
    refine Finset.prod_nbij (fun j ↦ (e j).1) (fun j hj ↦ (Finset.mem_filter.mp hj).2)
      hinj ?_ (fun _ _ ↦ rfl)
    intro a ha
    have haU : a ∈ ℱ.biUnion id := Finset.mem_biUnion.mpr ⟨A, hA, ha⟩
    refine ⟨e.symm ⟨a, haU⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa using ha⟩), by simp⟩
  have hnum :
      (∑ B ∈ (ℱ.image f).filter (i ∉ ·), ∏ j ∈ B, (m (e j).1 : ℝ) / (k (e j).1 : ℝ)) =
        ∑ A ∈ ℱ.filter ((e i).1 ∉ ·), ∏ a ∈ A, (m a : ℝ) / (k a : ℝ) := by
    have hfilt : (ℱ.image f).filter (i ∉ ·) = (ℱ.filter ((e i).1 ∉ ·)).image f := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨A, hA, rfl⟩, hi⟩
        refine ⟨A, ⟨hA, fun hmem ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)⟩, rfl⟩
      · rintro ⟨A, ⟨hA, hi⟩, rfl⟩
        exact ⟨⟨A, hA, rfl⟩, fun hmem ↦ hi (Finset.mem_filter.mp hmem).2⟩
    rw [hfilt, Finset.sum_image (hf_inj.mono (Finset.filter_subset _ _))]
    exact Finset.sum_congr rfl fun A hA ↦ hprod A (Finset.mem_filter.mp hA).1
  have hden :
      (∑ B ∈ ℱ.image f, ∏ j ∈ B, (m (e j).1 : ℝ) / (k (e j).1 : ℝ)) =
        ∑ A ∈ ℱ, ∏ a ∈ A, (m a : ℝ) / (k a : ℝ) := by
    rw [Finset.sum_image hf_inj]
    exact Finset.sum_congr rfl fun A hA ↦ hprod A hA
  rw [weightedFreq_def, weightedFreq_def, hnum, hden]

end EnlargedFamily

end Papers.arxiv_2305_19338
