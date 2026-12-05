module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wen Huang, Song Shao, and Xiangdong Ye,
"A counterexample on polynomial multiple convergence without commutativity",
arXiv:2301.12409 (staged post-referee revision; initial arXiv date 2023-01-29),
https://arxiv.org/abs/2301.12409. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
public import Mathlib.Data.Nat.Nth
public import Papers.arxiv_2301_12409.OrbitSeparation

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Measure.AtomlessStandardBorel.Transport

/-!
# Fiberwise Conjugacy `R` and Perturbed System `S = R⁻¹ ∘ T ∘ R`

Formalization of the fiberwise Borel isomorphism `R = R₂⁻¹ ∘ R₁ ∘ R₃` on `𝕋 × {0, 1}^ℤ` and
Lemma 2.7 in Huang, Shao, and Ye (`arXiv:2301.12409`).

## Main declarations

- `Papers.arxiv_2301_12409.intNonzeroEnum`, `Papers.arxiv_2301_12409.complementIdxSet`,
  `Papers.arxiv_2301_12409.infinite_complementIdxSet`, `Papers.arxiv_2301_12409.branchPerm`,
  `Papers.arxiv_2301_12409.conjPerm`, `Papers.arxiv_2301_12409.psiPerm`:
  measurable fiberwise integer permutations `π_{p_j, y}`, `π_y = π_{p_1, y} ∘ π_{p_2, y}⁻¹`, and
  shift-space coordinate permutations/flips `ψ_{π_y}`.
- `Papers.arxiv_2301_12409.conjMap`, `Papers.arxiv_2301_12409.measurePreserving_conjMap`,
  `Papers.arxiv_2301_12409.perturbedSkewMap`,
  `Papers.arxiv_2301_12409.perturbedSkewMap_iterate_apply`,
  `Papers.arxiv_2301_12409.perturbedSkewMap_ergodic_and_entropy_zero`:
  invertible measure-preserving conjugacy `R = R₂⁻¹ ∘ R₁ ∘ R₃`, conjugate system
  `S = R⁻¹ ∘ T ∘ R`, its iterate formula, ergodicity, and zero Kolmogorov–Sinai entropy.

## Source correspondence

`main.tex`:
- Section 2.5.3 (lines 651–727): `intNonzeroEnum`, `complementIdxSet`,
  `infinite_complementIdxSet`, `branchPerm`, `conjPerm`, `psiPerm`, `conjMap`,
  `perturbedSkewMap`, `perturbedSkewMap_iterate_apply`.
- Lemma 2.7 (`\label{lem-2}`, lines 729–858): `measurePreserving_conjMap`,
  `measurePreserving_perturbedSkewMap`, `perturbedSkewMap_ergodic_and_entropy_zero`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology BigOperators

namespace Papers.arxiv_2301_12409

section BranchPermutations

private lemma birkhoffSum_two_mul (f : Circle → ℤ) (α : Circle) (m : ℕ) (y : Circle) :
    birkhoffSum (· + α) (fun z ↦ 2 * f z) m y = 2 * birkhoffSum (· + α) f m y := by
  simp [birkhoffSum, Finset.mul_sum]

private lemma measurable_birkhoffSum_circle {f : Circle → ℤ} (hf : Measurable f) (α : Circle)
    (m : ℕ) : Measurable (fun y : Circle ↦ birkhoffSum (· + α) f m y) := by
  unfold birkhoffSum
  refine Finset.measurable_sum (Finset.range m) fun i _ ↦ hf.comp ?_
  exact (measurable_id.add measurable_const).iterate i

/-- Explicit bijection `ℕ ≃ {z : ℤ // z ≠ 0}` sending `0 ↦ 1, 1 ↦ -1, 2 ↦ 2, 3 ↦ -2, ...`. -/
def intNonzeroEnum : ℕ ≃ {z : ℤ // z ≠ 0} where
  toFun n :=
    if n % 2 = 0 then ⟨((n / 2 + 1 : ℕ) : ℤ), by omega⟩
    else ⟨-((n / 2 + 1 : ℕ) : ℤ), by omega⟩
  invFun z :=
    if 0 < z.1 then 2 * (z.1.toNat - 1)
    else 2 * ((-z.1).toNat - 1) + 1
  left_inv n := by
    dsimp only
    by_cases hm : n % 2 = 0
    · simp only [hm, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      have hpos : (0 : ℤ) < (n / 2 : ℕ) + 1 := by omega
      simp only [hpos, ↓reduceIte]
      omega
    · simp only [hm, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      have hnpos : ¬ ((0 : ℤ) < -((n / 2 : ℕ) + 1)) := by omega
      simp only [hnpos, ↓reduceIte]
      omega
  right_inv z := by
    rcases z with ⟨z, hz⟩
    dsimp only
    by_cases hp : 0 < z
    · simp only [hp, ↓reduceIte]
      have hm : (2 * (z.toNat - 1)) % 2 = 0 := by omega
      simp only [hm, ↓reduceIte]
      ext; dsimp only; omega
    · simp only [hp, ↓reduceIte]
      have hm : (2 * ((-z).toNat - 1) + 1) % 2 ≠ 0 := by omega
      simp only [hm, ↓reduceIte]
      ext; dsimp only; omega

@[simp]
lemma intNonzeroEnum_two_mul (k : ℕ) :
    (intNonzeroEnum (2 * k)).1 = ((k + 1 : ℕ) : ℤ) := by
  simp [intNonzeroEnum]

@[simp]
lemma intNonzeroEnum_two_mul_add_one (k : ℕ) :
    (intNonzeroEnum (2 * k + 1)).1 = -((k + 1 : ℕ) : ℤ) := by
  simp [intNonzeroEnum]
  omega

/-- Index set `L(y) = {i : ℕ | intNonzeroEnum i ∉ {g_{h(M + k)}(y) : k ≥ 0}}`. -/
def complementIdxSet (g : Circle → ℤ) (α : Circle) (h : ℕ → ℤ) (M : ℕ) (y : Circle) : Set ℕ :=
  {i : ℕ | (intNonzeroEnum i).1 ∉
    Set.range (fun k : ℕ ↦ birkhoffSum (· + α) g (h (M + k)).toNat y)}

@[simp, grind =]
lemma mem_complementIdxSet_iff {g : Circle → ℤ} {α : Circle} {h : ℕ → ℤ} {M : ℕ}
    {y : Circle} {i : ℕ} :
    i ∈ complementIdxSet g α h M y ↔
      (intNonzeroEnum i).1 ∉
        Set.range (fun k : ℕ ↦ birkhoffSum (· + α) g (h (M + k)).toNat y) := Iff.rfl

/-- When `g = 2 f`, every Birkhoff sum `g_m(y)` is even, so all odd positive integers lie outside
`{g_{h(M + k)}(y)}_{k ≥ 0}` and `complementIdxSet` is infinite. -/
theorem infinite_complementIdxSet {f : Circle → ℤ} (α : Circle) (h : ℕ → ℤ) (M : ℕ)
    (y : Circle) :
    (complementIdxSet (fun z ↦ 2 * f z) α h M y).Infinite := by
  refine Set.Infinite.mono (s := Set.range (fun k : ℕ ↦ 4 * k)) ?_
    (Set.infinite_range_of_injective fun a b hab ↦ by omega)
  rintro _ ⟨k, rfl⟩
  rw [mem_complementIdxSet_iff]
  rintro ⟨j, hj⟩
  dsimp only at hj
  have heq : 4 * k = 2 * (2 * k) := by ring
  rw [heq, intNonzeroEnum_two_mul, birkhoffSum_two_mul] at hj
  omega

/-- Fiberwise distinctness, nonzeroness, and infinite-complement predicate at `y ∈ 𝕋` for the tail
sequence `{g_{h(M + k)}(y)}_{k ≥ 0}`. -/
def IsDistinctNonzeroTail (g : Circle → ℤ) (α : Circle) (h : ℕ → ℤ) (M : ℕ) (y : Circle) :
    Prop :=
  (∀ k : ℕ, birkhoffSum (· + α) g (h (M + k)).toNat y ≠ 0) ∧
    Function.Injective (fun k : ℕ ↦ birkhoffSum (· + α) g (h (M + k)).toNat y) ∧
    (complementIdxSet g α h M y).Infinite

/-- Piecewise integer map assembling `0 ↦ 0`, `i + 1 ↦ a i` (`i : ℕ`), and
`-(i + 1) ↦ c i` (`i : ℕ`). -/
def branchSeqFun (a c : ℕ → ℤ) (z : ℤ) : ℤ :=
  if z = 0 then 0
  else if 0 < z then a (z.toNat - 1)
  else c ((-z).toNat - 1)

/-- Bijectivity of `branchSeqFun a c` when `a` and `c` are injective sequences of nonzero integers
with disjoint ranges partitioning `ℤ \ {0}`. -/
lemma bijective_branchSeqFun {a c : ℕ → ℤ} (ha0 : ∀ i, a i ≠ 0)
    (hainj : Function.Injective a) (hc0 : ∀ i, c i ≠ 0) (hcinj : Function.Injective c)
    (hdisj : ∀ i j, a i ≠ c j)
    (hcov : ∀ z : ℤ, z ≠ 0 → z ∈ Set.range a ∨ z ∈ Set.range c) :
    Function.Bijective (branchSeqFun a c) := by
  refine ⟨?_, ?_⟩
  · intro z₁ z₂ heq
    dsimp only [branchSeqFun] at heq
    split_ifs at heq
    · omega
    · exact absurd heq.symm (ha0 _)
    · exact absurd heq.symm (hc0 _)
    · exact absurd heq (ha0 _)
    · have hi := hainj heq; omega
    · exact absurd heq (hdisj _ _)
    · exact absurd heq (hc0 _)
    · exact absurd heq.symm (hdisj _ _)
    · have hi := hcinj heq; omega
  · intro z
    by_cases hz : z = 0
    · exact ⟨0, by simp [branchSeqFun, hz]⟩
    · rcases hcov z hz with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · refine ⟨(i + 1 : ℤ), ?_⟩
        have hne : (i + 1 : ℤ) ≠ 0 := by omega
        have hpos : (0 : ℤ) < i + 1 := by omega
        simp [branchSeqFun, hne, hpos]
      · refine ⟨-((j + 1 : ℕ) : ℤ), ?_⟩
        have hidx : (- -((j + 1 : ℕ) : ℤ)).toNat - 1 = j := by omega
        simp only [branchSeqFun]
        split_ifs
        · omega
        · omega
        · exact congrArg c hidx

/-- Valid branch bijection `ℤ ≃ ℤ` at `y ∈ 𝕋` when `IsDistinctNonzeroTail g α h M y` holds. -/
noncomputable def branchPermOfValid {g : Circle → ℤ} {α : Circle} {h : ℕ → ℤ} {M : ℕ}
    {y : Circle} (hy : IsDistinctNonzeroTail g α h M y) : ℤ ≃ ℤ := by
  classical
  exact Equiv.ofBijective
    (branchSeqFun
      (fun i ↦ birkhoffSum (· + α) g (h (M + i)).toNat y)
      (fun i ↦ (intNonzeroEnum (Nat.nth (· ∈ complementIdxSet g α h M y) i)).1))
    (bijective_branchSeqFun
      hy.1
      hy.2.1
      (fun i ↦ (intNonzeroEnum _).2)
      (Subtype.val_injective.comp (intNonzeroEnum.injective.comp (Nat.nth_injective hy.2.2)))
      (fun i j heq ↦
        (Nat.nth_mem_of_infinite hy.2.2 j) ⟨i, heq⟩)
      (fun z hz ↦ by
        by_cases hmem : z ∈ Set.range (fun k : ℕ ↦ birkhoffSum (· + α) g (h (M + k)).toNat y)
        · exact Or.inl hmem
        · refine Or.inr
            ⟨Nat.count (· ∈ complementIdxSet g α h M y) (intNonzeroEnum.symm ⟨z, hz⟩), ?_⟩
          have hr : intNonzeroEnum.symm ⟨z, hz⟩ ∈ complementIdxSet g α h M y := by
            rw [mem_complementIdxSet_iff]
            simpa using hmem
          dsimp only
          rw [Nat.nth_count hr]
          simp))

/-- Branch permutation `π_{p_j, y} : ℤ ≃ ℤ`: for `y ∈ B` (when `IsDistinctNonzeroTail` holds),
sends `0 ↦ 0`, `i + 1 ↦ g_{h(M + i)}(y)` (`i : ℕ`), and `-(i + 1) ↦ l_{j_i(y)}` (`i : ℕ`);
equals `Equiv.refl ℤ` otherwise. -/
noncomputable def branchPerm (B : Set Circle) (g : Circle → ℤ) (α : Circle) (h : ℕ → ℤ)
    (M : ℕ) (y : Circle) : ℤ ≃ ℤ := by
  classical
  exact if hy : y ∈ B ∧ IsDistinctNonzeroTail g α h M y then branchPermOfValid hy.2
  else Equiv.refl ℤ

@[simp, grind =]
lemma branchPerm_zero (B : Set Circle) (g : Circle → ℤ) (α : Circle) (h : ℕ → ℤ) (M : ℕ)
    (y : Circle) :
    branchPerm B g α h M y 0 = 0 := by
  classical
  dsimp only [branchPerm]
  split_ifs with hy
  · simp [branchPermOfValid, branchSeqFun]
  · rfl

@[simp, grind =]
lemma branchPerm_symm_zero (B : Set Circle) (g : Circle → ℤ) (α : Circle) (h : ℕ → ℤ) (M : ℕ)
    (y : Circle) :
    (branchPerm B g α h M y).symm 0 = 0 :=
  (branchPerm B g α h M y).symm_apply_eq.mpr (branchPerm_zero B g α h M y).symm

lemma branchPerm_of_notMem {B : Set Circle} {y : Circle} (hy : y ∉ B) (g : Circle → ℤ)
    (α : Circle) (h : ℕ → ℤ) (M : ℕ) :
    branchPerm B g α h M y = Equiv.refl ℤ := by
  classical
  dsimp only [branchPerm]
  rw [dite_eq_right (fun h' ↦ hy h'.1)]

lemma branchPerm_pos {B : Set Circle} {g : Circle → ℤ} {α : Circle} {h : ℕ → ℤ} {M : ℕ}
    {y : Circle} (hyB : y ∈ B) (hy : IsDistinctNonzeroTail g α h M y) (i : ℕ) :
    branchPerm B g α h M y (i + 1 : ℤ) = birkhoffSum (· + α) g (h (M + i)).toNat y := by
  classical
  dsimp only [branchPerm]
  rw [dite_eq_left ⟨hyB, hy⟩]
  have hne : (i + 1 : ℤ) ≠ 0 := by omega
  have hpos : (0 : ℤ) < i + 1 := by omega
  simp [branchPermOfValid, branchSeqFun, hne, hpos]

lemma branchPerm_neg {B : Set Circle} {g : Circle → ℤ} {α : Circle} {h : ℕ → ℤ} {M : ℕ}
    {y : Circle} (hyB : y ∈ B) (hy : IsDistinctNonzeroTail g α h M y) (i : ℕ) :
    branchPerm B g α h M y (-((i + 1 : ℕ) : ℤ)) =
      (intNonzeroEnum (Nat.nth (· ∈ complementIdxSet g α h M y) i)).1 := by
  classical
  dsimp only [branchPerm]
  rw [dite_eq_left ⟨hyB, hy⟩]
  have hidx : (- -((i + 1 : ℕ) : ℤ)).toNat - 1 = i := by omega
  simp only [branchPermOfValid, Equiv.ofBijective_apply, branchSeqFun]
  split_ifs
  · omega
  · omega
  · exact congrArg
      (fun k ↦ (intNonzeroEnum (Nat.nth (· ∈ complementIdxSet g α h M y) k)).1) hidx

lemma branchPerm_symm_orbit {B : Set Circle} {g : Circle → ℤ} {α : Circle} {h : ℕ → ℤ} {M : ℕ}
    {y : Circle} (hyB : y ∈ B) (hy : IsDistinctNonzeroTail g α h M y) (i : ℕ) :
    (branchPerm B g α h M y).symm (birkhoffSum (· + α) g (h (M + i)).toNat y) = (i + 1 : ℤ) :=
  (branchPerm B g α h M y).symm_apply_eq.mpr (branchPerm_pos hyB hy i).symm

/-- Conjugating integer permutation `π_y = π_{p_1, y} ∘ π_{p_2, y}⁻¹ : ℤ ≃ ℤ`. -/
noncomputable def conjPerm (B : Set Circle) (g : Circle → ℤ) (α : Circle) (h₁ h₂ : ℕ → ℤ)
    (M : ℕ) (y : Circle) : ℤ ≃ ℤ :=
  (branchPerm B g α h₂ M y).symm.trans (branchPerm B g α h₁ M y)

@[simp, grind =]
lemma conjPerm_zero (B : Set Circle) (g : Circle → ℤ) (α : Circle) (h₁ h₂ : ℕ → ℤ) (M : ℕ)
    (y : Circle) :
    conjPerm B g α h₁ h₂ M y 0 = 0 := by
  simp [conjPerm]

@[simp, grind =]
lemma conjPerm_symm_zero (B : Set Circle) (g : Circle → ℤ) (α : Circle) (h₁ h₂ : ℕ → ℤ) (M : ℕ)
    (y : Circle) :
    (conjPerm B g α h₁ h₂ M y).symm 0 = 0 := by
  simp [conjPerm]

lemma conjPerm_of_notMem {B : Set Circle} {y : Circle} (hy : y ∉ B) (g : Circle → ℤ)
    (α : Circle) (h₁ h₂ : ℕ → ℤ) (M : ℕ) :
    conjPerm B g α h₁ h₂ M y = Equiv.refl ℤ := by
  simp [conjPerm, branchPerm_of_notMem hy]

/-- For `y ∈ B` and `n ≥ M`, `π_y(g_{h₂(n)}(y)) = g_{h₁(n)}(y)`. -/
lemma conjPerm_apply_orbit {B : Set Circle} {g : Circle → ℤ} {α : Circle} {h₁ h₂ : ℕ → ℤ}
    {M : ℕ} {y : Circle} (hyB : y ∈ B) (hy₁ : IsDistinctNonzeroTail g α h₁ M y)
    (hy₂ : IsDistinctNonzeroTail g α h₂ M y) {n : ℕ} (hn : M ≤ n) :
    conjPerm B g α h₁ h₂ M y (birkhoffSum (· + α) g (h₂ n).toNat y) =
      birkhoffSum (· + α) g (h₁ n).toNat y := by
  have hdecomp : M + (n - M) = n := Nat.add_sub_of_le hn
  rw [← hdecomp, conjPerm, Equiv.trans_apply, branchPerm_symm_orbit hyB hy₂ (n - M),
    branchPerm_pos hyB hy₁ (n - M)]

/-- Inverse orbit relation: for `y ∈ B` and `n ≥ M`, `π_y⁻¹(g_{h₁(n)}(y)) = g_{h₂(n)}(y)`. -/
lemma conjPerm_symm_apply_orbit {B : Set Circle} {g : Circle → ℤ} {α : Circle} {h₁ h₂ : ℕ → ℤ}
    {M : ℕ} {y : Circle} (hyB : y ∈ B) (hy₁ : IsDistinctNonzeroTail g α h₁ M y)
    (hy₂ : IsDistinctNonzeroTail g α h₂ M y) {n : ℕ} (hn : M ≤ n) :
    (conjPerm B g α h₁ h₂ M y).symm (birkhoffSum (· + α) g (h₁ n).toNat y) =
      birkhoffSum (· + α) g (h₂ n).toNat y :=
  (conjPerm B g α h₁ h₂ M y).symm_apply_eq.mpr
    (conjPerm_apply_orbit hyB hy₁ hy₂ hn).symm

end BranchPermutations

section ShiftAutomorphisms

private lemma finTwo_one_sub_one_sub (x : Fin 2) : 1 - (1 - x) = x := by
  fin_cases x <;> rfl

/-- Coordinate permutation `(φ_π ω)(q) = ω(π q)` on `ShiftSpace` as a measurable automorphism. -/
def coordPermEquiv (π : ℤ ≃ ℤ) : ShiftSpace ≃ᵐ ShiftSpace where
  toFun ω q := ω (π q)
  invFun ω q := ω (π.symm q)
  left_inv ω := funext fun q ↦ congrArg ω (π.apply_symm_apply q)
  right_inv ω := funext fun q ↦ congrArg ω (π.symm_apply_apply q)
  measurable_toFun := Measurable.of_eval fun q ↦ measurable_pi_apply (π q)
  measurable_invFun := Measurable.of_eval fun q ↦ measurable_pi_apply (π.symm q)

@[simp, grind =]
lemma coordPermEquiv_apply (π : ℤ ≃ ℤ) (ω : ShiftSpace) (q : ℤ) :
    coordPermEquiv π ω q = ω (π q) := rfl

@[simp, grind =]
lemma coordPermEquiv_symm_eq (π : ℤ ≃ ℤ) :
    (coordPermEquiv π).symm = coordPermEquiv π.symm := rfl

@[simp, grind =]
lemma coordPermEquiv_refl :
    coordPermEquiv (Equiv.refl ℤ) = MeasurableEquiv.refl ShiftSpace :=
  MeasurableEquiv.ext rfl

lemma coordPermEquiv_trans (π₁ π₂ : ℤ ≃ ℤ) :
    (coordPermEquiv π₁).trans (coordPermEquiv π₂) = coordPermEquiv (π₂.trans π₁) :=
  MeasurableEquiv.ext rfl

theorem measurePreserving_coordPermEquiv (π : ℤ ≃ ℤ) :
    MeasurePreserving (coordPermEquiv π) shiftMeas shiftMeas where
  measurable := (coordPermEquiv π).measurable
  map_eq := by
    rw [shiftMeas_def]
    exact Measure.map_infinitePi_infinitePi_of_inj π.injective

/-- Underlying coordinatewise flip function `ω ↦ fun q ↦ if q ∈ Q then 1 - ω q else ω q`. -/
noncomputable def coordFlipFun (Q : Set ℤ) (ω : ShiftSpace) (q : ℤ) : Fin 2 := by
  classical
  exact if q ∈ Q then 1 - ω q else ω q

lemma coordFlipFun_apply (Q : Set ℤ) (ω : ShiftSpace) (q : ℤ) [Decidable (q ∈ Q)] :
    coordFlipFun Q ω q = if q ∈ Q then 1 - ω q else ω q := by
  classical
  dsimp only [coordFlipFun]
  split_ifs <;> rfl

lemma coordFlipFun_involutive (Q : Set ℤ) : Function.Involutive (coordFlipFun Q) := by
  classical
  intro ω
  refine funext fun q ↦ ?_
  simp only [coordFlipFun_apply]
  split_ifs
  · exact finTwo_one_sub_one_sub _
  · rfl

/-- Measurability of the coordinatewise flip map `coordFlipFun Q`. -/
lemma measurable_coordFlipFun (Q : Set ℤ) : Measurable (coordFlipFun Q) := by
  classical
  refine Measurable.of_eval fun q ↦ ?_
  have heq : (fun ω : ShiftSpace ↦ coordFlipFun Q ω q) =
      fun ω : ShiftSpace ↦ if q ∈ Q then 1 - ω q else ω q :=
    funext fun ω ↦ coordFlipFun_apply Q ω q
  rw [heq]
  split_ifs
  · exact (measurable_const : Measurable fun _ : ShiftSpace ↦ (1 : Fin 2)).sub
      (measurable_pi_apply q)
  · exact measurable_pi_apply q

/-- Coordinate flip involution `(φ^Q ω)(q) = 1 - ω(q)` for `q ∈ Q` and `ω(q)` for `q ∉ Q`. -/
noncomputable def coordFlipEquiv (Q : Set ℤ) : ShiftSpace ≃ᵐ ShiftSpace where
  toFun := coordFlipFun Q
  invFun := coordFlipFun Q
  left_inv := coordFlipFun_involutive Q
  right_inv := coordFlipFun_involutive Q
  measurable_toFun := measurable_coordFlipFun Q
  measurable_invFun := measurable_coordFlipFun Q

@[simp, grind =]
lemma coordFlipEquiv_apply (Q : Set ℤ) (ω : ShiftSpace) (q : ℤ) [Decidable (q ∈ Q)] :
    coordFlipEquiv Q ω q = if q ∈ Q then 1 - ω q else ω q :=
  coordFlipFun_apply Q ω q

@[simp, grind =]
lemma coordFlipEquiv_symm_eq (Q : Set ℤ) :
    (coordFlipEquiv Q).symm = coordFlipEquiv Q := rfl

@[simp, grind =]
lemma coordFlipEquiv_empty :
    coordFlipEquiv (∅ : Set ℤ) = MeasurableEquiv.refl ShiftSpace := by
  classical
  refine MeasurableEquiv.ext (funext fun ω ↦ funext fun q ↦ ?_)
  simp

private lemma measure_map_one_sub_uniformFinTwo :
    uniformFinTwoMeasure.map (fun x : Fin 2 ↦ 1 - x) = uniformFinTwoMeasure := by
  have hm : Measurable (fun x : Fin 2 ↦ 1 - x) := measurable_of_finite _
  simp [uniformFinTwoMeasure_def, Measure.map_add, Measure.map_smul, hm, hm.aemeasurable,
    add_comm]

theorem measurePreserving_coordFlipEquiv (Q : Set ℤ) :
    MeasurePreserving (coordFlipEquiv Q) shiftMeas shiftMeas where
  measurable := (coordFlipEquiv Q).measurable
  map_eq := by
    classical
    let step : ℤ → Fin 2 → Fin 2 := fun q x ↦ if q ∈ Q then 1 - x else x
    have hfun : (⇑(coordFlipEquiv Q) : ShiftSpace → ShiftSpace) = fun ω q ↦ step q (ω q) := by
      refine funext fun ω ↦ funext fun q ↦ ?_
      simp [step]
    rw [shiftMeas_def, hfun, Measure.infinitePi_map_pi _ fun _ ↦ measurable_of_finite _]
    refine congrArg Measure.infinitePi (funext fun q ↦ ?_)
    dsimp only [step]
    split_ifs
    · exact measure_map_one_sub_uniformFinTwo
    · exact Measure.map_id

/-- Fiber flip set `Q_y = {g_{h₁(n)}(y) : n ≥ M, n ∈ F}` for `y ∈ B`, and `∅` for `y ∉ B`. -/
noncomputable def flipSet (B : Set Circle) (g : Circle → ℤ) (α : Circle) (h₁ : ℕ → ℤ) (F : Set ℕ)
    (M : ℕ) (y : Circle) : Set ℤ := by
  classical
  exact if y ∈ B then {z : ℤ | ∃ n ≥ M, n ∈ F ∧ birkhoffSum (· + α) g (h₁ n).toNat y = z}
  else ∅

lemma flipSet_of_notMem {B : Set Circle} {y : Circle} (hy : y ∉ B) (g : Circle → ℤ)
    (α : Circle) (h₁ : ℕ → ℤ) (F : Set ℕ) (M : ℕ) :
    flipSet B g α h₁ F M y = ∅ := by
  classical
  simp [flipSet, hy]

lemma mem_flipSet_iff_of_mem {B : Set Circle} {y : Circle} (hy : y ∈ B) (g : Circle → ℤ)
    (α : Circle) (h₁ : ℕ → ℤ) (F : Set ℕ) (M : ℕ) (z : ℤ) :
    z ∈ flipSet B g α h₁ F M y ↔
      ∃ n ≥ M, n ∈ F ∧ birkhoffSum (· + α) g (h₁ n).toNat y = z := by
  classical
  simp [flipSet, hy]

/-- Fiberwise shift-space automorphism `ψ_{π_y} = φ_{π_y} ∘ φ^{Q_y} : ShiftSpace ≃ᵐ ShiftSpace`. -/
noncomputable def psiPerm (B : Set Circle) (g : Circle → ℤ) (α : Circle) (h₁ h₂ : ℕ → ℤ)
    (F : Set ℕ) (M : ℕ) (y : Circle) : ShiftSpace ≃ᵐ ShiftSpace :=
  (coordFlipEquiv (flipSet B g α h₁ F M y)).trans
    (coordPermEquiv (conjPerm B g α h₁ h₂ M y))

lemma psiPerm_of_notMem {B : Set Circle} {y : Circle} (hy : y ∉ B) (g : Circle → ℤ)
    (α : Circle) (h₁ h₂ : ℕ → ℤ) (F : Set ℕ) (M : ℕ) :
    psiPerm B g α h₁ h₂ F M y = MeasurableEquiv.refl ShiftSpace := by
  refine MeasurableEquiv.ext (funext fun ω ↦ funext fun q ↦ ?_)
  simp [psiPerm, conjPerm_of_notMem hy, flipSet_of_notMem hy]

theorem measurePreserving_psiPerm (B : Set Circle) (g : Circle → ℤ) (α : Circle) (h₁ h₂ : ℕ → ℤ)
    (F : Set ℕ) (M : ℕ) (y : Circle) :
    MeasurePreserving (psiPerm B g α h₁ h₂ F M y) shiftMeas shiftMeas :=
  (measurePreserving_coordFlipEquiv _).trans (measurePreserving_coordPermEquiv _)

/-- At coordinate `0`, `(ψ_{π_y} ω)(0) = ω(0)` whenever `y ∈ B` and `h₁` has nonzero tail. -/
lemma psiPerm_zero_apply {B : Set Circle} {g : Circle → ℤ} {α : Circle} {h₁ h₂ : ℕ → ℤ}
    {F : Set ℕ} {M : ℕ} {y : Circle} (hyB : y ∈ B)
    (hy₁ : IsDistinctNonzeroTail g α h₁ M y) (ω : ShiftSpace) :
    psiPerm B g α h₁ h₂ F M y ω 0 = ω 0 := by
  classical
  have h0_notMem : (0 : ℤ) ∉ flipSet B g α h₁ F M y := by
    rw [mem_flipSet_iff_of_mem hyB]
    rintro ⟨n, hn, _, heq⟩
    have hdecomp : M + (n - M) = n := Nat.add_sub_of_le hn
    rw [← hdecomp] at heq
    exact hy₁.1 (n - M) heq
  simp [psiPerm, h0_notMem]

/-- On the `h₂`-orbit (`n ≥ M`), `(ψ_{π_y} ω)(g_{h₂(n)}(y))` equals `1 - ω(g_{h₁(n)}(y))` when
`n ∈ F` and `ω(g_{h₁(n)}(y))` when `n ∉ F`. -/
lemma psiPerm_apply_orbit {B : Set Circle} {g : Circle → ℤ} {α : Circle} {h₁ h₂ : ℕ → ℤ}
    {F : Set ℕ} {M : ℕ} {y : Circle} (hyB : y ∈ B)
    (hy₁ : IsDistinctNonzeroTail g α h₁ M y) (hy₂ : IsDistinctNonzeroTail g α h₂ M y)
    {n : ℕ} (hn : M ≤ n) (ω : ShiftSpace) :
    psiPerm B g α h₁ h₂ F M y ω (birkhoffSum (· + α) g (h₂ n).toNat y) =
      by
        classical
        exact if n ∈ F then 1 - ω (birkhoffSum (· + α) g (h₁ n).toNat y)
        else ω (birkhoffSum (· + α) g (h₁ n).toNat y) := by
  classical
  have horb := conjPerm_apply_orbit hyB hy₁ hy₂ hn
  have hmem_iff : birkhoffSum (· + α) g (h₁ n).toNat y ∈ flipSet B g α h₁ F M y ↔ n ∈ F := by
    rw [mem_flipSet_iff_of_mem hyB]
    refine ⟨?_, fun hnF ↦ ⟨n, hn, hnF, rfl⟩⟩
    rintro ⟨m, hm, hmF, heq⟩
    have hmn : m = n := by
      have hm_eq : M + (m - M) = m := Nat.add_sub_of_le hm
      have hn_eq : M + (n - M) = n := Nat.add_sub_of_le hn
      rw [← hm_eq, ← hn_eq] at heq
      have hsub := hy₁.2.1 heq
      omega
    rwa [← hmn]
  simp only [psiPerm, MeasurableEquiv.trans_apply, coordPermEquiv_apply, coordFlipEquiv_apply,
    horb]
  split_ifs with h1 h2 h3
  · rfl
  · exact absurd (hmem_iff.mp h1) h2
  · exact absurd (hmem_iff.mpr h3) h1
  · rfl

/-- Inverse `ψ_{π_y}⁻¹` at coordinate `0`: `(ψ_{π_y}⁻¹ ω)(0) = ω(0)`. -/
lemma psiPerm_symm_zero_apply {B : Set Circle} {g : Circle → ℤ} {α : Circle} {h₁ h₂ : ℕ → ℤ}
    {F : Set ℕ} {M : ℕ} {y : Circle} (hyB : y ∈ B)
    (hy₁ : IsDistinctNonzeroTail g α h₁ M y) (ω : ShiftSpace) :
    (psiPerm B g α h₁ h₂ F M y).symm ω 0 = ω 0 := by
  classical
  have h0_notMem : (0 : ℤ) ∉ flipSet B g α h₁ F M y := by
    rw [mem_flipSet_iff_of_mem hyB]
    rintro ⟨n, hn, _, heq⟩
    have hdecomp : M + (n - M) = n := Nat.add_sub_of_le hn
    rw [← hdecomp] at heq
    exact hy₁.1 (n - M) heq
  simp [psiPerm, h0_notMem]

/-- Inverse `ψ_{π_y}⁻¹` on the `h₁`-orbit (`n ≥ M`): `(ψ_{π_y}⁻¹ ω)(g_{h₁(n)}(y))` equals
`1 - ω(g_{h₂(n)}(y))` when `n ∈ F` and `ω(g_{h₂(n)}(y))` when `n ∉ F`. -/
lemma psiPerm_symm_apply_orbit {B : Set Circle} {g : Circle → ℤ} {α : Circle} {h₁ h₂ : ℕ → ℤ}
    {F : Set ℕ} {M : ℕ} {y : Circle} (hyB : y ∈ B)
    (hy₁ : IsDistinctNonzeroTail g α h₁ M y) (hy₂ : IsDistinctNonzeroTail g α h₂ M y)
    {n : ℕ} (hn : M ≤ n) (ω : ShiftSpace) :
    (psiPerm B g α h₁ h₂ F M y).symm ω (birkhoffSum (· + α) g (h₁ n).toNat y) =
      by
        classical
        exact if n ∈ F then 1 - ω (birkhoffSum (· + α) g (h₂ n).toNat y)
        else ω (birkhoffSum (· + α) g (h₂ n).toNat y) := by
  classical
  have horb_symm := conjPerm_symm_apply_orbit hyB hy₁ hy₂ hn
  have hmem_iff : birkhoffSum (· + α) g (h₁ n).toNat y ∈ flipSet B g α h₁ F M y ↔ n ∈ F := by
    rw [mem_flipSet_iff_of_mem hyB]
    refine ⟨?_, fun hnF ↦ ⟨n, hn, hnF, rfl⟩⟩
    rintro ⟨m, hm, hmF, heq⟩
    have hmn : m = n := by
      have hm_eq : M + (m - M) = m := Nat.add_sub_of_le hm
      have hn_eq : M + (n - M) = n := Nat.add_sub_of_le hn
      rw [← hm_eq, ← hn_eq] at heq
      have hsub := hy₁.2.1 heq
      omega
    rwa [← hmn]
  simp only [psiPerm, MeasurableEquiv.trans_symm, MeasurableEquiv.trans_apply,
    coordFlipEquiv_symm_eq, coordPermEquiv_symm_eq, coordFlipEquiv_apply, coordPermEquiv_apply,
    horb_symm]
  split_ifs with h1 h2 h3
  · rfl
  · exact absurd (hmem_iff.mp h1) h2
  · exact absurd (hmem_iff.mpr h3) h1
  · rfl

end ShiftAutomorphisms

section ConjugacyAndPerturbedSystem

private lemma measurableSet_isDistinctNonzeroTail {g : Circle → ℤ} (hg : Measurable g)
    (α : Circle) (h : ℕ → ℤ) (M : ℕ) :
    MeasurableSet {y : Circle | IsDistinctNonzeroTail g α h M y} := by
  have heq : {y : Circle | IsDistinctNonzeroTail g α h M y} =
      (⋂ k : ℕ, {y : Circle | birkhoffSum (· + α) g (h (M + k)).toNat y ≠ 0}) ∩
      (⋂ k₁ : ℕ, ⋂ k₂ : ℕ, ⋂ (_ : k₁ ≠ k₂),
        {y : Circle | birkhoffSum (· + α) g (h (M + k₁)).toNat y ≠
          birkhoffSum (· + α) g (h (M + k₂)).toNat y}) ∩
      (⋂ N : ℕ, ⋃ i : ℕ, ⋃ (_ : N ≤ i), ⋂ k : ℕ,
        {y : Circle | birkhoffSum (· + α) g (h (M + k)).toNat y ≠ (intNonzeroEnum i).1}) := by
    ext y
    simp only [Set.mem_ofPred_eq, IsDistinctNonzeroTail, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_iUnion, Set.infinite_iff_exists_gt, mem_complementIdxSet_iff, Set.mem_range,
      not_exists]
    refine ⟨fun ⟨h0, hinj, hinf⟩ ↦ ⟨⟨h0, fun k₁ k₂ hne heq ↦ hne (hinj heq)⟩, fun N ↦ ?_⟩,
      fun ⟨⟨h0, hinj⟩, hinf⟩ ↦ ⟨h0, fun k₁ k₂ heq ↦ by_contra fun hne ↦ hinj k₁ k₂ hne heq,
        fun N ↦ ?_⟩⟩
    · obtain ⟨i, hi, hgt⟩ := hinf N
      exact ⟨i, hgt.le, hi⟩
    · obtain ⟨i, hge, hi⟩ := hinf (N + 1)
      exact ⟨i, hi, by omega⟩
  rw [heq]
  refine MeasurableSet.inter (MeasurableSet.inter ?_ ?_) ?_
  · refine MeasurableSet.iInter fun k ↦ ?_
    exact ((measurable_birkhoffSum_circle hg α (h (M + k)).toNat)
      (measurableSet_singleton 0)).compl
  · refine MeasurableSet.iInter fun k₁ ↦ MeasurableSet.iInter fun k₂ ↦
      MeasurableSet.iInter fun _ ↦ ?_
    exact (measurableSet_eq_fun (measurable_birkhoffSum_circle hg α (h (M + k₁)).toNat)
      (measurable_birkhoffSum_circle hg α (h (M + k₂)).toNat)).compl
  · refine MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun i ↦
      MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun k ↦ ?_
    exact ((measurable_birkhoffSum_circle hg α (h (M + k)).toNat)
      (measurableSet_singleton _)).compl

private lemma measurableSet_complementIdxSet {g : Circle → ℤ} (hg : Measurable g) (α : Circle)
    (h : ℕ → ℤ) (M i : ℕ) :
    MeasurableSet {y : Circle | i ∈ complementIdxSet g α h M y} := by
  have heq : {y : Circle | i ∈ complementIdxSet g α h M y} =
      ⋂ k : ℕ, {y : Circle | birkhoffSum (· + α) g (h (M + k)).toNat y ≠ (intNonzeroEnum i).1} := by
    ext y; simp
  rw [heq]
  exact MeasurableSet.iInter fun k ↦
    ((measurable_birkhoffSum_circle hg α (h (M + k)).toNat) (measurableSet_singleton _)).compl

private lemma nth_eq_iff_mem_and_card_filter_eq {P : ℕ → Prop} [DecidablePred P]
    (hinf : {n : ℕ | P n}.Infinite) (i r : ℕ) :
    Nat.nth P i = r ↔ P r ∧ (Finset.filter P (Finset.range r)).card = i := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    refine ⟨Nat.nth_mem_of_infinite hinf i, ?_⟩
    rw [← Nat.count_eq_card_filter_range, Nat.count_nth_of_infinite hinf]
  · rintro ⟨hPr, hcard⟩
    rw [← Nat.count_eq_card_filter_range] at hcard
    rw [← hcard, Nat.nth_count hPr]

private lemma measurableSet_nth_complementIdxSet_eq {g : Circle → ℤ} (hg : Measurable g)
    (α : Circle) (h : ℕ → ℤ) (M i r : ℕ) :
    MeasurableSet {y : Circle | (complementIdxSet g α h M y).Infinite ∧
      Nat.nth (· ∈ complementIdxSet g α h M y) i = r} := by
  classical
  let sPow : Finset (Finset ℕ) :=
    (Finset.range r).powerset.filter (fun s ↦ s.card = i)
  have heq : {y : Circle | (complementIdxSet g α h M y).Infinite ∧
      Nat.nth (· ∈ complementIdxSet g α h M y) i = r} =
      {y : Circle | (complementIdxSet g α h M y).Infinite} ∩
      {y : Circle | r ∈ complementIdxSet g α h M y} ∩
      ⋃ s ∈ sPow,
        ((⋂ u ∈ s, {y : Circle | u ∈ complementIdxSet g α h M y}) ∩
         (⋂ u ∈ Finset.range r \ s, {y : Circle | u ∉ complementIdxSet g α h M y})) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter]
    refine ⟨fun ⟨hinf, hnth⟩ ↦ ?_, fun ⟨⟨hinf, hr⟩, s, hsPow, hin, hout⟩ ↦ ?_⟩
    · obtain ⟨hr, hcard⟩ := (nth_eq_iff_mem_and_card_filter_eq hinf i r).mp hnth
      refine ⟨⟨hinf, hr⟩, Finset.filter (· ∈ complementIdxSet g α h M y) (Finset.range r),
        Finset.mem_filter.mpr ?_,
        fun u hu ↦ (Finset.mem_filter.mp hu).2,
        fun u hu hu_mem ↦
          (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1, hu_mem⟩)⟩
      refine ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
      convert hcard
      exact mem_complementIdxSet_iff
    · rw [Finset.mem_filter, Finset.mem_powerset] at hsPow
      obtain ⟨hsub, hcard⟩ := hsPow
      have hfilt : Finset.filter (· ∈ complementIdxSet g α h M y) (Finset.range r) = s := by
        ext u
        simp only [Finset.mem_filter]
        refine ⟨fun ⟨hur, hum⟩ ↦ ?_, fun hus ↦ ⟨hsub hus, hin u hus⟩⟩
        by_contra hus
        exact hout u (Finset.mem_sdiff.mpr ⟨hur, hus⟩) hum
      refine ⟨hinf, (nth_eq_iff_mem_and_card_filter_eq hinf i r).mpr ⟨hr, ?_⟩⟩
      convert hcard
      simpa only [mem_complementIdxSet_iff] using hfilt
  have hinf_meas : MeasurableSet {y : Circle | (complementIdxSet g α h M y).Infinite} := by
    have heq' : {y : Circle | (complementIdxSet g α h M y).Infinite} =
        ⋂ N : ℕ, ⋃ j : ℕ, ⋃ (_ : N ≤ j), {y : Circle | j ∈ complementIdxSet g α h M y} := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.infinite_iff_exists_gt, Set.mem_iInter, Set.mem_iUnion]
      exact ⟨fun h N ↦ let ⟨j, hj, hgt⟩ := h N; ⟨j, hgt.le, hj⟩,
        fun h N ↦ let ⟨j, hge, hj⟩ := h (N + 1); ⟨j, hj, by omega⟩⟩
    rw [heq']
    exact MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun j ↦
      MeasurableSet.iUnion fun _ ↦ measurableSet_complementIdxSet hg α h M j
  rw [heq]
  refine MeasurableSet.inter (MeasurableSet.inter hinf_meas
    (measurableSet_complementIdxSet hg α h M r)) ?_
  refine Finset.measurableSet_biUnion sPow fun s _ ↦ MeasurableSet.inter ?_ ?_
  · exact Finset.measurableSet_biInter s fun u _ ↦ measurableSet_complementIdxSet hg α h M u
  · exact Finset.measurableSet_biInter (Finset.range r \ s) fun u _ ↦
      (measurableSet_complementIdxSet hg α h M u).compl

private lemma measurableSet_branchPerm_eq {B : Set Circle} (hB : MeasurableSet B)
    {g : Circle → ℤ} (hg : Measurable g) (α : Circle) (h : ℕ → ℤ) (M : ℕ) (q m : ℤ) :
    MeasurableSet {y : Circle | branchPerm B g α h M y q = m} := by
  classical
  let V : Set Circle := B ∩ {y : Circle | IsDistinctNonzeroTail g α h M y}
  have hV : MeasurableSet V := hB.inter (measurableSet_isDistinctNonzeroTail hg α h M)
  have hsplit : {y : Circle | branchPerm B g α h M y q = m} =
      (V ∩ {y : Circle | branchPerm B g α h M y q = m}) ∪
      (Vᶜ ∩ {y : Circle | branchPerm B g α h M y q = m}) := by
    ext y; simp [V]; tauto
  rw [hsplit]
  refine MeasurableSet.union ?_ ?_
  · by_cases hq0 : q = 0
    · subst hq0
      have heq : V ∩ {y : Circle | branchPerm B g α h M y 0 = m} =
          if 0 = m then V else ∅ := by
        ext y; simp only [branchPerm_zero]; split_ifs <;> simp_all
      rw [heq]; split_ifs
      · exact hV
      · exact MeasurableSet.empty
    · by_cases hqp : 0 < q
      · have heq : V ∩ {y : Circle | branchPerm B g α h M y q = m} =
            V ∩ {y : Circle | birkhoffSum (· + α) g (h (M + (q.toNat - 1))).toNat y = m} := by
          ext y
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, V]
          refine ⟨fun ⟨⟨hyB, hyT⟩, hval⟩ ↦ ⟨⟨hyB, hyT⟩, ?_⟩,
            fun ⟨⟨hyB, hyT⟩, hval⟩ ↦ ⟨⟨hyB, hyT⟩, ?_⟩⟩
          · have hq_eq : ((q.toNat - 1 : ℕ) : ℤ) + 1 = q := by omega
            have hp := branchPerm_pos hyB hyT (q.toNat - 1)
            rw [hq_eq] at hp
            rwa [← hp]
          · have hq_eq : ((q.toNat - 1 : ℕ) : ℤ) + 1 = q := by omega
            have hp := branchPerm_pos hyB hyT (q.toNat - 1)
            rw [hq_eq] at hp
            rwa [hp]
        rw [heq]
        exact hV.inter ((measurable_birkhoffSum_circle hg α _) (measurableSet_singleton m))
      · have heq : V ∩ {y : Circle | branchPerm B g α h M y q = m} =
            V ∩ ⋃ r : ℕ, ⋃ (_ : (intNonzeroEnum r).1 = m),
              {y : Circle | (complementIdxSet g α h M y).Infinite ∧
                Nat.nth (· ∈ complementIdxSet g α h M y) ((-q).toNat - 1) = r} := by
          ext y
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, V]
          refine ⟨fun ⟨⟨hyB, hyT⟩, hval⟩ ↦ ?_, fun ⟨⟨hyB, hyT⟩, r, hr_eq, _, hnth⟩ ↦ ?_⟩
          · have hq_eq : -((((-q).toNat - 1) + 1 : ℕ) : ℤ) = q := by omega
            have hn := branchPerm_neg hyB hyT ((-q).toNat - 1)
            rw [hq_eq] at hn
            rw [hn] at hval
            exact ⟨⟨hyB, hyT⟩, _, hval, hyT.2.2, rfl⟩
          · have hq_eq : -((((-q).toNat - 1) + 1 : ℕ) : ℤ) = q := by omega
            have hn := branchPerm_neg hyB hyT ((-q).toNat - 1)
            rw [hq_eq] at hn
            exact ⟨⟨hyB, hyT⟩, by rw [hn, hnth, hr_eq]⟩
        rw [heq]
        exact hV.inter (MeasurableSet.iUnion fun r ↦ MeasurableSet.iUnion fun _ ↦
          measurableSet_nth_complementIdxSet_eq hg α h M ((-q).toNat - 1) r)
  · have heq : Vᶜ ∩ {y : Circle | branchPerm B g α h M y q = m} =
        if q = m then Vᶜ else ∅ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, V]
      have hnot : ¬ (y ∈ B ∧ IsDistinctNonzeroTail g α h M y) →
          branchPerm B g α h M y q = q := by
        intro h'; dsimp only [branchPerm]; rw [dite_eq_right h']; rfl
      split_ifs with hqm
      · subst hqm
        refine ⟨fun ⟨hyV, _⟩ ↦ hyV, fun hyV ↦ ⟨hyV, hnot hyV⟩⟩
      · refine ⟨fun ⟨hyV, hval⟩ ↦ False.elim (hqm ((hnot hyV).symm.trans hval)),
          fun h ↦ False.elim h⟩
    rw [heq]; split_ifs
    · exact hV.compl
    · exact MeasurableSet.empty

/-- Measurability of the forward fiberwise coordinate-permutation map `R_j`. -/
lemma measurable_fiberPerm_toFun {B : Set Circle} (hB : MeasurableSet B)
    {g : Circle → ℤ} (hg : Measurable g) (α : Circle) (h : ℕ → ℤ) (M : ℕ) :
    Measurable (fun p : PhaseSpace ↦ (p.1, coordPermEquiv (branchPerm B g α h M p.1) p.2)) := by
  classical
  refine Measurable.prodMk measurable_fst (Measurable.of_eval fun q ↦ ?_)
  refine measurable_to_countable' fun b ↦ ?_
  have hpre : (fun p : PhaseSpace ↦ coordPermEquiv (branchPerm B g α h M p.1) p.2 q) ⁻¹' {b} =
      ⋃ m : ℤ, ({y : Circle | branchPerm B g α h M y q = m} ×ˢ
        ((fun ω : ShiftSpace ↦ ω m) ⁻¹' {b})) := by
    ext p; simp only [Set.mem_preimage, coordPermEquiv_apply, Set.mem_singleton_iff,
      Set.mem_iUnion, Set.mem_prod, Set.mem_ofPred_eq]
    exact ⟨fun h' ↦ ⟨_, rfl, h'⟩, fun ⟨m, hm, hb⟩ ↦ hm ▸ hb⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun m ↦
    (measurableSet_branchPerm_eq hB hg α h M q m).prod
      ((measurable_pi_apply m) (measurableSet_singleton b))

/-- Measurability of the inverse fiberwise coordinate-permutation map `R_j⁻¹`. -/
lemma measurable_fiberPerm_invFun {B : Set Circle} (hB : MeasurableSet B)
    {g : Circle → ℤ} (hg : Measurable g) (α : Circle) (h : ℕ → ℤ) (M : ℕ) :
    Measurable (fun p : PhaseSpace ↦
      (p.1, (coordPermEquiv (branchPerm B g α h M p.1)).symm p.2)) := by
  classical
  refine Measurable.prodMk measurable_fst (Measurable.of_eval fun q ↦ ?_)
  refine measurable_to_countable' fun b ↦ ?_
  have hpre : (fun p : PhaseSpace ↦
      (coordPermEquiv (branchPerm B g α h M p.1)).symm p.2 q) ⁻¹' {b} =
      ⋃ m : ℤ, ({y : Circle | branchPerm B g α h M y m = q} ×ˢ
        ((fun ω : ShiftSpace ↦ ω m) ⁻¹' {b})) := by
    ext p; simp only [Set.mem_preimage, coordPermEquiv_symm_eq, coordPermEquiv_apply,
      Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_prod, Set.mem_ofPred_eq]
    refine ⟨fun h' ↦ ⟨(branchPerm B g α h M p.1).symm q,
      (branchPerm B g α h M p.1).apply_symm_apply q, h'⟩, fun ⟨m, hm, hb⟩ ↦ ?_⟩
    rw [← hm, Equiv.symm_apply_apply]
    exact hb
  rw [hpre]
  exact MeasurableSet.iUnion fun m ↦
    (measurableSet_branchPerm_eq hB hg α h M m q).prod
      ((measurable_pi_apply m) (measurableSet_singleton b))

/-- Fiberwise coordinate-permutation measurable automorphism `R_j(y, ω) = (y, φ_{π_{p_j, y}} ω)`. -/
noncomputable def fiberPermEquiv (B : Set Circle) (hB : MeasurableSet B) {g : Circle → ℤ}
    (hg : Measurable g) (α : Circle) (h : ℕ → ℤ) (M : ℕ) : PhaseSpace ≃ᵐ PhaseSpace where
  toFun p := (p.1, coordPermEquiv (branchPerm B g α h M p.1) p.2)
  invFun p := (p.1, (coordPermEquiv (branchPerm B g α h M p.1)).symm p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  measurable_toFun := measurable_fiberPerm_toFun hB hg α h M
  measurable_invFun := measurable_fiberPerm_invFun hB hg α h M

/-- Measurability of the fiberwise coordinate-flip involution `R₃`. -/
lemma measurable_fiberFlip_toFun {B : Set Circle} (hB : MeasurableSet B)
    {g : Circle → ℤ} (hg : Measurable g) (α : Circle) (h₁ : ℕ → ℤ) (F : Set ℕ) (M : ℕ) :
    Measurable (fun p : PhaseSpace ↦
      (p.1, coordFlipEquiv (flipSet B g α h₁ F M p.1) p.2)) := by
  classical
  have hmem_meas : ∀ q : ℤ, MeasurableSet {y : Circle | q ∈ flipSet B g α h₁ F M y} := by
    intro q
    have heq : {y : Circle | q ∈ flipSet B g α h₁ F M y} =
        B ∩ ⋃ n ∈ F, ⋃ (_ : M ≤ n),
          {y : Circle | birkhoffSum (· + α) g (h₁ n).toNat y = q} := by
      ext y; simp [flipSet]
    rw [heq]
    exact hB.inter (MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iUnion fun _ ↦
        (measurable_birkhoffSum_circle hg α (h₁ n).toNat) (measurableSet_singleton q))
  refine Measurable.prodMk measurable_fst (Measurable.of_eval fun q ↦ ?_)
  have hcoord : (fun p : PhaseSpace ↦ coordFlipEquiv (flipSet B g α h₁ F M p.1) p.2 q) =
      (fun p : PhaseSpace ↦
        if p.1 ∈ {y : Circle | q ∈ flipSet B g α h₁ F M y} then 1 - p.2 q else p.2 q) :=
    funext fun p ↦ by simp
  rw [hcoord]
  exact Measurable.ite ((hmem_meas q).preimage measurable_fst)
    ((measurable_const : Measurable fun _ : PhaseSpace ↦ (1 : Fin 2)).sub
      ((measurable_pi_apply q).comp measurable_snd))
    ((measurable_pi_apply q).comp measurable_snd)

/-- Fiberwise coordinate-flip measurable involution `R₃(y, ω) = (y, φ^{Q_y} ω)`. -/
noncomputable def fiberFlipEquiv (B : Set Circle) (hB : MeasurableSet B) {g : Circle → ℤ}
    (hg : Measurable g) (α : Circle) (h₁ : ℕ → ℤ) (F : Set ℕ) (M : ℕ) :
    PhaseSpace ≃ᵐ PhaseSpace where
  toFun p := (p.1, coordFlipEquiv (flipSet B g α h₁ F M p.1) p.2)
  invFun p := (p.1, coordFlipEquiv (flipSet B g α h₁ F M p.1) p.2)
  left_inv p := Prod.ext rfl (coordFlipFun_involutive _ p.2)
  right_inv p := Prod.ext rfl (coordFlipFun_involutive _ p.2)
  measurable_toFun := measurable_fiberFlip_toFun hB hg α h₁ F M
  measurable_invFun := measurable_fiberFlip_toFun hB hg α h₁ F M

private theorem measurePreserving_fiberMap (Φ : Circle → ShiftSpace ≃ᵐ ShiftSpace)
    (hmeas : Measurable (fun p : PhaseSpace ↦ (p.1, Φ p.1 p.2)))
    (hmp : ∀ y : Circle, MeasurePreserving (Φ y) shiftMeas shiftMeas) :
    MeasurePreserving (fun p : PhaseSpace ↦ (p.1, Φ p.1 p.2)) phaseMeas phaseMeas where
  measurable := hmeas
  map_eq := by
    rw [phaseMeas_def]
    symm
    refine Measure.prod_eq fun s t hs ht ↦ ?_
    symm
    have hpre_meas : MeasurableSet ((fun p : PhaseSpace ↦ (p.1, Φ p.1 p.2)) ⁻¹' (s ×ˢ t)) :=
      (hs.prod ht).preimage hmeas
    rw [Measure.map_apply hmeas (hs.prod ht), Measure.prod_apply hpre_meas]
    have hfib : ∀ y : Circle,
        shiftMeas (Prod.mk y ⁻¹' ((fun p : PhaseSpace ↦ (p.1, Φ p.1 p.2)) ⁻¹' (s ×ˢ t))) =
          s.indicator (fun _ ↦ shiftMeas t) y := by
      intro y
      by_cases hy : y ∈ s
      · have hpre : Prod.mk y ⁻¹' ((fun p : PhaseSpace ↦ (p.1, Φ p.1 p.2)) ⁻¹' (s ×ˢ t)) =
            (Φ y) ⁻¹' t := by
          ext ω; simp [hy]
        rw [hpre, (hmp y).measure_preimage ht.nullMeasurableSet, Set.indicator_of_mem hy]
      · have hpre : Prod.mk y ⁻¹' ((fun p : PhaseSpace ↦ (p.1, Φ p.1 p.2)) ⁻¹' (s ×ˢ t)) = ∅ := by
          ext ω; simp [hy]
        rw [hpre, measure_empty, Set.indicator_of_notMem hy]
    simp_rw [hfib]
    rw [mul_comm, ← lintegral_indicator_const hs]

/-- Invertible measure-preserving conjugacy `R = R₂⁻¹ ∘ R₁ ∘ R₃ : PhaseSpace ≃ᵐ PhaseSpace`
defined by `R(y, ω) = (y, ψ_{π_y} ω)` for `y ∈ B` and `R(y, ω) = (y, ω)` for `y ∉ B`. -/
noncomputable def conjMap (B : Set Circle) (hB : MeasurableSet B) {g : Circle → ℤ}
    (hg : Measurable g) (α : Circle) (h₁ h₂ : ℕ → ℤ) (F : Set ℕ) (M : ℕ) :
    PhaseSpace ≃ᵐ PhaseSpace :=
  (fiberFlipEquiv B hB hg α h₁ F M).trans
    ((fiberPermEquiv B hB hg α h₁ M).trans (fiberPermEquiv B hB hg α h₂ M).symm)

lemma conjMap_apply (B : Set Circle) (hB : MeasurableSet B) {g : Circle → ℤ} (hg : Measurable g)
    (α : Circle) (h₁ h₂ : ℕ → ℤ) (F : Set ℕ) (M : ℕ) (p : PhaseSpace) :
    conjMap B hB hg α h₁ h₂ F M p = (p.1, psiPerm B g α h₁ h₂ F M p.1 p.2) :=
  Prod.ext rfl (funext fun _ ↦ rfl)

lemma conjMap_symm_apply (B : Set Circle) (hB : MeasurableSet B) {g : Circle → ℤ}
    (hg : Measurable g) (α : Circle) (h₁ h₂ : ℕ → ℤ) (F : Set ℕ) (M : ℕ) (p : PhaseSpace) :
    (conjMap B hB hg α h₁ h₂ F M).symm p =
      (p.1, (psiPerm B g α h₁ h₂ F M p.1).symm p.2) :=
  Prod.ext rfl (funext fun _ ↦ rfl)

lemma conjMap_apply_of_notMem (B : Set Circle) (hB : MeasurableSet B) {g : Circle → ℤ}
    (hg : Measurable g) (α : Circle) (h₁ h₂ : ℕ → ℤ) (F : Set ℕ) (M : ℕ)
    {y : Circle} (hy : y ∉ B) (ω : ShiftSpace) :
    conjMap B hB hg α h₁ h₂ F M (y, ω) = (y, ω) := by
  rw [conjMap_apply, psiPerm_of_notMem hy]; rfl

lemma conjMap_symm_apply_of_notMem (B : Set Circle) (hB : MeasurableSet B) {g : Circle → ℤ}
    (hg : Measurable g) (α : Circle) (h₁ h₂ : ℕ → ℤ) (F : Set ℕ) (M : ℕ)
    {y : Circle} (hy : y ∉ B) (ω : ShiftSpace) :
    (conjMap B hB hg α h₁ h₂ F M).symm (y, ω) = (y, ω) := by
  rw [conjMap_symm_apply, psiPerm_of_notMem hy]; rfl

/-- **Lemma 2.7 (measure preservation)**: `R = R₂⁻¹ ∘ R₁ ∘ R₃` preserves `phaseMeas`. -/
theorem measurePreserving_conjMap (B : Set Circle) (hB : MeasurableSet B) {g : Circle → ℤ}
    (hg : Measurable g) (α : Circle) (h₁ h₂ : ℕ → ℤ) (F : Set ℕ) (M : ℕ) :
    MeasurePreserving (conjMap B hB hg α h₁ h₂ F M) phaseMeas phaseMeas := by
  have hR₁ : MeasurePreserving (fiberPermEquiv B hB hg α h₁ M) phaseMeas phaseMeas :=
    measurePreserving_fiberMap (fun y ↦ coordPermEquiv (branchPerm B g α h₁ M y))
      (fiberPermEquiv B hB hg α h₁ M).measurable
      (fun y ↦ measurePreserving_coordPermEquiv _)
  have hR₂ : MeasurePreserving (fiberPermEquiv B hB hg α h₂ M) phaseMeas phaseMeas :=
    measurePreserving_fiberMap (fun y ↦ coordPermEquiv (branchPerm B g α h₂ M y))
      (fiberPermEquiv B hB hg α h₂ M).measurable
      (fun y ↦ measurePreserving_coordPermEquiv _)
  have hR₃ : MeasurePreserving (fiberFlipEquiv B hB hg α h₁ F M) phaseMeas phaseMeas :=
    measurePreserving_fiberMap (fun y ↦ coordFlipEquiv (flipSet B g α h₁ F M y))
      (fiberFlipEquiv B hB hg α h₁ F M).measurable
      (fun y ↦ measurePreserving_coordFlipEquiv _)
  exact hR₃.trans (hR₁.trans hR₂.symm)

/-- Perturbed skew-product automorphism `S = R⁻¹ ∘ T ∘ R : PhaseSpace ≃ᵐ PhaseSpace`. -/
noncomputable def perturbedSkewMap (B : Set Circle) (hB : MeasurableSet B) {g : Circle → ℤ}
    (hg : Measurable g) (α : Circle) (h₁ h₂ : ℕ → ℤ) (F : Set ℕ) (M : ℕ) :
    PhaseSpace ≃ᵐ PhaseSpace :=
  (conjMap B hB hg α h₁ h₂ F M).trans
    ((skewMap α hg).trans (conjMap B hB hg α h₁ h₂ F M).symm)

lemma perturbedSkewMap_def (B : Set Circle) (hB : MeasurableSet B) {g : Circle → ℤ}
    (hg : Measurable g) (α : Circle) (h₁ h₂ : ℕ → ℤ) (F : Set ℕ) (M : ℕ) :
    (perturbedSkewMap B hB hg α h₁ h₂ F M : PhaseSpace → PhaseSpace) =
      (conjMap B hB hg α h₁ h₂ F M).symm ∘ skewMap α hg ∘ conjMap B hB hg α h₁ h₂ F M := rfl

lemma perturbedSkewMap_apply (B : Set Circle) (hB : MeasurableSet B) {g : Circle → ℤ}
    (hg : Measurable g) (α : Circle) (h₁ h₂ : ℕ → ℤ) (F : Set ℕ) (M : ℕ) (p : PhaseSpace) :
    perturbedSkewMap B hB hg α h₁ h₂ F M p =
      (conjMap B hB hg α h₁ h₂ F M).symm (skewMap α hg (conjMap B hB hg α h₁ h₂ F M p)) := rfl

lemma semiconj_conjMap_perturbedSkewMap (B : Set Circle) (hB : MeasurableSet B) {g : Circle → ℤ}
    (hg : Measurable g) (α : Circle) (h₁ h₂ : ℕ → ℤ) (F : Set ℕ) (M : ℕ) :
    Function.Semiconj (conjMap B hB hg α h₁ h₂ F M)
      (perturbedSkewMap B hB hg α h₁ h₂ F M) (skewMap α hg) := fun _ ↦
  (conjMap B hB hg α h₁ h₂ F M).apply_symm_apply _

/-- Equation `\eqref{b2}`: explicit formula for forward iterates `S^n(y, ω) = (R⁻¹ ∘ T^n ∘ R)(y, ω)`
splitting on whether `y + n • α ∈ B` or `y + n • α ∉ B`. -/
theorem perturbedSkewMap_iterate_apply (B : Set Circle) (hB : MeasurableSet B) {g : Circle → ℤ}
    (hg : Measurable g) (α : Circle) (h₁ h₂ : ℕ → ℤ) (F : Set ℕ) (M : ℕ) (n : ℕ)
    (y : Circle) (ω : ShiftSpace) :
    ((perturbedSkewMap B hB hg α h₁ h₂ F M)^[n]) (y, ω) =
      by
        classical
        exact if y + n • α ∈ B then
          (y + n • α,
            (psiPerm B g α h₁ h₂ F M (y + n • α)).symm
              (shiftPow (birkhoffSum (· + α) g n y) (psiPerm B g α h₁ h₂ F M y ω)))
        else
          (y + n • α,
            shiftPow (birkhoffSum (· + α) g n y) (psiPerm B g α h₁ h₂ F M y ω)) := by
  classical
  have hsem : Function.Semiconj (conjMap B hB hg α h₁ h₂ F M).symm
      (skewMap α hg) (perturbedSkewMap B hB hg α h₁ h₂ F M) := fun x ↦ by
    simp [perturbedSkewMap_apply]
  have hiter : ((perturbedSkewMap B hB hg α h₁ h₂ F M)^[n]) (y, ω) =
      (conjMap B hB hg α h₁ h₂ F M).symm
        (((skewMap α hg)^[n]) (conjMap B hB hg α h₁ h₂ F M (y, ω))) :=
    (congrArg ((perturbedSkewMap B hB hg α h₁ h₂ F M)^[n])
      ((conjMap B hB hg α h₁ h₂ F M).symm_apply_apply (y, ω))).symm.trans
      (hsem.iterate_right n (conjMap B hB hg α h₁ h₂ F M (y, ω))).symm
  rw [hiter, conjMap_apply, skewMap_iterate_apply, conjMap_symm_apply]
  split_ifs with hyB
  · rfl
  · rw [psiPerm_of_notMem hyB]; rfl

/-- `S = R⁻¹ ∘ T ∘ R` preserves `phaseMeas`. -/
theorem measurePreserving_perturbedSkewMap (B : Set Circle) (hB : MeasurableSet B)
    {g : Circle → ℤ} (hg : Measurable g) (α : Circle) (h₁ h₂ : ℕ → ℤ) (F : Set ℕ) (M : ℕ) :
    MeasurePreserving (perturbedSkewMap B hB hg α h₁ h₂ F M) phaseMeas phaseMeas :=
  (measurePreserving_conjMap B hB hg α h₁ h₂ F M).trans
    ((measurePreserving_skewMap α hg).trans
      (measurePreserving_conjMap B hB hg α h₁ h₂ F M).symm)

/-- **Lemma 2.7**: since `S = R⁻¹ ∘ T ∘ R` is measure-theoretically conjugate to
`T = skewMap α hg`, if `(X, μ, T)` is ergodic with zero Kolmogorov–Sinai entropy, then
`(X, μ, S)` is also ergodic with zero Kolmogorov–Sinai entropy. -/
theorem perturbedSkewMap_ergodic_and_entropy_zero (B : Set Circle) (hB : MeasurableSet B)
    {g : Circle → ℤ} (hg : Measurable g) (α : Circle) (h₁ h₂ : ℕ → ℤ) (F : Set ℕ) (M : ℕ)
    (herg : Ergodic (skewMap α hg) phaseMeas)
    (hent : MeasureTheory.kolmogorovSinaiEntropy (skewMap α hg) phaseMeas = 0) :
    Ergodic (perturbedSkewMap B hB hg α h₁ h₂ F M) phaseMeas ∧
      MeasureTheory.kolmogorovSinaiEntropy
        (perturbedSkewMap B hB hg α h₁ h₂ F M) phaseMeas = 0 := by
  have hR := measurePreserving_conjMap B hB hg α h₁ h₂ F M
  have hS := measurePreserving_perturbedSkewMap B hB hg α h₁ h₂ F M
  have hT := measurePreserving_skewMap α hg
  refine ⟨?_, ?_⟩
  · exact (hR.symm.ergodic_conjugate_iff).mpr herg
  · rw [hS.kolmogorovSinaiEntropy_congr_equiv hT hR
      (semiconj_conjMap_perturbedSkewMap B hB hg α h₁ h₂ F M), hent]

end ConjugacyAndPerturbedSystem

end Papers.arxiv_2301_12409
