module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon R. Blackburn, Tuvi Etzion,
   "Permutations that Separate Close Elements, and Rectangle Packings in the Torus",
   arXiv:2306.03685, https://arxiv.org/abs/2306.03685, DOI: https://doi.org/10.37236/12711.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_03685.Construction
public import Papers.arxiv_2306_03685.StructureThreads

import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic

/-!
# Jumpers: Definition, Existence, and Coprimality (`lem:coprime`)

This module formalizes the `(s, k, n)`-jumper definition, counterexamples, existence
constructions, and coprimality lemma (`lem:coprime`) from Section 4 (`sec:morestructure`) of
`arXiv:2306.03685` (Blackburn and Etzion, "Permutations that Separate Close Elements, and
Rectangle Packings in the Torus"), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2306_03685.IsJumper`, `Papers.arxiv_2306_03685.jumperSet`: definition and
  characterization of `(s, k, n)`-jumpers `((a_i), (b_i))` with the repaired index range
  `0 ≤ ℓ < d_k` in Condition 3.
- `Papers.arxiv_2306_03685.counterexample_jumper_literal_lt_ds`: Case 1 counterexample at
  `(n, s, k) = (216, 10, 21)` showing that the literal `0 ≤ ℓ < d_s` bound in `main.tex:476`
  admits sequences whose induced map fails injectivity and fails the repaired `0 ≤ ℓ < d_k` bound.
- `Papers.arxiv_2306_03685.jumper_examples_216`: verification of all four concrete
  `(10, 21, 216)`-jumpers from `main.tex:482`.
- `Papers.arxiv_2306_03685.exists_isJumper`,
  `Papers.arxiv_2306_03685.exists_isJumper_default`: explicit existence construction of
  `(s, k, n)`-jumpers whenever `d_s * d_k ∣ n`, `r < s`, and `r < k`.
- `Papers.arxiv_2306_03685.lemma_coprime`, `Papers.arxiv_2306_03685.lemma_coprime_int`:
  coprimality `gcd(n / (d_s * d_k), σ_b / (d_s * d_k)) = 1` (`lem:coprime`).

## Source correspondence

- `main.tex` (`sec:morestructure`, lines 464–605).

## Formalization Notes

- In `main.tex:476` (Condition 3 of an `(s, k, n)`-jumper), the source writes
  "The `d_k` partial sums `∑_{i=0}^{ℓ-1} b_i` where `0 ≤ ℓ < d_s` are distinct modulo `d_k`".
  When `d_s < d_k`, `0 ≤ ℓ < d_s` gives only `d_s` partial sums and fails to ensure injectivity
  of the induced map in `main.tex:575` (`counterexample_jumper_literal_lt_ds` at
  `(n, s, k) = (216, 10, 21)`). The sharp repaired condition requires `0 ≤ ℓ < d_k`.
-/

public section

namespace Papers.arxiv_2306_03685

/-! ### Definition of `(s, k, n)`-Jumpers (`main.tex:472-480`) -/

/-- An `(s, k, n)`-jumper is a pair `(a, b)` of bi-infinite integer sequences of periods dividing
`d_s = gcd(n, s)` and `d_k = gcd(n, k)` satisfying `1 ≤ a_t < s`, `1 ≤ b_t < k`,
distinct prefix sums `∑_{t < ℓ} b_t` modulo `d_k` for `0 ≤ ℓ < d_k` with `d_s * d_k ∣ σ_b`,
distinct prefix sums `∑_{t < m} a_t` modulo `d_s` for `0 ≤ m < d_s` with `d_s * d_k ∣ σ_a`,
and `σ_a * σ_b = d_s * d_k * (n - s * k)`. -/
@[expose] def IsJumper (n s k : ℕ) (a b : ℤ → ℤ) : Prop :=
  let r := n - s * k
  let d_s := Nat.gcd n s
  let d_k := Nat.gcd n k
  let σ_a := ∑ t ∈ Finset.range d_s, a (t : ℤ)
  let σ_b := ∑ t ∈ Finset.range d_k, b (t : ℤ)
  ((∀ t : ℤ, a (t + (d_s : ℤ)) = a t) ∧ (∀ t : ℤ, b (t + (d_k : ℤ)) = b t)) ∧
  ((∀ t : ℤ, 1 ≤ a t ∧ a t < (s : ℤ)) ∧ (∀ t : ℤ, 1 ≤ b t ∧ b t < (k : ℤ))) ∧
  ((∀ ℓ₁ < d_k, ∀ ℓ₂ < d_k,
      ((∑ t ∈ Finset.range ℓ₁, b (t : ℤ)) : ZMod d_k) =
        ((∑ t ∈ Finset.range ℓ₂, b (t : ℤ)) : ZMod d_k) → ℓ₁ = ℓ₂) ∧
    ((d_s * d_k : ℤ) ∣ σ_b)) ∧
  ((∀ m₁ < d_s, ∀ m₂ < d_s,
      ((∑ t ∈ Finset.range m₁, a (t : ℤ)) : ZMod d_s) =
        ((∑ t ∈ Finset.range m₂, a (t : ℤ)) : ZMod d_s) → m₁ = m₂) ∧
    ((d_s * d_k : ℤ) ∣ σ_a)) ∧
  σ_a * σ_b = (d_s * d_k * r : ℤ)

/-- Definitional unfolding of `IsJumper`. -/
theorem isJumper_def (n s k : ℕ) (a b : ℤ → ℤ) :
    IsJumper n s k a b =
      (let r := n - s * k
       let d_s := Nat.gcd n s
       let d_k := Nat.gcd n k
       let σ_a := ∑ t ∈ Finset.range d_s, a (t : ℤ)
       let σ_b := ∑ t ∈ Finset.range d_k, b (t : ℤ)
       ((∀ t : ℤ, a (t + (d_s : ℤ)) = a t) ∧ (∀ t : ℤ, b (t + (d_k : ℤ)) = b t)) ∧
       ((∀ t : ℤ, 1 ≤ a t ∧ a t < (s : ℤ)) ∧ (∀ t : ℤ, 1 ≤ b t ∧ b t < (k : ℤ))) ∧
       ((∀ ℓ₁ < d_k, ∀ ℓ₂ < d_k,
           ((∑ t ∈ Finset.range ℓ₁, b (t : ℤ)) : ZMod d_k) =
             ((∑ t ∈ Finset.range ℓ₂, b (t : ℤ)) : ZMod d_k) → ℓ₁ = ℓ₂) ∧
         ((d_s * d_k : ℤ) ∣ σ_b)) ∧
       ((∀ m₁ < d_s, ∀ m₂ < d_s,
           ((∑ t ∈ Finset.range m₁, a (t : ℤ)) : ZMod d_s) =
             ((∑ t ∈ Finset.range m₂, a (t : ℤ)) : ZMod d_s) → m₁ = m₂) ∧
         ((d_s * d_k : ℤ) ∣ σ_a)) ∧
       σ_a * σ_b = (d_s * d_k * r : ℤ)) := rfl

/-- Characterization of `IsJumper`. -/
@[simp, grind =]
theorem isJumper_iff (n s k : ℕ) (a b : ℤ → ℤ) :
    IsJumper n s k a b ↔
      ((∀ t : ℤ, a (t + (Nat.gcd n s : ℤ)) = a t) ∧
       (∀ t : ℤ, b (t + (Nat.gcd n k : ℤ)) = b t)) ∧
      ((∀ t : ℤ, 1 ≤ a t ∧ a t < (s : ℤ)) ∧ (∀ t : ℤ, 1 ≤ b t ∧ b t < (k : ℤ))) ∧
      ((∀ ℓ₁ < Nat.gcd n k, ∀ ℓ₂ < Nat.gcd n k,
          ((∑ t ∈ Finset.range ℓ₁, b (t : ℤ)) : ZMod (Nat.gcd n k)) =
            ((∑ t ∈ Finset.range ℓ₂, b (t : ℤ)) : ZMod (Nat.gcd n k)) → ℓ₁ = ℓ₂) ∧
        ((Nat.gcd n s * Nat.gcd n k : ℤ) ∣ ∑ t ∈ Finset.range (Nat.gcd n k), b (t : ℤ))) ∧
      ((∀ m₁ < Nat.gcd n s, ∀ m₂ < Nat.gcd n s,
          ((∑ t ∈ Finset.range m₁, a (t : ℤ)) : ZMod (Nat.gcd n s)) =
            ((∑ t ∈ Finset.range m₂, a (t : ℤ)) : ZMod (Nat.gcd n s)) → m₁ = m₂) ∧
        ((Nat.gcd n s * Nat.gcd n k : ℤ) ∣ ∑ t ∈ Finset.range (Nat.gcd n s), a (t : ℤ))) ∧
      (∑ t ∈ Finset.range (Nat.gcd n s), a (t : ℤ)) *
          (∑ t ∈ Finset.range (Nat.gcd n k), b (t : ℤ)) =
        (Nat.gcd n s * Nat.gcd n k * ((n - s * k : ℕ) : ℤ)) := Iff.rfl

/-- The set `J(s, k, n)` of `(s, k, n)`-jumpers (`main.tex:480`). -/
@[expose] def jumperSet (s k n : ℕ) : Set ((ℤ → ℤ) × (ℤ → ℤ)) :=
  {ab | IsJumper n s k ab.1 ab.2}

/-- Definitional unfolding of `jumperSet`. -/
theorem jumperSet_def (s k n : ℕ) :
    jumperSet s k n = {ab | IsJumper n s k ab.1 ab.2} := rfl

/-- Membership characterization for `jumperSet`. -/
@[simp, grind =]
theorem mem_jumperSet_iff (s k n : ℕ) (ab : (ℤ → ℤ) × (ℤ → ℤ)) :
    ab ∈ jumperSet s k n ↔ IsJumper n s k ab.1 ab.2 := Iff.rfl

private theorem periodic_range_forall {f : ℤ → ℤ} {d : ℕ} (hd : 0 < d)
    (hper : ∀ t : ℤ, f (t + (d : ℤ)) = f t) {P : ℤ → Prop}
    (hP : ∀ t ∈ Finset.range d, P (f (t : ℤ))) : ∀ t : ℤ, P (f t) := by
  intro t
  have hmod_nonneg : 0 ≤ t % (d : ℤ) := Int.emod_nonneg t (by omega)
  have hmod_lt : t % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos t (by omega)
  have hnat : (t % (d : ℤ)).toNat ∈ Finset.range d := by
    rw [Finset.mem_range]
    omega
  have h1 := hP _ hnat
  rw [Int.toNat_of_nonneg hmod_nonneg] at h1
  have hper_eq : ∀ q : ℤ, f (q * (d : ℤ) + t % (d : ℤ)) = f (t % (d : ℤ)) := by
    intro q
    induction q using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [show (k + 1) * (d : ℤ) + t % (d : ℤ) = (k * (d : ℤ) + t % (d : ℤ)) + (d : ℤ) by ring,
        hper, ih]
    | pred k ih =>
      have hs := hper ((-(k : ℤ) - 1) * (d : ℤ) + t % (d : ℤ))
      rw [show (-(k : ℤ) - 1) * (d : ℤ) + t % (d : ℤ) + (d : ℤ) =
        -(k : ℤ) * (d : ℤ) + t % (d : ℤ) by ring, ih] at hs
      exact hs.symm
  have hdiv : (t / (d : ℤ)) * (d : ℤ) + t % (d : ℤ) = t := by
    linarith [Int.mul_ediv_add_emod t (d : ℤ)]
  have h2 := hper_eq (t / (d : ℤ))
  rw [hdiv] at h2
  rw [h2]
  exact h1

/-! ### Case 1 Counterexample and Concrete `(10, 21, 216)`-Jumpers (`main.tex:476,482`) -/

/-- Case 1 counterexample (`main.tex:476`): for `(n, s, k) = (216, 10, 21)` (`d_s = 2`,
`d_k = 3`, `r = 6`), the constant sequence `a_t = 3` and period-3 sequence `b_t = (t mod 3) + 1`
satisfy Conditions 1, 2, 4, 5 and the literal `0 ≤ ℓ < d_s` prefix-sum distinctness in
Condition 3, yet fail the true `0 ≤ ℓ < d_k` prefix-sum distinctness (`0 ≡ 3 (mod 3)` at
`ℓ = 0, 2`) and fail injectivity of the induced map `(α, ℓ, m) ↦ m * k - ∑_{i < ℓ} b_i - α * σ_b`
on `ZMod 216`. -/
theorem counterexample_jumper_literal_lt_ds :
    let n := 216
    let s := 10
    let k := 21
    let r := n - s * k
    let d_s := Nat.gcd n s
    let d_k := Nat.gcd n k
    let a : ℤ → ℤ := fun _ ↦ 3
    let b : ℤ → ℤ := fun t ↦ t % 3 + 1
    let σ_a := ∑ t ∈ Finset.range d_s, a (t : ℤ)
    let σ_b := ∑ t ∈ Finset.range d_k, b (t : ℤ)
    d_s = 2 ∧ d_k = 3 ∧
    ((∀ t : ℤ, a (t + (d_s : ℤ)) = a t) ∧ (∀ t : ℤ, b (t + (d_k : ℤ)) = b t)) ∧
    ((∀ t : ℤ, 1 ≤ a t ∧ a t < (s : ℤ)) ∧ (∀ t : ℤ, 1 ≤ b t ∧ b t < (k : ℤ))) ∧
    ((∀ ℓ₁ < d_s, ∀ ℓ₂ < d_s,
        ((∑ t ∈ Finset.range ℓ₁, b (t : ℤ)) : ZMod d_k) =
          ((∑ t ∈ Finset.range ℓ₂, b (t : ℤ)) : ZMod d_k) → ℓ₁ = ℓ₂) ∧
      ((d_s * d_k : ℤ) ∣ σ_b)) ∧
    ((∀ m₁ < d_s, ∀ m₂ < d_s,
        ((∑ t ∈ Finset.range m₁, a (t : ℤ)) : ZMod d_s) =
          ((∑ t ∈ Finset.range m₂, a (t : ℤ)) : ZMod d_s) → m₁ = m₂) ∧
      ((d_s * d_k : ℤ) ∣ σ_a)) ∧
    σ_a * σ_b = (d_s * d_k * r : ℤ) ∧
    ¬ IsJumper n s k a b ∧
    ¬ Function.Injective
        (fun p : Fin (n / (d_s * d_k)) × Fin d_k × Fin d_s ↦
          (((p.2.2.val : ℤ) * (k : ℤ) - ∑ i ∈ Finset.range p.2.1.val, b (i : ℤ) -
            (p.1.val : ℤ) * σ_b : ℤ) : ZMod n)) := by
  intro n s k r d_s d_k a b σ_a σ_b
  have hds : d_s = 2 := by decide
  have hdk : d_k = 3 := by decide
  refine ⟨hds, hdk, ⟨fun _ ↦ rfl, fun t ↦ by dsimp only [b]; rw [hdk]; omega⟩,
    ⟨fun _ ↦ by dsimp only [a]; omega, fun t ↦ by dsimp only [b]; omega⟩, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · intro hJ
    rw [isJumper_iff] at hJ
    have h02 : (0 : ℕ) = 2 := hJ.2.2.1.1 0 (by decide) 2 (by decide) (by decide)
    exact absurd h02 (by decide)
  · intro hinj
    let p₁ : Fin (n / (d_s * d_k)) × Fin d_k × Fin d_s :=
      (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩)
    let p₂ : Fin (n / (d_s * d_k)) × Fin d_k × Fin d_s :=
      (⟨4, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩)
    have hp : p₁ = p₂ := hinj (by decide)
    have hfst : (0 : ℕ) = 4 := congrArg (fun p ↦ p.1.val) hp
    exact absurd hfst (by decide)

theorem isJumper_of_range {n s k : ℕ} (hd_s : 0 < Nat.gcd n s) (hd_k : 0 < Nat.gcd n k)
    {a b : ℤ → ℤ}
    (hper_a : ∀ t : ℤ, a (t + (Nat.gcd n s : ℤ)) = a t)
    (hper_b : ∀ t : ℤ, b (t + (Nat.gcd n k : ℤ)) = b t)
    (ha_rng : ∀ t ∈ Finset.range (Nat.gcd n s), 1 ≤ a (t : ℤ) ∧ a (t : ℤ) < (s : ℤ))
    (hb_rng : ∀ t ∈ Finset.range (Nat.gcd n k), 1 ≤ b (t : ℤ) ∧ b (t : ℤ) < (k : ℤ))
    (h3 : (∀ ℓ₁ < Nat.gcd n k, ∀ ℓ₂ < Nat.gcd n k,
        ((∑ t ∈ Finset.range ℓ₁, b (t : ℤ)) : ZMod (Nat.gcd n k)) =
          ((∑ t ∈ Finset.range ℓ₂, b (t : ℤ)) : ZMod (Nat.gcd n k)) → ℓ₁ = ℓ₂) ∧
      ((Nat.gcd n s * Nat.gcd n k : ℤ) ∣ ∑ t ∈ Finset.range (Nat.gcd n k), b (t : ℤ)))
    (h4 : (∀ m₁ < Nat.gcd n s, ∀ m₂ < Nat.gcd n s,
        ((∑ t ∈ Finset.range m₁, a (t : ℤ)) : ZMod (Nat.gcd n s)) =
          ((∑ t ∈ Finset.range m₂, a (t : ℤ)) : ZMod (Nat.gcd n s)) → m₁ = m₂) ∧
      ((Nat.gcd n s * Nat.gcd n k : ℤ) ∣ ∑ t ∈ Finset.range (Nat.gcd n s), a (t : ℤ)))
    (h5 : (∑ t ∈ Finset.range (Nat.gcd n s), a (t : ℤ)) *
        (∑ t ∈ Finset.range (Nat.gcd n k), b (t : ℤ)) =
      (Nat.gcd n s * Nat.gcd n k * ((n - s * k : ℕ) : ℤ))) :
    IsJumper n s k a b :=
  (isJumper_iff n s k a b).mpr
    ⟨⟨hper_a, hper_b⟩,
     ⟨periodic_range_forall (P := fun x ↦ 1 ≤ x ∧ x < (s : ℤ)) hd_s hper_a ha_rng,
      periodic_range_forall (P := fun x ↦ 1 ≤ x ∧ x < (k : ℤ)) hd_k hper_b hb_rng⟩,
     h3, h4, h5⟩

/-- Concrete `(10, 21, 216)`-jumper examples (`main.tex:482`): all four pairs `(c, d)` with
`c ∈ {a, a'}` (`a = (1, 5, ...)`, `a' = (3, 3, ...)`) and `d ∈ {b, b'}` (`b = (1, 1, 4, ...)`,
`b' = (1, 4, 1, ...)`) satisfy `IsJumper 216 10 21 c d`. -/
theorem jumper_examples_216 :
    let a : ℤ → ℤ := fun t ↦ if t % 2 = 0 then 1 else 5
    let a' : ℤ → ℤ := fun _ ↦ 3
    let b : ℤ → ℤ := fun t ↦ if t % 3 = 2 then 4 else 1
    let b' : ℤ → ℤ := fun t ↦ if t % 3 = 1 then 4 else 1
    IsJumper 216 10 21 a b ∧ IsJumper 216 10 21 a b' ∧
      IsJumper 216 10 21 a' b ∧ IsJumper 216 10 21 a' b' := by
  intro a a' b b'
  have hpa : ∀ t : ℤ, a (t + (Nat.gcd 216 10 : ℤ)) = a t := fun t ↦ by
    dsimp only [a]; rw [show (Nat.gcd 216 10 : ℤ) = 2 by decide]; split_ifs <;> omega
  have hpa' : ∀ t : ℤ, a' (t + (Nat.gcd 216 10 : ℤ)) = a' t := fun _ ↦ rfl
  have hpb : ∀ t : ℤ, b (t + (Nat.gcd 216 21 : ℤ)) = b t := fun t ↦ by
    dsimp only [b]; rw [show (Nat.gcd 216 21 : ℤ) = 3 by decide]; split_ifs <;> omega
  have hpb' : ∀ t : ℤ, b' (t + (Nat.gcd 216 21 : ℤ)) = b' t := fun t ↦ by
    dsimp only [b']; rw [show (Nat.gcd 216 21 : ℤ) = 3 by decide]; split_ifs <;> omega
  refine ⟨isJumper_of_range (by decide) (by decide) hpa hpb
      (by decide) (by decide) (by decide) (by decide) (by decide),
    isJumper_of_range (by decide) (by decide) hpa hpb'
      (by decide) (by decide) (by decide) (by decide) (by decide),
    isJumper_of_range (by decide) (by decide) hpa' hpb
      (by decide) (by decide) (by decide) (by decide) (by decide),
    isJumper_of_range (by decide) (by decide) hpa' hpb'
      (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-! ### Existence of `(s, k, n)`-Jumpers (`main.tex:484`) -/

/-- Canonical periodic sequence of period `d` with `f 0 = σ - (d - 1)` and
`f 1 = ... = f (d - 1) = 1`. -/
@[expose] def existenceJumperSeq (d σ : ℕ) (t : ℤ) : ℤ :=
  if t % (d : ℤ) = 0 then (σ : ℤ) - ((d - 1 : ℕ) : ℤ) else 1

private theorem existenceJumperSeq_periodic (d σ : ℕ) (t : ℤ) :
    existenceJumperSeq d σ (t + (d : ℤ)) = existenceJumperSeq d σ t := by
  simp [existenceJumperSeq]

private theorem sum_range_existenceJumperSeq_lt {d σ m : ℕ} (hm : m < d) :
    ∑ t ∈ Finset.range m, existenceJumperSeq d σ (t : ℤ) =
      if m = 0 then 0 else (σ : ℤ) - (d : ℤ) + (m : ℤ) := by
  cases m with
  | zero => simp
  | succ m' =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    rw [Finset.sum_range_succ']
    have h0 : existenceJumperSeq d σ ((0 : ℕ) : ℤ) = (σ : ℤ) - ((d - 1 : ℕ) : ℤ) := by
      simp [existenceJumperSeq]
    have hrest : ∀ t ∈ Finset.range m', existenceJumperSeq d σ ((t + 1 : ℕ) : ℤ) = 1 := by
      intro t ht
      rw [Finset.mem_range] at ht
      have hpos : 0 < ((t + 1 : ℕ) : ℤ) := by omega
      have hlt : ((t + 1 : ℕ) : ℤ) < (d : ℤ) := by omega
      rw [existenceJumperSeq, Int.emod_eq_of_lt (le_of_lt hpos) hlt]
      exact ite_eq_right_iff.mpr fun h ↦ by omega
    rw [Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, h0]
    have hd1 : 1 ≤ d := by omega
    rw [Nat.cast_sub hd1]
    push_cast
    ring

private theorem sum_range_existenceJumperSeq_full {d σ : ℕ} (hd : 0 < d) :
    ∑ t ∈ Finset.range d, existenceJumperSeq d σ (t : ℤ) = (σ : ℤ) := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [Finset.sum_range_succ']
  have h0 : existenceJumperSeq (d' + 1) σ ((0 : ℕ) : ℤ) = (σ : ℤ) - (d' : ℤ) := by
    simp [existenceJumperSeq]
  have hrest : ∀ t ∈ Finset.range d', existenceJumperSeq (d' + 1) σ ((t + 1 : ℕ) : ℤ) = 1 := by
    intro t ht
    rw [Finset.mem_range] at ht
    have hpos : 0 < ((t + 1 : ℕ) : ℤ) := by omega
    have hlt : ((t + 1 : ℕ) : ℤ) < ((d' + 1 : ℕ) : ℤ) := by omega
    rw [existenceJumperSeq, Int.emod_eq_of_lt (le_of_lt hpos) hlt]
    exact ite_eq_right_iff.mpr fun h ↦ by omega
  rw [Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, h0]
  ring

private theorem existenceJumperSeq_bounds {d σ u : ℕ} (hd : 0 < d) (hdσ : d ≤ σ) (hσu : σ < u) :
    ∀ t : ℤ, 1 ≤ existenceJumperSeq d σ t ∧ existenceJumperSeq d σ t < (u : ℤ) := by
  intro t
  dsimp only [existenceJumperSeq]
  split_ifs
  · have hd1 : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by
      rw [Nat.cast_sub hd, Nat.cast_one]
    omega
  · omega

private theorem existenceJumperSeq_prefix_inj {d σ : ℕ} (hdσ : (d : ℤ) ∣ (σ : ℤ)) :
    ∀ m₁ < d, ∀ m₂ < d,
      ((∑ t ∈ Finset.range m₁, existenceJumperSeq d σ (t : ℤ)) : ZMod d) =
        ((∑ t ∈ Finset.range m₂, existenceJumperSeq d σ (t : ℤ)) : ZMod d) → m₁ = m₂ := by
  have hcast : ∀ m < d,
      ((∑ t ∈ Finset.range m, existenceJumperSeq d σ (t : ℤ)) : ZMod d) = (m : ZMod d) := by
    intro m hm
    rw [← Int.cast_sum, sum_range_existenceJumperSeq_lt hm]
    split_ifs with hm0
    · subst hm0; simp
    · have hσ0 : ((σ : ℤ) : ZMod d) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr hdσ
      simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast, hσ0, ZMod.natCast_self, sub_zero,
        zero_add]
  intro m₁ hm₁ m₂ hm₂ heq
  rw [hcast m₁ hm₁, hcast m₂ hm₂] at heq
  have hv := congrArg ZMod.val heq
  rwa [ZMod.val_natCast_of_lt hm₁, ZMod.val_natCast_of_lt hm₂] at hv

/-- Existence of `(s, k, n)`-jumpers (`main.tex:484`): for any factorization
`r / (d_s * d_k) = r_a * r_b` with `1 ≤ r_a` and `1 ≤ r_b`, the sequences with
`a_1 = ... = a_{d_s - 1} = 1`, `a_0 = d_s * d_k * r_a - (d_s - 1)` and
`b_1 = ... = b_{d_k - 1} = 1`, `b_0 = d_s * d_k * r_b - (d_k - 1)` form an `(s, k, n)`-jumper. -/
theorem exists_isJumper {n s k r r_a r_b : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    (hdvd : Nat.gcd n s * Nat.gcd n k ∣ n)
    (hra : 1 ≤ r_a) (hrb : 1 ≤ r_b)
    (hfac : r / (Nat.gcd n s * Nat.gcd n k) = r_a * r_b) :
    let d_s := Nat.gcd n s
    let d_k := Nat.gcd n k
    let a := existenceJumperSeq d_s (d_s * d_k * r_a)
    let b := existenceJumperSeq d_k (d_s * d_k * r_b)
    IsJumper n s k a b := by
  intro d_s d_k a b
  have hn_pos : 0 < n := by omega
  have hds_pos : 0 < d_s := Nat.gcd_pos_of_pos_left s hn_pos
  have hdk_pos : 0 < d_k := Nat.gcd_pos_of_pos_left k hn_pos
  have hdvd_sk : d_s * d_k ∣ s * k :=
    mul_dvd_mul (Nat.gcd_dvd_right n s) (Nat.gcd_dvd_right n k)
  have hdvd_r : d_s * d_k ∣ r := by
    have hr_eq : r = n - s * k := by omega
    rw [hr_eq]
    exact Nat.dvd_sub hdvd hdvd_sk
  have hq_mul : d_s * d_k * (r_a * r_b) = r := by
    rw [← hfac, Nat.mul_div_cancel' hdvd_r]
  have hσa_le : d_s * d_k * r_a ≤ r := by
    calc d_s * d_k * r_a = d_s * d_k * (r_a * 1) := by ring
      _ ≤ d_s * d_k * (r_a * r_b) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left r_a hrb)
      _ = r := hq_mul
  have hσb_le : d_s * d_k * r_b ≤ r := by
    calc d_s * d_k * r_b = d_s * d_k * (1 * r_b) := by ring
      _ ≤ d_s * d_k * (r_a * r_b) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right r_b hra)
      _ = r := hq_mul
  have hds_le_σa : d_s ≤ d_s * d_k * r_a := by
    calc d_s = d_s * (1 * 1) := by ring
      _ ≤ d_s * (d_k * r_a) := Nat.mul_le_mul_left d_s (Nat.mul_le_mul hdk_pos hra)
      _ = d_s * d_k * r_a := by ring
  have hdk_le_σb : d_k ≤ d_s * d_k * r_b := by
    calc d_k = 1 * d_k * 1 := by ring
      _ ≤ d_s * d_k * r_b := Nat.mul_le_mul (Nat.mul_le_mul_right d_k hds_pos) hrb
  have hsum_a : ∑ t ∈ Finset.range d_s, a (t : ℤ) = ((d_s * d_k * r_a : ℕ) : ℤ) :=
    sum_range_existenceJumperSeq_full hds_pos
  have hsum_b : ∑ t ∈ Finset.range d_k, b (t : ℤ) = ((d_s * d_k * r_b : ℕ) : ℤ) :=
    sum_range_existenceJumperSeq_full hdk_pos
  rw [isJumper_iff]
  have hr_eq : n - s * k = r := by omega
  refine ⟨⟨existenceJumperSeq_periodic d_s _, existenceJumperSeq_periodic d_k _⟩,
    ⟨existenceJumperSeq_bounds hds_pos hds_le_σa (lt_of_le_of_lt hσa_le hrs),
     existenceJumperSeq_bounds hdk_pos hdk_le_σb (lt_of_le_of_lt hσb_le hrk)⟩,
    ⟨existenceJumperSeq_prefix_inj ⟨((d_s * r_b : ℕ) : ℤ), by push_cast; ring⟩, ?_⟩,
    ⟨existenceJumperSeq_prefix_inj ⟨((d_k * r_a : ℕ) : ℤ), by push_cast; ring⟩, ?_⟩,
    ?_⟩
  · rw [hsum_b]
    exact ⟨(r_b : ℤ), by push_cast; ring⟩
  · rw [hsum_a]
    exact ⟨(r_a : ℤ), by push_cast; ring⟩
  · rw [hsum_a, hsum_b, hr_eq]
    have hmul : (d_s * d_k * r_a) * (d_s * d_k * r_b) = d_s * d_k * r := by
      calc (d_s * d_k * r_a) * (d_s * d_k * r_b)
          = d_s * d_k * (d_s * d_k * (r_a * r_b)) := by ring
        _ = d_s * d_k * r := by rw [hq_mul]
    exact_mod_cast hmul

/-- Existence of an `(s, k, n)`-jumper under the standing hypotheses (`main.tex:484`),
taking the trivial factorization `r / (d_s * d_k) = 1 * (r / (d_s * d_k))`. -/
theorem exists_isJumper_default {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    (hdvd : Nat.gcd n s * Nat.gcd n k ∣ n) :
    ∃ a b : ℤ → ℤ, IsJumper n s k a b := by
  have hn_pos : 0 < n := by omega
  have hds_pos : 0 < Nat.gcd n s := Nat.gcd_pos_of_pos_left s hn_pos
  have hdk_pos : 0 < Nat.gcd n k := Nat.gcd_pos_of_pos_left k hn_pos
  have hdvd_r : Nat.gcd n s * Nat.gcd n k ∣ r := by
    have hr_eq : r = n - s * k := by omega
    rw [hr_eq]
    exact Nat.dvd_sub hdvd (mul_dvd_mul (Nat.gcd_dvd_right n s) (Nat.gcd_dvd_right n k))
  have hq_pos : 1 ≤ r / (Nat.gcd n s * Nat.gcd n k) :=
    Nat.div_pos (Nat.le_of_dvd hr1 hdvd_r) (mul_pos hds_pos hdk_pos)
  exact ⟨_, _, exists_isJumper hn hr1 hrs hrk hdvd le_rfl hq_pos (one_mul _).symm⟩

/-! ### Coprimality Lemma `lem:coprime` (`main.tex:527-533`) -/

private theorem coprime_div_sub_of_dvd {n s k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (hs : s = (n - 1) / k) (hdvd : Nat.gcd n s * Nat.gcd n k ∣ n) :
    let d_s := Nat.gcd n s
    let d_k := Nat.gcd n k
    let r := n - s * k
    Nat.Coprime (n / (d_s * d_k)) (r / (d_s * d_k)) := by
  intro d_s d_k r
  have hn_pos : 0 < n := by omega
  have hds_pos : 0 < d_s := Nat.gcd_pos_of_pos_left s hn_pos
  have hdk_pos : 0 < d_k := Nat.gcd_pos_of_pos_left k hn_pos
  have hdiv : k * s + (n - 1) % k = n - 1 := by rw [hs]; exact Nat.div_add_mod (n - 1) k
  rw [mul_comm] at hdiv
  have hnskr : n = s * k + r := by omega
  have hdvd_sk : d_s * d_k ∣ s * k :=
    mul_dvd_mul (Nat.gcd_dvd_right n s) (Nat.gcd_dvd_right n k)
  have hdvd_r : d_s * d_k ∣ r := by rw [show r = n - s * k from rfl]; exact Nat.dvd_sub hdvd hdvd_sk
  have hdecomp : n / (d_s * d_k) = (s / d_s) * (k / d_k) + r / (d_s * d_k) := by
    apply Nat.mul_left_cancel (mul_pos hds_pos hdk_pos)
    calc (d_s * d_k) * (n / (d_s * d_k))
        = n := Nat.mul_div_cancel' hdvd
      _ = s * k + r := hnskr
      _ = (d_s * (s / d_s)) * (d_k * (k / d_k)) + (d_s * d_k) * (r / (d_s * d_k)) := by
        rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right n s),
          Nat.mul_div_cancel' (Nat.gcd_dvd_right n k), Nat.mul_div_cancel' hdvd_r]
      _ = (d_s * d_k) * ((s / d_s) * (k / d_k) + r / (d_s * d_k)) := by ring
  refine Nat.coprime_of_dvd fun p hp hpn hpr ↦ ?_
  have hpsk : p ∣ (s / d_s) * (k / d_k) := (Nat.dvd_add_left hpr).mp (hdecomp ▸ hpn)
  have hp_nds : p ∣ n / d_s := by
    refine dvd_trans hpn ⟨d_k, ?_⟩
    apply Nat.mul_left_cancel hds_pos
    calc d_s * (n / d_s) = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n s)
      _ = (d_s * d_k) * (n / (d_s * d_k)) := (Nat.mul_div_cancel' hdvd).symm
      _ = d_s * (n / (d_s * d_k) * d_k) := by ring
  have hp_ndk : p ∣ n / d_k := by
    refine dvd_trans hpn ⟨d_s, ?_⟩
    apply Nat.mul_left_cancel hdk_pos
    calc d_k * (n / d_k) = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)
      _ = (d_s * d_k) * (n / (d_s * d_k)) := (Nat.mul_div_cancel' hdvd).symm
      _ = d_k * (n / (d_s * d_k) * d_s) := by ring
  rcases hp.dvd_mul.mp hpsk with hps | hpk
  · have h1 := Nat.dvd_gcd hp_nds hps
    rw [(Nat.coprime_div_gcd_div_gcd hds_pos).gcd_eq_one] at h1
    exact hp.not_dvd_one h1
  · have h1 := Nat.dvd_gcd hp_ndk hpk
    rw [(Nat.coprime_div_gcd_div_gcd hdk_pos).gcd_eq_one] at h1
    exact hp.not_dvd_one h1

/-- Lemma `lem:coprime` (`main.tex:527-533`): for any `(s, k, n)`-jumper `(a, b)` with
`s = (n - 1) / k` and `d_s * d_k ∣ n`, `n / (d_s * d_k)` is coprime to
`σ_b / (d_s * d_k)` where `σ_b = ∑ t ∈ Finset.range d_k, b t`. -/
theorem lemma_coprime {n s k : ℕ} (hkn : k < n) (hs : s = (n - 1) / k)
    (hdvd : Nat.gcd n s * Nat.gcd n k ∣ n) {a b : ℤ → ℤ} (hJ : IsJumper n s k a b) :
    let d_s := Nat.gcd n s
    let d_k := Nat.gcd n k
    Nat.Coprime (n / (d_s * d_k))
      ((∑ t ∈ Finset.range d_k, b (t : ℤ)).natAbs / (d_s * d_k)) := by
  intro d_s d_k
  have hn_pos : 0 < n := by omega
  have hds_pos : 0 < d_s := Nat.gcd_pos_of_pos_left s hn_pos
  have hdk_pos : 0 < d_k := Nat.gcd_pos_of_pos_left k hn_pos
  have hk_pos : 1 ≤ k := by
    have hk_gt : (1 : ℤ) < (k : ℤ) := by
      have hb0 := hJ.2.1.2 0
      omega
    omega
  obtain ⟨_, _, ⟨_, hdvd_b⟩, ⟨_, hdvd_a⟩, hmul⟩ := (isJumper_iff n s k a b).mp hJ
  set σ_a := ∑ t ∈ Finset.range d_s, a (t : ℤ)
  set σ_b := ∑ t ∈ Finset.range d_k, b (t : ℤ)
  have hσa_pos : 0 < σ_a := by
    have hsum : ∑ _t ∈ Finset.range d_s, (1 : ℤ) ≤ σ_a :=
      Finset.sum_le_sum fun t _ ↦ (hJ.2.1.1 (t : ℤ)).1
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum
    omega
  have hσb_pos : 0 < σ_b := by
    have hsum : ∑ _t ∈ Finset.range d_k, (1 : ℤ) ≤ σ_b :=
      Finset.sum_le_sum fun t _ ↦ (hJ.2.1.2 (t : ℤ)).1
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum
    omega
  obtain ⟨r_a, hra⟩ := hdvd_a
  obtain ⟨r_b, hrb⟩ := hdvd_b
  have hdsdk_pos : 0 < d_s * d_k := mul_pos hds_pos hdk_pos
  have hra_pos : 0 < r_a := by nlinarith
  have hrb_pos : 0 < r_b := by nlinarith
  have hmul_nat : σ_a.natAbs * σ_b.natAbs = d_s * d_k * (n - s * k) := by
    have hcast : ((σ_a.natAbs * σ_b.natAbs : ℕ) : ℤ) =
        ((d_s * d_k * (n - s * k) : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Int.natAbs_of_nonneg (le_of_lt hσa_pos),
        Int.natAbs_of_nonneg (le_of_lt hσb_pos)]
      simpa [Nat.cast_mul] using hmul
    exact Int.ofNat.inj hcast
  have hσa_eq : σ_a.natAbs = d_s * d_k * r_a.natAbs := by
    have hcast : ((σ_a.natAbs : ℕ) : ℤ) = ((d_s * d_k * r_a.natAbs : ℕ) : ℤ) := by
      rw [Int.natAbs_of_nonneg (le_of_lt hσa_pos), Nat.cast_mul, Nat.cast_mul,
        Int.natAbs_of_nonneg (le_of_lt hra_pos)]
      exact hra
    exact Int.ofNat.inj hcast
  have hσb_eq : σ_b.natAbs = d_s * d_k * r_b.natAbs := by
    have hcast : ((σ_b.natAbs : ℕ) : ℤ) = ((d_s * d_k * r_b.natAbs : ℕ) : ℤ) := by
      rw [Int.natAbs_of_nonneg (le_of_lt hσb_pos), Nat.cast_mul, Nat.cast_mul,
        Int.natAbs_of_nonneg (le_of_lt hrb_pos)]
      exact hrb
    exact Int.ofNat.inj hcast
  have hr_eq : (n - s * k) / (d_s * d_k) = r_a.natAbs * r_b.natAbs := by
    apply Nat.mul_left_cancel hdsdk_pos
    have hdvd_sk : d_s * d_k ∣ s * k :=
      mul_dvd_mul (Nat.gcd_dvd_right n s) (Nat.gcd_dvd_right n k)
    have hdvd_r : d_s * d_k ∣ n - s * k := Nat.dvd_sub hdvd hdvd_sk
    rw [Nat.mul_div_cancel' hdvd_r]
    apply Nat.mul_left_cancel hdsdk_pos
    calc (d_s * d_k) * (n - s * k)
        = σ_a.natAbs * σ_b.natAbs := hmul_nat.symm
      _ = (d_s * d_k * r_a.natAbs) * (d_s * d_k * r_b.natAbs) := by rw [hσa_eq, hσb_eq]
      _ = (d_s * d_k) * ((d_s * d_k) * (r_a.natAbs * r_b.natAbs)) := by ring
  have hdiv_b : σ_b.natAbs / (d_s * d_k) = r_b.natAbs := by
    rw [hσb_eq, Nat.mul_div_cancel_left _ hdsdk_pos]
  rw [hdiv_b]
  exact (coprime_div_sub_of_dvd hk_pos hkn hs hdvd).coprime_dvd_right
    ⟨r_a.natAbs, by rw [hr_eq, mul_comm]⟩

/-- Integer `Int.gcd` form of `lemma_coprime` (`main.tex:527-533`). -/
theorem lemma_coprime_int {n s k : ℕ} (hkn : k < n) (hs : s = (n - 1) / k)
    (hdvd : Nat.gcd n s * Nat.gcd n k ∣ n) {a b : ℤ → ℤ} (hJ : IsJumper n s k a b) :
    let d_s := Nat.gcd n s
    let d_k := Nat.gcd n k
    Int.gcd ((n / (d_s * d_k) : ℕ) : ℤ)
      ((∑ t ∈ Finset.range d_k, b (t : ℤ)) / ((d_s * d_k : ℕ) : ℤ)) = 1 := by
  intro d_s d_k
  have hn_pos : 0 < n := by omega
  have hdsdk_pos : 0 < d_s * d_k :=
    mul_pos (Nat.gcd_pos_of_pos_left s hn_pos) (Nat.gcd_pos_of_pos_left k hn_pos)
  set σ_b := ∑ t ∈ Finset.range d_k, b (t : ℤ)
  have hσb_nonneg : 0 ≤ σ_b := by
    have hsum : ∑ _t ∈ Finset.range d_k, (1 : ℤ) ≤ σ_b :=
      Finset.sum_le_sum fun t _ ↦ (hJ.2.1.2 (t : ℤ)).1
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum
    omega
  obtain ⟨r_b, hrb⟩ := hJ.2.2.1.2
  have hrb_nonneg : 0 ≤ r_b := by nlinarith
  have hdiv_eq : σ_b / ((d_s * d_k : ℕ) : ℤ) = r_b := by
    dsimp only [σ_b]
    rw [hrb, show (d_s : ℤ) * (d_k : ℤ) = ((d_s * d_k : ℕ) : ℤ) by push_cast; rfl]
    exact Int.mul_ediv_cancel_left r_b (Int.natCast_ne_zero.mpr hdsdk_pos.ne')
  have hnat_div : σ_b.natAbs / (d_s * d_k) = r_b.natAbs := by
    have h1 : σ_b.natAbs = d_s * d_k * r_b.natAbs := by
      have hcast : ((σ_b.natAbs : ℕ) : ℤ) = ((d_s * d_k * r_b.natAbs : ℕ) : ℤ) := by
        rw [Int.natAbs_of_nonneg hσb_nonneg, Nat.cast_mul, Nat.cast_mul,
          Int.natAbs_of_nonneg hrb_nonneg]
        exact hrb
      exact Int.ofNat.inj hcast
    rw [h1, Nat.mul_div_cancel_left _ hdsdk_pos]
  rw [hdiv_eq, Int.gcd_def, Int.natAbs_natCast, ← hnat_div]
  exact lemma_coprime hkn hs hdvd hJ

/-! ### Jumper Coordinate Decomposition, `jumperToPerm`, and Lattice Wraparound -/

theorem eq_of_dvd_sub_of_lt {x y m : ℕ} (hx : x < m) (hy : y < m)
    (hdvd : (m : ℤ) ∣ (x : ℤ) - (y : ℤ)) : x = y := by
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : q = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (m : ℤ) * q ≤ -(m : ℤ) := by nlinarith
      omega
    · have : (m : ℤ) ≤ (m : ℤ) * q := by nlinarith
      omega
  rcases hq0 with rfl
  omega

theorem coprime_div_gcd_left_of_dvd {n s k : ℕ} (hn_pos : 0 < n)
    (hdvd : Nat.gcd n s * Nat.gcd n k ∣ n) :
    Nat.Coprime (n / (Nat.gcd n s * Nat.gcd n k)) (s / Nat.gcd n s) := by
  set d_s := Nat.gcd n s
  set d_k := Nat.gcd n k
  have hds_pos : 0 < d_s := Nat.gcd_pos_of_pos_left s hn_pos
  have hdk_pos : 0 < d_k := Nat.gcd_pos_of_pos_left k hn_pos
  refine Nat.coprime_of_dvd fun p hp hpM hps ↦ ?_
  have hp_nds : p ∣ n / d_s := by
    refine dvd_trans hpM ⟨d_k, ?_⟩
    apply Nat.mul_left_cancel hds_pos
    calc d_s * (n / d_s) = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n s)
      _ = (d_s * d_k) * (n / (d_s * d_k)) := (Nat.mul_div_cancel' hdvd).symm
      _ = d_s * (n / (d_s * d_k) * d_k) := by ring
  have h1 := Nat.dvd_gcd hp_nds hps
  rw [(Nat.coprime_div_gcd_div_gcd hds_pos).gcd_eq_one] at h1
  exact hp.not_dvd_one h1


theorem gcd_pos_triple {n s k : ℕ} (hn_pos : 0 < n) (hdvd : Nat.gcd n s * Nat.gcd n k ∣ n) :
    0 < Nat.gcd n s ∧ 0 < Nat.gcd n k ∧ 0 < n / (Nat.gcd n s * Nat.gcd n k) :=
  let d_s := Nat.gcd n s
  let d_k := Nat.gcd n k
  have hds : 0 < d_s := Nat.gcd_pos_of_pos_left s hn_pos
  have hdk : 0 < d_k := Nat.gcd_pos_of_pos_left k hn_pos
  ⟨hds, hdk, Nat.div_pos (Nat.le_of_dvd hn_pos hdvd) (mul_pos hds hdk)⟩

end Papers.arxiv_2306_03685
