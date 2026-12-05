module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shrinit Singh, "$\gamma$-Chiral is same as
   Chiral", arXiv:2311.12899, https://arxiv.org/abs/2311.12899v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12899.Defs
public import Mathlib.Data.ZMod.Basic

/-!
# Concrete Achiral and Chiral Witnesses for Word and Group Chirality

This module constructs concrete benchmarks and non-vacuity witnesses for the chirality,
$\gamma$-chirality, and weak chirality notions formalized in `Papers.arxiv_2311_12899.Defs`
for Shrinit Singh's "$\gamma$-Chiral is same as Chiral" (`arXiv:2311.12899`):

* **Abelian and symmetric-word achirality**: every commutative group is achiral and (when finite)
  weakly achiral, witnessed concretely by `Multiplicative (ZMod 3)` (whose inversion
  anti-automorphism is nontrivial); moreover `1`, single-variable powers `a ^ n`, and the
  commutator word `FreeGroup.commutatorWord` are achiral across all groups.
* **Non-degenerate chiral and weakly chiral witness**: the 63-element non-abelian metabelian
  semidirect product `ChiralWitnessGroup` ($\mathbb{Z}_7 \rtimes \mathbb{Z}_9$, with action
  $a \mapsto 2^b a$) and the two-variable word `chiralWitnessWord` witness `IsChiralWord`,
  `IsChiralGroup`, `IsWeaklyChiralPair`, and `IsWeaklyChiralGroup`.
* **Non-inversion anti-automorphisms**: explicit anti-automorphisms `swapInvAntiAut` on
  `FreeGroup (Fin 2)` and `negFirstAntiAut` on `ChiralWitnessGroup` distinct from
  `MulAntiAut.inv`, together with direct $\gamma$-chirality and weak $\gamma$-chirality proofs
  for `negFirstAntiAut`.

## Main declarations

* **Abelian and word achirality**:
  `wordValues_eq_wordValues_inv_of_commGroup`, `not_isChiralGroup_of_commGroup`,
  `not_isWeaklyChiralPair_of_commGroup`, `not_isWeaklyChiralGroup_of_commGroup`,
  `exists_mulAntiAut_inv_ne_self_zmod3`, `not_isChiralGroup_multiplicative_zmod3`,
  `not_isWeaklyChiralGroup_multiplicative_zmod3`, `not_isChiralWord_one`,
  `not_isChiralWord_of_zpow`, `not_isChiralWord_commutatorWord`.
* **63-element chiral witness group and word**:
  `chiralScale`, `chiralScale_def`, `ChiralWitnessGroup`, `instGroupChiralWitnessGroup`,
  `instFintypeChiralWitnessGroup`, `card_chiralWitnessGroup`, `natCard_chiralWitnessGroup`,
  `exists_mul_ne_chiralWitnessGroup`, `chiralWitnessWord`, `chiralWitnessWord_def`,
  `evalWord_chiralWitnessWord`, `isChiralWord_chiralWitnessWord`,
  `isChiralGroup_chiralWitnessGroup`, `isWeaklyChiralPair_chiralWitnessWord`,
  `isWeaklyChiralGroup_chiralWitnessGroup`.
* **Non-inversion anti-automorphism witnesses**:
  `swapInvAntiAut`, `swapInvAntiAut_def`, `swapInvAntiAut_apply`, `swapInvAntiAut_ne_inv`,
  `negFirstAut`, `negFirstAut_apply`, `negFirstAntiAut`, `negFirstAntiAut_def`,
  `negFirstAntiAut_apply`, `negFirstAntiAut_ne_inv`, `isGammaChiralGroup_negFirstAntiAut`,
  `isWeaklyGammaChiralGroup_negFirstAntiAut`.

## Source correspondence

* `SS_Zerowork.tex`:
  - Abstract (line 73), Definition 1 (lines 87–92), and Weak chirality definition (lines 134–136):
    non-vacuity witnesses (`ChiralWitnessGroup`, `chiralWitnessWord`), abelian and symmetric-word
    achirality benchmarks, and non-inversion anti-automorphism witnesses (`swapInvAntiAut`,
    `negFirstAntiAut`).

All statements in this module are proved under standard Lean axioms.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_12899

/-! ### 1. Achirality Benchmarks: Abelian Groups and Symmetric Words -/

section AchiralBenchmarks

/-- In any commutative group `G`, inversion is a group automorphism and therefore preserves the
verbal image of every word `w : FreeGroup α`. -/
theorem wordValues_eq_wordValues_inv_of_commGroup (G : Type*) [CommGroup G]
    {α : Type*} (w : FreeGroup α) :
    Group.wordValues G w = Group.wordValues G w⁻¹ := by
  rw [wordValues_eq_wordValues_inv_iff_forall_inv_mem]
  intro x hx
  rw [Group.mem_wordValues_iff] at hx ⊢
  obtain ⟨g, rfl⟩ := hx
  refine ⟨fun a ↦ (g a)⁻¹, ?_⟩
  have h := FreeGroup.map_evalWord (MulEquiv.inv G).toMonoidHom w g
  simpa [Function.comp_def] using h.symm

/-- Every commutative group is achiral. -/
theorem not_isChiralGroup_of_commGroup (G : Type*) [CommGroup G] : ¬ IsChiralGroup G := by
  rw [isChiralGroup_iff_exists_wordValues_ne]
  rintro ⟨d, w, hne⟩
  exact hne (wordValues_eq_wordValues_inv_of_commGroup G w)

/-- In a finite commutative group `G`, every word `w : FreeGroup (Fin d)` yields a pair `(G, w)`
that is not weakly chiral. -/
theorem not_isWeaklyChiralPair_of_commGroup (G : Type*) [CommGroup G] [Finite G]
    {d : ℕ} (w : FreeGroup (Fin d)) : ¬ IsWeaklyChiralPair G w := by
  rw [isWeaklyChiralPair_iff_ncard]
  push Not
  intro y
  let invTuples : (Fin d → G) → (Fin d → G) := fun g i ↦ (g i)⁻¹
  have hinv : Function.Involutive invTuples := fun g ↦ by
    ext i
    exact inv_inv (g i)
  have heval (g : Fin d → G) :
      FreeGroup.evalWord w (invTuples g) = (FreeGroup.evalWord w g)⁻¹ := by
    have h := FreeGroup.map_evalWord (MulEquiv.inv G).toMonoidHom w g
    simpa [invTuples, Function.comp_def] using h.symm
  have himg : invTuples '' wordFiber w y = wordFiber w y⁻¹ := by
    ext g
    simp only [Set.mem_image, mem_wordFiber_iff]
    constructor
    · rintro ⟨g', hg', rfl⟩
      rw [heval, hg']
    · intro hg
      refine ⟨invTuples g, ?_, hinv g⟩
      rw [heval, hg, inv_inv]
  rw [← himg, Set.ncard_image_of_injective (wordFiber w y) hinv.injective]

/-- Every finite commutative group is not weakly chiral. -/
theorem not_isWeaklyChiralGroup_of_commGroup (G : Type*) [CommGroup G] [Finite G] :
    ¬ IsWeaklyChiralGroup G := by
  rw [isWeaklyChiralGroup_iff]
  rintro ⟨d, w, hw⟩
  exact not_isWeaklyChiralPair_of_commGroup G w hw

/-- The inversion anti-automorphism on `Multiplicative (ZMod 3)` is distinct from the identity. -/
theorem exists_mulAntiAut_inv_ne_self_zmod3 :
    ∃ x : Multiplicative (ZMod 3), MulAntiAut.inv (Multiplicative (ZMod 3)) x ≠ x := by
  refine ⟨Multiplicative.ofAdd (1 : ZMod 3), ?_⟩
  rw [MulAntiAut.inv_apply]
  intro h
  have h0 : (-1 : ZMod 3) = 1 := Multiplicative.ofAdd.injective h
  revert h0
  decide

/-- The nontrivial finite abelian group `Multiplicative (ZMod 3)` is achiral. -/
theorem not_isChiralGroup_multiplicative_zmod3 :
    ¬ IsChiralGroup (Multiplicative (ZMod 3)) :=
  not_isChiralGroup_of_commGroup (Multiplicative (ZMod 3))

/-- The nontrivial finite abelian group `Multiplicative (ZMod 3)` is not weakly chiral. -/
theorem not_isWeaklyChiralGroup_multiplicative_zmod3 :
    ¬ IsWeaklyChiralGroup (Multiplicative (ZMod 3)) :=
  not_isWeaklyChiralGroup_of_commGroup (Multiplicative (ZMod 3))

/-- The trivial word `1 : FreeGroup α` is achiral. -/
theorem not_isChiralWord_one {α : Type*} : ¬ IsChiralWord (1 : FreeGroup α) := by
  rw [isChiralWord_iff_exists_wordValues_ne, inv_one]
  rintro ⟨G, _, hne⟩
  exact hne rfl

/-- Every single-variable power word `FreeGroup.of a ^ n` is achiral. -/
theorem not_isChiralWord_of_zpow {α : Type*} (a : α) (n : ℤ) :
    ¬ IsChiralWord (FreeGroup.of a ^ n) := by
  rw [isChiralWord_iff]
  rintro ⟨G, _, hnot⟩
  apply hnot
  intro x hx
  rw [Group.mem_wordValues_iff] at hx ⊢
  obtain ⟨g, rfl⟩ := hx
  classical
  refine ⟨Function.update g a (g a)⁻¹, ?_⟩
  simp only [FreeGroup.evalWord_zpow, FreeGroup.evalWord_of, Function.update_self, inv_zpow]

/-- The commutator word `FreeGroup.commutatorWord` is achiral. -/
theorem not_isChiralWord_commutatorWord : ¬ IsChiralWord FreeGroup.commutatorWord := by
  rw [isChiralWord_iff]
  rintro ⟨G, _, hnot⟩
  apply hnot
  intro x hx
  rw [Group.mem_wordValues_iff] at hx ⊢
  obtain ⟨g, rfl⟩ := hx
  refine ⟨![g 1, g 0], ?_⟩
  rw [FreeGroup.evalWord_commutatorWord_eq_commutatorElement,
    FreeGroup.evalWord_commutatorWord_eq_commutatorElement]
  simp [commutatorElement_inv]

end AchiralBenchmarks

/-! ### 2. Concrete 63-Element Chiral Group and Word Witness -/

section ChiralWitness

/-- Action homomorphism `ZMod 9 → (ZMod 7)ˣ` sending `b ↦ 2 ^ b.val (mod 7)`, used to form
the semidirect product `ZMod 7 ⋊ ZMod 9`. -/
def chiralScale (b : ZMod 9) : ZMod 7 :=
  (2 : ZMod 7) ^ b.val

/-- Definitional unfolding of `chiralScale`. -/
theorem chiralScale_def (b : ZMod 9) : chiralScale b = (2 : ZMod 7) ^ b.val :=
  rfl

private theorem chiralScale_zero : chiralScale 0 = 1 := by
  simp [chiralScale]

private theorem chiralScale_add (b₁ b₂ : ZMod 9) :
    chiralScale (b₁ + b₂) = chiralScale b₁ * chiralScale b₂ := by
  have h23 : (2 : ZMod 7) ^ 3 = 1 := by decide
  have hpow (k : ℕ) : (2 : ZMod 7) ^ k = (2 : ZMod 7) ^ (k % 3) := by
    have hdiv := (Nat.div_add_mod k 3).symm
    calc
      (2 : ZMod 7) ^ k = (2 : ZMod 7) ^ (3 * (k / 3) + k % 3) := by rw [← hdiv]
      _ = ((2 : ZMod 7) ^ 3) ^ (k / 3) * (2 : ZMod 7) ^ (k % 3) := by rw [pow_add, pow_mul]
      _ = (2 : ZMod 7) ^ (k % 3) := by rw [h23, one_pow, one_mul]
  have hmod : (b₁.val + b₂.val) % 9 % 3 = (b₁.val + b₂.val) % 3 :=
    Nat.mod_mod_of_dvd (b₁.val + b₂.val) (by decide)
  dsimp only [chiralScale]
  rw [ZMod.val_add, hpow ((b₁.val + b₂.val) % 9), hmod, ← hpow (b₁.val + b₂.val), pow_add]

/-- Concrete 63-element non-abelian metabelian group `ZMod 7 ⋊ ZMod 9` with multiplication
`⟨a₁, b₁⟩ * ⟨a₂, b₂⟩ = ⟨a₁ + 2 ^ b₁.val * a₂, b₁ + b₂⟩`. -/
@[ext]
structure ChiralWitnessGroup where
  /-- Normal-factor coordinate in `ZMod 7`. -/
  a : ZMod 7
  /-- Acting-factor coordinate in `ZMod 9`. -/
  b : ZMod 9
deriving DecidableEq

/-- Group structure on `ChiralWitnessGroup` as the semidirect product `ZMod 7 ⋊ ZMod 9`. -/
instance instGroupChiralWitnessGroup : Group ChiralWitnessGroup where
  one := ⟨0, 0⟩
  mul x y := ⟨x.a + chiralScale x.b * y.a, x.b + y.b⟩
  inv x := ⟨-(chiralScale (-x.b) * x.a), -x.b⟩
  mul_assoc x y z := by
    ext
    · change (x.a + chiralScale x.b * y.a) + chiralScale (x.b + y.b) * z.a =
        x.a + chiralScale x.b * (y.a + chiralScale y.b * z.a)
      rw [chiralScale_add]
      ring
    · change (x.b + y.b) + z.b = x.b + (y.b + z.b)
      ring
  one_mul x := by
    ext
    · change 0 + chiralScale 0 * x.a = x.a
      rw [chiralScale_zero]
      ring
    · change 0 + x.b = x.b
      ring
  mul_one x := by
    ext
    · change x.a + chiralScale x.b * 0 = x.a
      ring
    · change x.b + 0 = x.b
      ring
  inv_mul_cancel x := by
    ext
    · change -(chiralScale (-x.b) * x.a) + chiralScale (-x.b) * x.a = 0
      ring
    · change -x.b + x.b = 0
      ring

@[simp]
private theorem chiralWitness_one_a : (1 : ChiralWitnessGroup).a = 0 :=
  rfl

@[simp]
private theorem chiralWitness_one_b : (1 : ChiralWitnessGroup).b = 0 :=
  rfl

@[simp]
private theorem chiralWitness_mul_a (x y : ChiralWitnessGroup) :
    (x * y).a = x.a + chiralScale x.b * y.a :=
  rfl

@[simp]
private theorem chiralWitness_mul_b (x y : ChiralWitnessGroup) :
    (x * y).b = x.b + y.b :=
  rfl

@[simp]
private theorem chiralWitness_inv_a (x : ChiralWitnessGroup) :
    (x⁻¹).a = -(chiralScale (-x.b) * x.a) :=
  rfl

@[simp]
private theorem chiralWitness_inv_b (x : ChiralWitnessGroup) :
    (x⁻¹).b = -x.b :=
  rfl

/-- `Fintype` instance on `ChiralWitnessGroup` via `ZMod 7 × ZMod 9`. -/
instance instFintypeChiralWitnessGroup : Fintype ChiralWitnessGroup :=
  Fintype.ofEquiv (ZMod 7 × ZMod 9)
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun x ↦ (x.a, x.b)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- The order of `ChiralWitnessGroup` is `63`. -/
theorem card_chiralWitnessGroup : Fintype.card ChiralWitnessGroup = 63 := by
  let e : ChiralWitnessGroup ≃ ZMod 7 × ZMod 9 :=
    { toFun := fun x ↦ (x.a, x.b)
      invFun := fun p ↦ ⟨p.1, p.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, ZMod.card, ZMod.card]

/-- The cardinality `Nat.card` of `ChiralWitnessGroup` is `63`. -/
theorem natCard_chiralWitnessGroup : Nat.card ChiralWitnessGroup = 63 := by
  rw [Nat.card_eq_fintype_card, card_chiralWitnessGroup]

/-- `ChiralWitnessGroup` is non-abelian. -/
theorem exists_mul_ne_chiralWitnessGroup :
    ∃ x y : ChiralWitnessGroup, x * y ≠ y * x := by
  refine ⟨⟨0, 1⟩, ⟨1, 0⟩, ?_⟩
  intro h
  have ha := congrArg ChiralWitnessGroup.a h
  simp only [chiralWitness_mul_a, chiralScale_zero] at ha
  revert ha
  decide

/-- Explicit two-variable chiral word `x₀³ x₀ x₁⁹ x₀⁻¹ (x₁¹⁸)⁻¹` in `FreeGroup (Fin 2)`. -/
def chiralWitnessWord : FreeGroup (Fin 2) :=
  FreeGroup.of 0 ^ 3 * FreeGroup.of 0 * FreeGroup.of 1 ^ 9 *
    (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1 ^ 18)⁻¹

/-- Definitional unfolding of `chiralWitnessWord`. -/
theorem chiralWitnessWord_def :
    chiralWitnessWord =
      FreeGroup.of 0 ^ 3 * FreeGroup.of 0 * FreeGroup.of 1 ^ 9 *
        (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1 ^ 18)⁻¹ :=
  rfl

/-- Evaluates `chiralWitnessWord` at `g : Fin 2 → G`. -/
@[simp]
theorem evalWord_chiralWitnessWord {G : Type*} [Group G] (g : Fin 2 → G) :
    FreeGroup.evalWord chiralWitnessWord g =
      g 0 ^ 3 * g 0 * g 1 ^ 9 * (g 0)⁻¹ * (g 1 ^ 18)⁻¹ := by
  rw [chiralWitnessWord_def]
  simp

private theorem chiralWitness_pow_b (y : ChiralWitnessGroup) (n : ℕ) :
    (y ^ n).b = (n : ZMod 9) * y.b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, chiralWitness_mul_b, ih]
    push_cast
    ring

private theorem chiralWitness_pow_nine_b (y : ChiralWitnessGroup) : (y ^ 9).b = 0 := by
  rw [chiralWitness_pow_b]
  have h9 : ((9 : ℕ) : ZMod 9) = 0 := by decide
  rw [h9, zero_mul]

private theorem chiralWitness_pow_eighteen_inv (y : ChiralWitnessGroup) :
    (y ^ 18)⁻¹ = ⟨-(2 * (y ^ 9).a), 0⟩ := by
  have hy9 : y ^ 9 = ⟨(y ^ 9).a, 0⟩ := ChiralWitnessGroup.ext rfl (chiralWitness_pow_nine_b y)
  have hy18 : y ^ 18 = ⟨2 * (y ^ 9).a, 0⟩ := by
    rw [show (18 : ℕ) = 9 + 9 from rfl, pow_add, hy9]
    ext
    · simp only [chiralWitness_mul_a, chiralScale_zero]
      ring
    · simp only [chiralWitness_mul_b, add_zero]
  rw [hy18]
  ext
  · simp [chiralScale_zero]
  · simp

private theorem chiralWitness_conj_mul_inv (x : ChiralWitnessGroup) (u : ZMod 7) :
    x * ⟨u, 0⟩ * x⁻¹ * ⟨-(2 * u), 0⟩ = ⟨(chiralScale x.b - 2) * u, 0⟩ := by
  have hscale : chiralScale x.b * chiralScale (-x.b) = 1 := by
    rw [← chiralScale_add, add_neg_cancel, chiralScale_zero]
  have hconj : x * ⟨u, 0⟩ * x⁻¹ = ⟨chiralScale x.b * u, 0⟩ := by
    ext
    · simp only [chiralWitness_mul_a, chiralWitness_mul_b, chiralWitness_inv_a, add_zero]
      calc
        x.a + chiralScale x.b * u + chiralScale x.b * -(chiralScale (-x.b) * x.a)
            = x.a + chiralScale x.b * u - (chiralScale x.b * chiralScale (-x.b)) * x.a := by ring
        _ = x.a + chiralScale x.b * u - 1 * x.a := by rw [hscale]
        _ = chiralScale x.b * u := by ring
    · simp
  rw [hconj]
  ext
  · simp only [chiralWitness_mul_a, chiralScale_zero]
    ring
  · simp

private theorem chiralWitness_eval_formula (g : Fin 2 → ChiralWitnessGroup) :
    FreeGroup.evalWord chiralWitnessWord g =
      g 0 ^ 3 * ⟨(chiralScale (g 0).b - 2) * (g 1 ^ 9).a, 0⟩ := by
  let x := g 0
  let y := g 1
  have hy9 : y ^ 9 = ⟨(y ^ 9).a, 0⟩ := ChiralWitnessGroup.ext rfl (chiralWitness_pow_nine_b y)
  have hy18 : (y ^ 18)⁻¹ = ⟨-(2 * (y ^ 9).a), 0⟩ := chiralWitness_pow_eighteen_inv y
  calc
    FreeGroup.evalWord chiralWitnessWord g
        = x ^ 3 * x * y ^ 9 * x⁻¹ * (y ^ 18)⁻¹ := evalWord_chiralWitnessWord g
    _ = x ^ 3 * (x * ⟨(y ^ 9).a, 0⟩ * x⁻¹ * ⟨-(2 * (y ^ 9).a), 0⟩) := by
      nth_rw 1 [hy9, hy18]
      simp only [mul_assoc]
    _ = x ^ 3 * ⟨(chiralScale x.b - 2) * (y ^ 9).a, 0⟩ := by
      rw [chiralWitness_conj_mul_inv]

private theorem chiralWitness_zero_a_pow (a : ZMod 7) (n : ℕ) :
    (⟨a, 0⟩ : ChiralWitnessGroup) ^ n = ⟨(n : ZMod 7) * a, 0⟩ := by
  induction n with
  | zero => simp; rfl
  | succ n ih =>
    rw [pow_succ, ih]
    ext
    · simp only [chiralWitness_mul_a, chiralScale_zero]
      push_cast
      ring
    · simp

private theorem chiralWitness_witness_eval :
    FreeGroup.evalWord chiralWitnessWord
      (![⟨0, 2⟩, ⟨2, 0⟩] : Fin 2 → ChiralWitnessGroup) = ⟨1, 6⟩ := by
  rw [chiralWitness_eval_formula]
  have hx3 : (⟨0, 2⟩ : ChiralWitnessGroup) ^ 3 = ⟨0, 6⟩ := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, pow_two]
    ext
    · simp [chiralScale]
    · decide
  have hy9 : ((⟨2, 0⟩ : ChiralWitnessGroup) ^ 9).a = 4 := by
    rw [chiralWitness_zero_a_pow]
    decide
  change (⟨0, 2⟩ : ChiralWitnessGroup) ^ 3 *
    ⟨(chiralScale 2 - 2) * ((⟨2, 0⟩ : ChiralWitnessGroup) ^ 9).a, 0⟩ = ⟨1, 6⟩
  rw [hx3, hy9]
  ext
  · simp only [chiralWitness_mul_a]
    decide
  · simp

private theorem chiralWitness_cube_of_three_mul_b_eq_three (a : ZMod 7) (b : ZMod 9)
    (hb : 3 * b = 3) :
    (⟨a, b⟩ : ChiralWitnessGroup) ^ 3 = ⟨0, 3⟩ ∧ chiralScale b = 2 := by
  have hpoly : ∀ b' : ZMod 9, 3 * b' = 3 →
      1 + chiralScale b' + chiralScale b' ^ 2 = 0 ∧ chiralScale b' = 2 := by
    decide
  obtain ⟨hsum, hsc⟩ := hpoly b hb
  refine ⟨?_, hsc⟩
  have hpow : (⟨a, b⟩ : ChiralWitnessGroup) ^ 3 =
      ⟨(1 + chiralScale b + chiralScale b ^ 2) * a, 3 * b⟩ := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, pow_two]
    ext
    · simp only [chiralWitness_mul_a, chiralWitness_mul_b, chiralScale_add]
      ring
    · simp only [chiralWitness_mul_b]
      ring
  rw [hpow, hsum, zero_mul, hb]

private theorem chiralWitness_eq_zero_three_of_b_eq_three (g : Fin 2 → ChiralWitnessGroup)
    (hb : (FreeGroup.evalWord chiralWitnessWord g).b = 3) :
    FreeGroup.evalWord chiralWitnessWord g = ⟨0, 3⟩ := by
  have hform := chiralWitness_eval_formula g
  have hb3 : 3 * (g 0).b = 3 := by
    have hbg := congrArg ChiralWitnessGroup.b hform
    rw [hb, chiralWitness_mul_b, add_zero, chiralWitness_pow_b] at hbg
    simpa [Nat.cast_ofNat] using hbg.symm
  have hg0 : g 0 = ⟨(g 0).a, (g 0).b⟩ := rfl
  obtain ⟨hcube, hsc⟩ := chiralWitness_cube_of_three_mul_b_eq_three (g 0).a (g 0).b hb3
  rw [hform]
  nth_rw 1 [hg0]
  rw [hcube, hsc, sub_self, zero_mul]
  ext
  · simp
  · simp

private theorem chiralWitness_not_mem_wordValues_of_b_eq_three {a : ZMod 7} (ha : a ≠ 0) :
    (⟨a, 3⟩ : ChiralWitnessGroup) ∉ Group.wordValues ChiralWitnessGroup chiralWitnessWord := by
  rintro ⟨g, hg⟩
  have hb : (FreeGroup.evalWord chiralWitnessWord g).b = 3 := by rw [hg]
  have heq := chiralWitness_eq_zero_three_of_b_eq_three g hb
  rw [hg] at heq
  exact ha (congrArg ChiralWitnessGroup.a heq)

private theorem chiralWitness_one_six_inv :
    (⟨1, 6⟩ : ChiralWitnessGroup)⁻¹ = ⟨6, 3⟩ := by
  ext <;> decide

/-- `chiralWitnessWord` is a chiral word, witnessed by `ChiralWitnessGroup`. -/
theorem isChiralWord_chiralWitnessWord : IsChiralWord chiralWitnessWord := by
  rw [isChiralWord_iff]
  refine ⟨ChiralWitnessGroup, inferInstance, fun hcl ↦ ?_⟩
  have h16 : (⟨1, 6⟩ : ChiralWitnessGroup) ∈
      Group.wordValues ChiralWitnessGroup chiralWitnessWord :=
    ⟨![⟨0, 2⟩, ⟨2, 0⟩], chiralWitness_witness_eval⟩
  have h63 := hcl ⟨1, 6⟩ h16
  rw [chiralWitness_one_six_inv] at h63
  exact chiralWitness_not_mem_wordValues_of_b_eq_three (by decide) h63

/-- `ChiralWitnessGroup` is a chiral group, witnessed by `chiralWitnessWord`. -/
theorem isChiralGroup_chiralWitnessGroup : IsChiralGroup ChiralWitnessGroup := by
  rw [isChiralGroup_iff]
  refine ⟨2, chiralWitnessWord, fun hcl ↦ ?_⟩
  have h16 : (⟨1, 6⟩ : ChiralWitnessGroup) ∈
      Group.wordValues ChiralWitnessGroup chiralWitnessWord :=
    ⟨![⟨0, 2⟩, ⟨2, 0⟩], chiralWitness_witness_eval⟩
  have h63 := hcl ⟨1, 6⟩ h16
  rw [chiralWitness_one_six_inv] at h63
  exact chiralWitness_not_mem_wordValues_of_b_eq_three (by decide) h63

/-- The pair `(ChiralWitnessGroup, chiralWitnessWord)` is weakly chiral. -/
theorem isWeaklyChiralPair_chiralWitnessWord :
    IsWeaklyChiralPair ChiralWitnessGroup chiralWitnessWord := by
  rw [isWeaklyChiralPair_iff_ncard]
  refine ⟨⟨1, 6⟩, ?_⟩
  have hpos : 0 < (wordFiber chiralWitnessWord (⟨1, 6⟩ : ChiralWitnessGroup)).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨![⟨0, 2⟩, ⟨2, 0⟩], chiralWitness_witness_eval⟩
  have hempty : wordFiber chiralWitnessWord (⟨1, 6⟩ : ChiralWitnessGroup)⁻¹ = ∅ := by
    rw [chiralWitness_one_six_inv, Set.eq_empty_iff_forall_notMem]
    intro g hg
    exact chiralWitness_not_mem_wordValues_of_b_eq_three (by decide) ⟨g, hg⟩
  rw [hempty, Set.ncard_empty]
  exact hpos.ne'

/-- `ChiralWitnessGroup` is a weakly chiral finite group. -/
theorem isWeaklyChiralGroup_chiralWitnessGroup :
    IsWeaklyChiralGroup ChiralWitnessGroup := by
  rw [isWeaklyChiralGroup_iff]
  exact ⟨2, chiralWitnessWord, isWeaklyChiralPair_chiralWitnessWord⟩

end ChiralWitness

/-! ### 3. Explicit Non-Inversion Anti-Automorphism Witnesses -/

section NonInversionAntiAuts

/-- Explicit non-inversion anti-automorphism of `FreeGroup (Fin 2)` sending `x₀ ↦ x₁⁻¹` and
`x₁ ↦ x₀⁻¹`. -/
def swapInvAntiAut : MulAntiAut (FreeGroup (Fin 2)) :=
  mulAutToMulAntiAut (FreeGroup.freeGroupCongr (Equiv.swap (0 : Fin 2) 1))

/-- Definitional unfolding of `swapInvAntiAut`. -/
theorem swapInvAntiAut_def :
    swapInvAntiAut =
      mulAutToMulAntiAut (FreeGroup.freeGroupCongr (Equiv.swap (0 : Fin 2) 1)) :=
  rfl

/-- Applying `swapInvAntiAut` to `w` applies the generator swap automorphism to `w⁻¹`. -/
@[simp]
theorem swapInvAntiAut_apply (w : FreeGroup (Fin 2)) :
    swapInvAntiAut w = FreeGroup.freeGroupCongr (Equiv.swap (0 : Fin 2) 1) w⁻¹ :=
  rfl

/-- `swapInvAntiAut` is distinct from `MulAntiAut.inv (FreeGroup (Fin 2))`. -/
theorem swapInvAntiAut_ne_inv :
    swapInvAntiAut ≠ MulAntiAut.inv (FreeGroup (Fin 2)) := by
  intro h
  have h0 := DFunLike.congr_fun h (FreeGroup.of 0)
  simp only [swapInvAntiAut_apply, map_inv, FreeGroup.freeGroupCongr_apply, FreeGroup.map.of,
    Equiv.swap_apply_left, MulAntiAut.inv_apply] at h0
  have hof : FreeGroup.of (1 : Fin 2) = FreeGroup.of 0 := inv_injective h0
  have hfin : (1 : Fin 2) = 0 := FreeGroup.of_injective hof
  revert hfin
  decide

/-- Automorphism of `ChiralWitnessGroup` negating the normal coordinate `⟨a, b⟩ ↦ ⟨-a, b⟩`. -/
def negFirstAut : MulAut ChiralWitnessGroup where
  toFun x := ⟨-x.a, x.b⟩
  invFun x := ⟨-x.a, x.b⟩
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_mul' x y := by
    ext
    · change -(x.a + chiralScale x.b * y.a) = -x.a + chiralScale x.b * -y.a
      ring
    · rfl

/-- Applying `negFirstAut` to `⟨a, b⟩` returns `⟨-a, b⟩`. -/
@[simp]
theorem negFirstAut_apply (x : ChiralWitnessGroup) :
    negFirstAut x = ⟨-x.a, x.b⟩ :=
  rfl

/-- Explicit non-inversion anti-automorphism of `ChiralWitnessGroup` given by
`x ↦ negFirstAut x⁻¹`. -/
def negFirstAntiAut : MulAntiAut ChiralWitnessGroup :=
  mulAutToMulAntiAut negFirstAut

/-- Definitional unfolding of `negFirstAntiAut`. -/
theorem negFirstAntiAut_def :
    negFirstAntiAut = mulAutToMulAntiAut negFirstAut :=
  rfl

/-- Evaluating `negFirstAntiAut` at `x` yields `negFirstAut x⁻¹`. -/
@[simp]
theorem negFirstAntiAut_apply (x : ChiralWitnessGroup) :
    negFirstAntiAut x = negFirstAut x⁻¹ :=
  rfl

private theorem negFirstAntiAut_one_six :
    negFirstAntiAut ⟨1, 6⟩ = ⟨1, 3⟩ := by
  rw [negFirstAntiAut_apply, chiralWitness_one_six_inv, negFirstAut_apply]
  ext <;> decide

/-- `negFirstAntiAut` is distinct from `MulAntiAut.inv ChiralWitnessGroup`. -/
theorem negFirstAntiAut_ne_inv :
    negFirstAntiAut ≠ MulAntiAut.inv ChiralWitnessGroup := by
  intro h
  have h16 := DFunLike.congr_fun h ⟨1, 6⟩
  rw [negFirstAntiAut_one_six, MulAntiAut.inv_apply, chiralWitness_one_six_inv] at h16
  have ha := congrArg ChiralWitnessGroup.a h16
  revert ha
  decide

/-- `ChiralWitnessGroup` is `negFirstAntiAut`-chiral. -/
theorem isGammaChiralGroup_negFirstAntiAut :
    IsGammaChiralGroup negFirstAntiAut := by
  rw [isGammaChiralGroup_iff_wordValues]
  refine ⟨2, chiralWitnessWord, fun heq ↦ ?_⟩
  have h16 : (⟨1, 6⟩ : ChiralWitnessGroup) ∈
      Group.wordValues ChiralWitnessGroup chiralWitnessWord :=
    ⟨![⟨0, 2⟩, ⟨2, 0⟩], chiralWitness_witness_eval⟩
  have h13 : (⟨1, 3⟩ : ChiralWitnessGroup) ∈
      (negFirstAntiAut : ChiralWitnessGroup → ChiralWitnessGroup) ''
        Group.wordValues ChiralWitnessGroup chiralWitnessWord :=
    ⟨⟨1, 6⟩, h16, negFirstAntiAut_one_six⟩
  rw [← heq] at h13
  exact chiralWitness_not_mem_wordValues_of_b_eq_three (by decide) h13

/-- `ChiralWitnessGroup` is weakly `negFirstAntiAut`-chiral. -/
theorem isWeaklyGammaChiralGroup_negFirstAntiAut :
    IsWeaklyGammaChiralGroup negFirstAntiAut := by
  rw [isWeaklyGammaChiralGroup_iff]
  refine ⟨2, chiralWitnessWord, ?_⟩
  rw [isWeaklyGammaChiralPair_iff_ncard]
  refine ⟨⟨1, 3⟩, ?_⟩
  have hempty : wordFiber chiralWitnessWord (⟨1, 3⟩ : ChiralWitnessGroup) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro g hg
    exact chiralWitness_not_mem_wordValues_of_b_eq_three (by decide) ⟨g, hg⟩
  have hsymm : negFirstAntiAut.symm ⟨1, 3⟩ = ⟨1, 6⟩ := by
    rw [← negFirstAntiAut_one_six, negFirstAntiAut.symm_apply_apply]
  have hpos :
      0 < (twistedWordFiber negFirstAntiAut chiralWitnessWord
        (⟨1, 3⟩ : ChiralWitnessGroup)).ncard := by
    rw [twistedWordFiber_eq_wordFiber_symm, hsymm]
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨![⟨0, 2⟩, ⟨2, 0⟩], chiralWitness_witness_eval⟩
  rw [hempty, Set.ncard_empty]
  exact hpos.ne

end NonInversionAntiAuts

end Papers.arxiv_2311_12899
