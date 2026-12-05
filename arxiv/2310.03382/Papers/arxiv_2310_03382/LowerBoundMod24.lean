module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Elsholtz, Jakob Führer, Erik
   Füredi, Benedek Kovács, Péter Pál Pach, Dániel Gábor Simon, Nóra Velich, "Maximal
   line-free sets in $\mathbb{F}_p^n$", arXiv:2310.03382, https://arxiv.org/abs/2310.03382, DOI:
   https://doi.org/10.1007/s10998-024-00617-x. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_03382.Defs
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Quadratic-Residue Lower Bound for $p \equiv 7 \pmod{24}$ in $\mathbb{F}_p^3$

Explicit three-dimensional $p$-progression-free construction in $\mathbb{F}_p^3$ for primes
$p \equiv 7 \pmod{24}$ yielding $r_p(\mathbb{F}_p^3) \ge (p - 1)^3 + (p - 1)$, together with the
sharpened bound $r_7(\mathbb{F}_7^3) \ge 225$ and asymptotic consequence $\alpha_7 \ge 6.082$,
for `arXiv:2310.03382` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2310_03382

open PaperLib.AffineBlocking
open scoped Papers.arxiv_2310_03382

/-- The set $A = \{a^2 \mid a \in \mathbb{F}_p^\times\}$ of nonzero quadratic residues in
`ZMod p`. -/
def quadRes (p : ℕ) [NeZero p] : Finset (ZMod p) :=
  (Finset.univ.image (fun a : ZMod p ↦ a ^ 2)).erase 0

theorem quadRes_def (p : ℕ) [NeZero p] :
    quadRes p = (Finset.univ.image (fun a : ZMod p ↦ a ^ 2)).erase 0 := by rfl

@[simp, grind =]
theorem mem_quadRes_iff {p : ℕ} [NeZero p] {x : ZMod p} :
    x ∈ quadRes p ↔ x ≠ 0 ∧ IsSquare x := by
  simp only [quadRes, Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]
  exact and_congr Iff.rfl
    ⟨fun ⟨a, ha⟩ ↦ ⟨a, by rw [← ha, sq]⟩, fun ⟨a, ha⟩ ↦ ⟨a, by rw [ha, sq]⟩⟩

/-- The set $B = \mathbb{F}_p^\times \setminus A$ of quadratic non-residues in `ZMod p`. -/
def quadNonRes (p : ℕ) [NeZero p] : Finset (ZMod p) :=
  (Finset.univ.erase 0) \ quadRes p

theorem quadNonRes_def (p : ℕ) [NeZero p] :
    quadNonRes p = (Finset.univ.erase 0) \ quadRes p := by rfl

@[simp, grind =]
theorem mem_quadNonRes_iff {p : ℕ} [NeZero p] {x : ZMod p} :
    x ∈ quadNonRes p ↔ x ≠ 0 ∧ ¬ IsSquare x := by
  simp only [quadNonRes, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true,
    mem_quadRes_iff]
  tauto

private lemma mem_quadRes_iff_quadraticChar {p : ℕ} [Fact p.Prime] {x : ZMod p} :
    x ∈ quadRes p ↔ quadraticChar (ZMod p) x = 1 := by
  rw [mem_quadRes_iff]
  refine ⟨fun ⟨hx0, hsq⟩ ↦ (quadraticChar_one_iff_isSquare hx0).mpr hsq, fun h1 ↦ ?_⟩
  have hx0 : x ≠ 0 := by rintro rfl; simp at h1
  exact ⟨hx0, (quadraticChar_one_iff_isSquare hx0).mp h1⟩

private lemma mem_quadNonRes_iff_quadraticChar {p : ℕ} [Fact p.Prime] {x : ZMod p} :
    x ∈ quadNonRes p ↔ quadraticChar (ZMod p) x = -1 := by
  rw [mem_quadNonRes_iff]
  refine ⟨fun ⟨hx0, hnsq⟩ ↦ ?_, fun hm1 ↦ ?_⟩
  · exact (quadraticChar_eq_neg_one_iff_not_one hx0).mpr
      (mt (quadraticChar_one_iff_isSquare hx0).mp hnsq)
  · have hx0 : x ≠ 0 := by rintro rfl; simp at hm1
    refine ⟨hx0, fun hsq ↦ ?_⟩
    have h1 := (quadraticChar_one_iff_isSquare hx0).mpr hsq
    omega

private lemma quad_trichotomy {p : ℕ} [NeZero p] (x : ZMod p) :
    x = 0 ∨ x ∈ quadRes p ∨ x ∈ quadNonRes p := by
  by_cases hx : x = 0
  · exact Or.inl hx
  · by_cases hsq : IsSquare x
    · exact Or.inr (Or.inl (mem_quadRes_iff.mpr ⟨hx, hsq⟩))
    · exact Or.inr (Or.inr (mem_quadNonRes_iff.mpr ⟨hx, hsq⟩))

private lemma disjoint_quadRes_quadNonRes {p : ℕ} [NeZero p] :
    Disjoint (quadRes p) (quadNonRes p) := by
  rw [Finset.disjoint_left]
  exact fun _ hxA hxB ↦ (mem_quadNonRes_iff.mp hxB).2 (mem_quadRes_iff.mp hxA).2

private lemma quadraticChar_inv_eq {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    quadraticChar (ZMod p) x⁻¹ = quadraticChar (ZMod p) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hmul : quadraticChar (ZMod p) x * quadraticChar (ZMod p) x⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hx, MulChar.map_one]
    rcases quadraticChar_dichotomy (F := ZMod p) hx with h | h <;> rw [h] at hmul ⊢ <;> omega

private lemma quadraticChar_div_eq {p : ℕ} [Fact p.Prime] (x y : ZMod p) :
    quadraticChar (ZMod p) (x / y) = quadraticChar (ZMod p) x * quadraticChar (ZMod p) y := by
  rw [div_eq_mul_inv, map_mul, quadraticChar_inv_eq]

private lemma small_natCast_ne_zero {p : ℕ} (hp : p % 24 = 7) (n : ℕ)
    (hn1 : 1 ≤ n) (hn12 : n ≤ 12) (hn7 : n ≠ 7) : (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hdvd
  have hle : p ≤ n := Nat.le_of_dvd hn1 hdvd
  have hp7 : p = 7 := by omega
  subst hp7; omega

private lemma seven_cast_eq_zero_iff {p : ℕ} (hp : p % 24 = 7) :
    (7 : ZMod p) = 0 ↔ p = 7 := by
  have hp_ge : 7 ≤ p := by omega
  have hcast : ((7 : ℕ) : ZMod p) = 0 ↔ p ∣ 7 := ZMod.natCast_eq_zero_iff 7 p
  have hdvd_iff : p ∣ 7 ↔ p = 7 :=
    ⟨fun hdvd ↦ by have := Nat.le_of_dvd (by omega) hdvd; omega, fun h ↦ by rw [h]⟩
  simpa using hcast.trans hdvd_iff

/-- For prime $p \equiv 7 \pmod{24}$, $-1$ is a quadratic non-residue in `ZMod p`. -/
theorem neg_one_mem_quadNonRes {p : ℕ} [Fact p.Prime] (hp : p % 24 = 7) :
    (-1 : ZMod p) ∈ quadNonRes p := by
  rw [mem_quadNonRes_iff]
  refine ⟨neg_ne_zero.mpr one_ne_zero, ?_⟩
  rw [ZMod.exists_sq_eq_neg_one_iff]
  omega

/-- For prime $p \equiv 7 \pmod{24}$, $2$ is a nonzero quadratic residue in `ZMod p`. -/
theorem two_mem_quadRes {p : ℕ} [Fact p.Prime] (hp : p % 24 = 7) :
    (2 : ZMod p) ∈ quadRes p := by
  rw [mem_quadRes_iff]
  refine ⟨by simpa using small_natCast_ne_zero hp 2 (by omega) (by omega) (by omega), ?_⟩
  rw [ZMod.exists_sq_eq_two_iff (by omega)]
  omega

/-- For prime $p \equiv 7 \pmod{24}$, $3$ is a quadratic non-residue in `ZMod p`. -/
theorem three_mem_quadNonRes {p : ℕ} [Fact p.Prime] (hp : p % 24 = 7) :
    (3 : ZMod p) ∈ quadNonRes p := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [mem_quadNonRes_iff]
  refine ⟨by simpa using small_natCast_ne_zero hp 3 (by omega) (by omega) (by omega), ?_⟩
  have hqr := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (p := p) (q := 3)
    (by omega) (by decide) (by omega)
  rw [show ((3 : ℕ) : ZMod p) = (3 : ZMod p) from rfl] at hqr
  rw [hqr, not_not]
  have hp3 : (p : ZMod 3) = 1 := by
    have hdiv : p = 3 * (8 * (p / 24) + 2) + 1 := by omega
    have h3 : (3 : ZMod 3) = 0 := ZMod.natCast_self 3
    conv_lhs => rw [hdiv]
    push_cast
    rw [h3, zero_mul, zero_add]
  rw [hp3]
  exact ⟨1, by ring⟩

private lemma quadraticChar_neg_one_of_mod24 {p : ℕ} [Fact p.Prime] (hp : p % 24 = 7) :
    quadraticChar (ZMod p) (-1) = -1 :=
  mem_quadNonRes_iff_quadraticChar.mp (neg_one_mem_quadNonRes hp)

private lemma quadraticChar_two_of_mod24 {p : ℕ} [Fact p.Prime] (hp : p % 24 = 7) :
    quadraticChar (ZMod p) 2 = 1 :=
  mem_quadRes_iff_quadraticChar.mp (two_mem_quadRes hp)

private lemma quadraticChar_three_of_mod24 {p : ℕ} [Fact p.Prime] (hp : p % 24 = 7) :
    quadraticChar (ZMod p) 3 = -1 :=
  mem_quadNonRes_iff_quadraticChar.mp (three_mem_quadNonRes hp)

private lemma quadraticChar_neg_of_mod24 {p : ℕ} [Fact p.Prime] (hp : p % 24 = 7) (x : ZMod p) :
    quadraticChar (ZMod p) (-x) = -quadraticChar (ZMod p) x := by
  rw [neg_eq_neg_one_mul, map_mul, quadraticChar_neg_one_of_mod24 hp, neg_one_mul]

/-- For prime $p \equiv 7 \pmod{24}$, both `quadRes p` and `quadNonRes p` have size
`(p - 1) / 2`. -/
theorem card_quadRes_and_quadNonRes {p : ℕ} [Fact p.Prime] (hp : p % 24 = 7) :
    (quadRes p).card = (p - 1) / 2 ∧ (quadNonRes p).card = (p - 1) / 2 := by
  have hbij : (quadRes p).card = (quadNonRes p).card := by
    refine Finset.card_bij (fun x _ ↦ -x) ?_ (fun _ _ _ _ h ↦ neg_inj.mp h) ?_
    · intro x hx
      rw [mem_quadRes_iff_quadraticChar] at hx
      rw [mem_quadNonRes_iff_quadraticChar, quadraticChar_neg_of_mod24 hp, hx]
    · intro y hy
      refine ⟨-y, ?_, neg_neg y⟩
      rw [mem_quadNonRes_iff_quadraticChar] at hy
      rw [mem_quadRes_iff_quadraticChar, quadraticChar_neg_of_mod24 hp, hy, neg_neg]
  have hunion : quadRes p ∪ quadNonRes p = Finset.univ.erase 0 := by
    ext x
    simp only [Finset.mem_union, mem_quadRes_iff, mem_quadNonRes_iff, Finset.mem_erase,
      Finset.mem_univ, and_true]
    tauto
  have hsum : (quadRes p).card + (quadNonRes p).card = p - 1 := by
    rw [← Finset.card_union_of_disjoint disjoint_quadRes_quadNonRes, hunion,
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card p]
  omega

/-- The explicit three-dimensional construction $S \subseteq \mathbb{F}_p^3$ for primes
$p \equiv 7 \pmod{24}$. -/
def mod24Set (p : ℕ) [Fact p.Prime] : Finset (Fin 3 → ZMod p) :=
  let A := quadRes p
  let B := quadNonRes p
  let cube := Fintype.piFinset (fun _ : Fin 3 ↦ zmodInterval p 1 (p - 1))
  ((((cube ∪ (A.image (fun a ↦ ![a, 0, a]) ∪ A.image (fun a ↦ ![0, a, a]))) \
      (A.image (fun a ↦ ![a, a, a]) ∪ A.image (fun a ↦ ![a / 2, a / 2, a])) ∪
      (B.image (fun b ↦ ![3 * b / 2, 0, b]) ∪ B.image (fun b ↦ ![0, 3 * b / 2, b]) ∪
        B.image (fun b ↦ ![3 * b, 0, b]) ∪ B.image (fun b ↦ ![0, 3 * b, b]))) \
      (B.image (fun b ↦ ![b, b, b]) ∪ B.image (fun b ↦ ![3 * b / 2, 3 * b / 2, b]) ∪
        B.image (fun b ↦ ![b / 3, b / 3, b]))) \
      (B.image (fun b ↦ ![3 * b, -3 * b / 2, b]) ∪ B.image (fun b ↦ ![-3 * b / 2, 3 * b, b]))) ∪
    (B.image (fun b ↦ ![b, b, 0]) ∪ A.image (fun a ↦ ![2 * a, -a, 0]) ∪
      A.image (fun a ↦ ![-a, 2 * a, 0]))

theorem mod24Set_def (p : ℕ) [Fact p.Prime] :
    mod24Set p =
      let A := quadRes p
      let B := quadNonRes p
      let cube := Fintype.piFinset (fun _ : Fin 3 ↦ zmodInterval p 1 (p - 1))
      ((((cube ∪ (A.image (fun a ↦ ![a, 0, a]) ∪ A.image (fun a ↦ ![0, a, a]))) \
          (A.image (fun a ↦ ![a, a, a]) ∪ A.image (fun a ↦ ![a / 2, a / 2, a])) ∪
          (B.image (fun b ↦ ![3 * b / 2, 0, b]) ∪ B.image (fun b ↦ ![0, 3 * b / 2, b]) ∪
            B.image (fun b ↦ ![3 * b, 0, b]) ∪ B.image (fun b ↦ ![0, 3 * b, b]))) \
          (B.image (fun b ↦ ![b, b, b]) ∪ B.image (fun b ↦ ![3 * b / 2, 3 * b / 2, b]) ∪
            B.image (fun b ↦ ![b / 3, b / 3, b]))) \
          (B.image (fun b ↦ ![3 * b, -3 * b / 2, b]) ∪
            B.image (fun b ↦ ![-3 * b / 2, 3 * b, b]))) ∪
        (B.image (fun b ↦ ![b, b, 0]) ∪ A.image (fun a ↦ ![2 * a, -a, 0]) ∪
          A.image (fun a ↦ ![-a, 2 * a, 0])) := by rfl

private lemma vec3_eq_iff {α : Type*} {x : Fin 3 → α} {u v w : α} :
    (![u, v, w] = x) ↔ (x 0 = u ∧ x 1 = v ∧ x 2 = w) := by
  refine ⟨fun h ↦ ⟨by rw [← h]; rfl, by rw [← h]; rfl, by rw [← h]; rfl⟩,
    fun ⟨h0, h1, h2⟩ ↦ ?_⟩
  ext i; fin_cases i
  · exact h0.symm
  · exact h1.symm
  · exact h2.symm

private lemma mem_image_layer {p : ℕ} (T : Finset (ZMod p))
    (f g : ZMod p → ZMod p) (x : Fin 3 → ZMod p) :
    x ∈ T.image (fun z ↦ ![f z, g z, z]) ↔ x 2 ∈ T ∧ x 0 = f (x 2) ∧ x 1 = g (x 2) := by
  simp only [Finset.mem_image, vec3_eq_iff]
  exact ⟨fun ⟨z, hz, h0, h1, h2⟩ ↦ ⟨h2 ▸ hz, h2 ▸ h0, h2 ▸ h1⟩,
    fun ⟨hz, h0, h1⟩ ↦ ⟨x 2, hz, h0, h1, rfl⟩⟩

private lemma mem_image_zero_layer {p : ℕ} (T : Finset (ZMod p))
    (f g : ZMod p → ZMod p) (x : Fin 3 → ZMod p) :
    x ∈ T.image (fun z ↦ ![f z, g z, 0]) ↔ x 2 = 0 ∧ ∃ z ∈ T, x 0 = f z ∧ x 1 = g z := by
  simp only [Finset.mem_image, vec3_eq_iff]
  exact ⟨fun ⟨z, hz, h0, h1, h2⟩ ↦ ⟨h2, z, hz, h0, h1⟩,
    fun ⟨h2, z, hz, h0, h1⟩ ↦ ⟨z, hz, h0, h1, h2⟩⟩

private lemma mem_cube_iff {p : ℕ} [Fact p.Prime] (x : Fin 3 → ZMod p) :
    x ∈ Fintype.piFinset (fun _ : Fin 3 ↦ zmodInterval p 1 (p - 1)) ↔
      x 0 ≠ 0 ∧ x 1 ≠ 0 ∧ x 2 ≠ 0 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h1 : ∀ y : ZMod p, y ∈ zmodInterval p 1 (p - 1) ↔ y ≠ 0 := fun y ↦ by
    rw [mem_zmodInterval_iff_val (by omega), ← ZMod.val_ne_zero]
    have := y.val_lt
    omega
  simp only [Fintype.mem_piFinset, h1]
  exact ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2⟩

private lemma mem_mod24Set_of_thd_eq_zero {p : ℕ} [Fact p.Prime] {x : Fin 3 → ZMod p}
    (hx2 : x 2 = 0) :
    x ∈ mod24Set p ↔
      (x 0 = x 1 ∧ x 0 ∈ quadNonRes p) ∨
        (∃ a ∈ quadRes p, x 0 = 2 * a ∧ x 1 = -a) ∨
        (∃ a ∈ quadRes p, x 0 = -a ∧ x 1 = 2 * a) := by
  have hA : (0 : ZMod p) ∉ quadRes p := by simp
  have hB : (0 : ZMod p) ∉ quadNonRes p := by simp
  dsimp only [mod24Set]
  simp only [Finset.mem_union, Finset.mem_sdiff, mem_cube_iff,
    mem_image_layer, mem_image_zero_layer, hx2, hA, hB, ne_eq, not_true_eq_false,
    and_false, false_and, or_false, false_or, true_and]
  rw [or_assoc]
  refine or_congr ?_ Iff.rfl
  exact ⟨fun ⟨b, hb, h0, h1⟩ ↦ ⟨h0.trans h1.symm, h0 ▸ hb⟩,
    fun ⟨h01, h0B⟩ ↦ ⟨x 0, h0B, rfl, h01.symm⟩⟩

private lemma mem_mod24Set_of_thd_mem_quadRes {p : ℕ} [Fact p.Prime] {x : Fin 3 → ZMod p}
    (hx2 : x 2 ∈ quadRes p) :
    x ∈ mod24Set p ↔
      ((x 0 ≠ 0 ∧ x 1 ≠ 0) ∨ (x 0 = x 2 ∧ x 1 = 0) ∨ (x 0 = 0 ∧ x 1 = x 2)) ∧
        ¬ (x 0 = x 2 ∧ x 1 = x 2) ∧ ¬ (x 0 = x 2 / 2 ∧ x 1 = x 2 / 2) := by
  have hx20 : x 2 ≠ 0 := (mem_quadRes_iff.mp hx2).1
  have hB : x 2 ∉ quadNonRes p := Finset.disjoint_left.mp disjoint_quadRes_quadNonRes hx2
  dsimp only [mod24Set]
  simp only [Finset.mem_union, Finset.mem_sdiff, mem_cube_iff,
    mem_image_layer, mem_image_zero_layer, hx2, hx20, hB, ne_eq, not_false_eq_true,
    and_true, false_and, or_false, true_and, not_or]

private lemma mem_mod24Set_of_thd_mem_quadNonRes {p : ℕ} [Fact p.Prime] {x : Fin 3 → ZMod p}
    (hx2 : x 2 ∈ quadNonRes p) :
    x ∈ mod24Set p ↔
      ((x 0 ≠ 0 ∧ x 1 ≠ 0) ∨
        (x 0 = 3 * x 2 / 2 ∧ x 1 = 0) ∨ (x 0 = 0 ∧ x 1 = 3 * x 2 / 2) ∨
        (x 0 = 3 * x 2 ∧ x 1 = 0) ∨ (x 0 = 0 ∧ x 1 = 3 * x 2)) ∧
        ¬ (x 0 = x 2 ∧ x 1 = x 2) ∧
        ¬ (x 0 = 3 * x 2 / 2 ∧ x 1 = 3 * x 2 / 2) ∧
        ¬ (x 0 = x 2 / 3 ∧ x 1 = x 2 / 3) ∧
        ¬ (x 0 = 3 * x 2 ∧ x 1 = -3 * x 2 / 2) ∧
        ¬ (x 0 = -3 * x 2 / 2 ∧ x 1 = 3 * x 2) := by
  have hx20 : x 2 ≠ 0 := (mem_quadNonRes_iff.mp hx2).1
  have hA : x 2 ∉ quadRes p := Finset.disjoint_right.mp disjoint_quadRes_quadNonRes hx2
  dsimp only [mod24Set]
  simp only [Finset.mem_union, Finset.mem_sdiff, mem_cube_iff,
    mem_image_layer, mem_image_zero_layer, hx2, hx20, hA, ne_eq, not_false_eq_true,
    and_true, false_and, or_false, true_and, not_or]
  simp only [or_assoc, and_assoc]

private def swap12 {p : ℕ} (x : Fin 3 → ZMod p) : Fin 3 → ZMod p := ![x 1, x 0, x 2]

private lemma swap12_mem_mod24Set_aux {p : ℕ} [Fact p.Prime] {x : Fin 3 → ZMod p}
    (hx : x ∈ mod24Set p) : swap12 x ∈ mod24Set p := by
  rcases quad_trichotomy (x 2) with hx2 | hx2 | hx2
  · rw [mem_mod24Set_of_thd_eq_zero hx2] at hx
    rw [mem_mod24Set_of_thd_eq_zero (by simpa [swap12] using hx2)]
    simp only [swap12, Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases hx with ⟨h01, h0B⟩ | ⟨a, ha, h0, h1⟩ | ⟨a, ha, h0, h1⟩
    · exact Or.inl ⟨h01.symm, h01 ▸ h0B⟩
    · exact Or.inr (Or.inr ⟨a, ha, h1, h0⟩)
    · exact Or.inr (Or.inl ⟨a, ha, h1, h0⟩)
  · rw [mem_mod24Set_of_thd_mem_quadRes hx2] at hx
    rw [mem_mod24Set_of_thd_mem_quadRes (by simpa [swap12] using hx2)]
    simp only [swap12, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    refine ⟨?_, fun ⟨h1, h0⟩ ↦ hx.2.1 ⟨h0, h1⟩, fun ⟨h1, h0⟩ ↦ hx.2.2 ⟨h0, h1⟩⟩
    rcases hx.1 with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact Or.inl ⟨h1, h0⟩
    · exact Or.inr (Or.inr ⟨h1, h0⟩)
    · exact Or.inr (Or.inl ⟨h1, h0⟩)
  · rw [mem_mod24Set_of_thd_mem_quadNonRes hx2] at hx
    rw [mem_mod24Set_of_thd_mem_quadNonRes (by simpa [swap12] using hx2)]
    simp only [swap12, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    obtain ⟨hor, hn1, hn2, hn3, hn4, hn5⟩ := hx
    refine ⟨?_, fun ⟨h1, h0⟩ ↦ hn1 ⟨h0, h1⟩, fun ⟨h1, h0⟩ ↦ hn2 ⟨h0, h1⟩,
      fun ⟨h1, h0⟩ ↦ hn3 ⟨h0, h1⟩, fun ⟨h1, h0⟩ ↦ hn5 ⟨h0, h1⟩, fun ⟨h1, h0⟩ ↦ hn4 ⟨h0, h1⟩⟩
    rcases hor with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact Or.inl ⟨h1, h0⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h0⟩))
    · exact Or.inr (Or.inl ⟨h1, h0⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h0⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h0⟩)))

private lemma swap12_mem_mod24Set_iff {p : ℕ} [Fact p.Prime] {x : Fin 3 → ZMod p} :
    swap12 x ∈ mod24Set p ↔ x ∈ mod24Set p := by
  refine ⟨fun h ↦ ?_, swap12_mem_mod24Set_aux⟩
  have hswap : swap12 (swap12 x) = x := by ext i; fin_cases i <;> rfl
  exact hswap ▸ swap12_mem_mod24Set_aux h

private lemma swap12_ap {p : ℕ} (c d : Fin 3 → ZMod p) (t : ZMod p) :
    swap12 (c + t • d) = swap12 c + t • swap12 d := by
  ext i; fin_cases i <;> rfl

private lemma diag_notMem_mod24Set {p : ℕ} [Fact p.Prime] (z : ZMod p) :
    ![z, z, z] ∉ mod24Set p := by
  rcases quad_trichotomy z with rfl | hz | hz
  · rw [mem_mod24Set_of_thd_eq_zero rfl]
    rintro (⟨-, h0⟩ | ⟨a, ha, h1, h2⟩ | ⟨a, ha, h1, h2⟩)
    · exact (mem_quadNonRes_iff.mp h0).1 rfl
    · exact (mem_quadRes_iff.mp ha).1 (neg_eq_zero.mp h2.symm)
    · exact (mem_quadRes_iff.mp ha).1 (neg_eq_zero.mp h1.symm)
  · rw [mem_mod24Set_of_thd_mem_quadRes hz]; simp
  · rw [mem_mod24Set_of_thd_mem_quadNonRes hz]; simp

private lemma half_diag_notMem_mod24Set {p : ℕ} [Fact p.Prime] {a : ZMod p}
    (ha : a ∈ quadRes p) : ![a / 2, a / 2, a] ∉ mod24Set p := by
  rw [mem_mod24Set_of_thd_mem_quadRes ha]; simp

private lemma three_half_diag_notMem_mod24Set {p : ℕ} [Fact p.Prime] {b : ZMod p}
    (hb : b ∈ quadNonRes p) : ![3 * b / 2, 3 * b / 2, b] ∉ mod24Set p := by
  rw [mem_mod24Set_of_thd_mem_quadNonRes hb]; simp

private lemma third_diag_notMem_mod24Set {p : ℕ} [Fact p.Prime] {b : ZMod p}
    (hb : b ∈ quadNonRes p) : ![b / 3, b / 3, b] ∉ mod24Set p := by
  rw [mem_mod24Set_of_thd_mem_quadNonRes hb]; simp

private lemma skew1_notMem_mod24Set {p : ℕ} [Fact p.Prime] {b : ZMod p}
    (hb : b ∈ quadNonRes p) : ![3 * b, -3 * b / 2, b] ∉ mod24Set p := by
  rw [mem_mod24Set_of_thd_mem_quadNonRes hb]; simp

private lemma skew2_notMem_mod24Set {p : ℕ} [Fact p.Prime] {b : ZMod p}
    (hb : b ∈ quadNonRes p) : ![-3 * b / 2, 3 * b, b] ∉ mod24Set p := by
  rw [mem_mod24Set_of_thd_mem_quadNonRes hb]; simp

private lemma snd_eq_zero_mem_mod24Set_iff {p : ℕ} [Fact p.Prime] (hp : p % 24 = 7)
    {x z : ZMod p} :
    ![x, 0, z] ∈ mod24Set p ↔
      (z ∈ quadRes p ∧ x = z) ∨ (z ∈ quadNonRes p ∧ (x = 3 * z / 2 ∨ x = 3 * z)) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    simpa using small_natCast_ne_zero hp 2 (by omega) (by omega) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by
    simpa using small_natCast_ne_zero hp 3 (by omega) (by omega) (by omega)
  rcases quad_trichotomy z with rfl | hz | hz
  · rw [mem_mod24Set_of_thd_eq_zero rfl]
    have hA : (0 : ZMod p) ∉ quadRes p := by simp
    have hB : (0 : ZMod p) ∉ quadNonRes p := by simp
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hA, hB, false_and, or_false]
    refine ⟨?_, False.elim⟩
    rintro (⟨rfl, h0B⟩ | ⟨a, ha, -, h0a⟩ | ⟨a, ha, -, h2a⟩)
    · exact hB h0B
    · exact (mem_quadRes_iff.mp ha).1 (neg_eq_zero.mp h0a.symm)
    · exact (mem_quadRes_iff.mp ha).1 ((mul_eq_zero.mp h2a.symm).resolve_left h2)
  · have hz0 : z ≠ 0 := (mem_quadRes_iff.mp hz).1
    have hB : z ∉ quadNonRes p := Finset.disjoint_left.mp disjoint_quadRes_quadNonRes hz
    have hz2 : z / 2 ≠ 0 := div_ne_zero hz0 h2
    rw [mem_mod24Set_of_thd_mem_quadRes hz]
    simp [hz, hB, hz0.symm, hz2.symm]
  · have hz0 : z ≠ 0 := (mem_quadNonRes_iff.mp hz).1
    have hA : z ∉ quadRes p := Finset.disjoint_right.mp disjoint_quadRes_quadNonRes hz
    have h3z : 3 * z ≠ 0 := mul_ne_zero h3 hz0
    have h3z2 : 3 * z / 2 ≠ 0 := div_ne_zero h3z h2
    have hz3 : z / 3 ≠ 0 := div_ne_zero hz0 h3
    have hm3z2 : -(3 * z) / 2 ≠ 0 := div_ne_zero (neg_ne_zero.mpr h3z) h2
    rw [mem_mod24Set_of_thd_mem_quadNonRes hz]
    simp [hz, hA, hz0.symm, h3z.symm, h3z2.symm, hz3.symm, hm3z2.symm]

private lemma fst_eq_zero_mem_mod24Set_iff {p : ℕ} [Fact p.Prime] (hp : p % 24 = 7)
    {y z : ZMod p} :
    ![0, y, z] ∈ mod24Set p ↔
      (z ∈ quadRes p ∧ y = z) ∨ (z ∈ quadNonRes p ∧ (y = 3 * z / 2 ∨ y = 3 * z)) := by
  rw [← swap12_mem_mod24Set_iff]
  simpa [swap12] using snd_eq_zero_mem_mod24Set_iff hp (x := y) (z := z)

private lemma ratio_of_snd_zero_mem_mod24Set {p : ℕ} [Fact p.Prime] (hp : p % 24 = 7)
    {c z : ZMod p} (hmem : ![c * z, 0, z] ∈ mod24Set p) :
    c = 1 ∨ c = 3 / 2 ∨ c = 3 := by
  rcases (snd_eq_zero_mem_mod24Set_iff hp).mp hmem with ⟨hz, heq⟩ | ⟨hz, heq | heq⟩
  · exact Or.inl (mul_right_cancel₀ (mem_quadRes_iff.mp hz).1 (heq.trans (one_mul z).symm))
  · refine Or.inr (Or.inl (mul_right_cancel₀ (mem_quadNonRes_iff.mp hz).1 ?_))
    rw [heq, mul_div_right_comm]
  · exact Or.inr (Or.inr (mul_right_cancel₀ (mem_quadNonRes_iff.mp hz).1 heq))

private lemma ratio_of_fst_zero_mem_mod24Set {p : ℕ} [Fact p.Prime] (hp : p % 24 = 7)
    {c z : ZMod p} (hmem : ![0, c * z, z] ∈ mod24Set p) :
    c = 1 ∨ c = 3 / 2 ∨ c = 3 :=
  ratio_of_snd_zero_mem_mod24Set hp (by simpa [swap12] using swap12_mem_mod24Set_iff.mpr hmem)

private lemma ne_boundary_ratios_div {p : ℕ} [Fact p.Prime] (hp : p % 24 = 7)
    {u v : ZMod p} (hv : v ≠ 0) (h1 : u - v ≠ 0) (h32 : 2 * u - 3 * v ≠ 0)
    (h3 : u - 3 * v ≠ 0) : ¬ (u / v = 1 ∨ u / v = 3 / 2 ∨ u / v = 3) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    simpa using small_natCast_ne_zero hp 2 (by omega) (by omega) (by omega)
  rintro (h | h | h)
  · rw [div_eq_one_iff_eq hv] at h
    exact h1 (sub_eq_zero.mpr h)
  · rw [div_eq_div_iff hv h2] at h
    exact h32 (by linear_combination h)
  · rw [div_eq_iff hv] at h
    exact h3 (by linear_combination h)

private lemma quadRes_ne_quadNonRes {p : ℕ} [NeZero p] {u v : ZMod p}
    (hu : u ∈ quadRes p) (hv : v ∈ quadNonRes p) : u ≠ v :=
  fun h ↦ Finset.disjoint_left.mp disjoint_quadRes_quadNonRes hu (h ▸ hv)

private lemma neg_mem_quadNonRes_of_mem_quadRes {p : ℕ} [Fact p.Prime] (hp : p % 24 = 7)
    {a : ZMod p} (ha : a ∈ quadRes p) : -a ∈ quadNonRes p := by
  rw [mem_quadRes_iff_quadraticChar] at ha
  rw [mem_quadNonRes_iff_quadraticChar, quadraticChar_neg_of_mod24 hp, ha]

private lemma two_mul_mem_quadRes_of_mem_quadRes {p : ℕ} [Fact p.Prime] (hp : p % 24 = 7)
    {a : ZMod p} (ha : a ∈ quadRes p) : 2 * a ∈ quadRes p := by
  rw [mem_quadRes_iff_quadraticChar] at ha ⊢
  rw [map_mul, quadraticChar_two_of_mod24 hp, ha, mul_one]

private lemma four_mul_mem_quadRes_of_mem_quadRes {p : ℕ} [Fact p.Prime] (hp : p % 24 = 7)
    {a : ZMod p} (ha : a ∈ quadRes p) : 4 * a ∈ quadRes p := by
  have h4 : (4 : ZMod p) * a = 2 * (2 * a) := by ring
  rw [h4]
  exact two_mul_mem_quadRes_of_mem_quadRes hp (two_mul_mem_quadRes_of_mem_quadRes hp ha)

private lemma six_mul_mem_quadNonRes_of_mem_quadRes {p : ℕ} [Fact p.Prime] (hp : p % 24 = 7)
    {a : ZMod p} (ha : a ∈ quadRes p) : 6 * a ∈ quadNonRes p := by
  rw [mem_quadRes_iff_quadraticChar] at ha
  rw [mem_quadNonRes_iff_quadraticChar, show (6 : ZMod p) * a = 2 * 3 * a by ring,
    map_mul, map_mul, quadraticChar_two_of_mod24 hp, quadraticChar_three_of_mod24 hp, ha]
  norm_num

private lemma two_div_three_mul_mem_quadNonRes_of_mem_quadRes {p : ℕ} [Fact p.Prime]
    (hp : p % 24 = 7) {a : ZMod p} (ha : a ∈ quadRes p) : 2 * a / 3 ∈ quadNonRes p := by
  rw [mem_quadRes_iff_quadraticChar] at ha
  rw [mem_quadNonRes_iff_quadraticChar, quadraticChar_div_eq, map_mul,
    quadraticChar_two_of_mod24 hp, quadraticChar_three_of_mod24 hp, ha]
  norm_num

private lemma three_mul_mem_quadRes_of_mem_quadNonRes {p : ℕ} [Fact p.Prime] (hp : p % 24 = 7)
    {b : ZMod p} (hb : b ∈ quadNonRes p) : 3 * b ∈ quadRes p := by
  rw [mem_quadNonRes_iff_quadraticChar] at hb
  rw [mem_quadRes_iff_quadraticChar, map_mul, quadraticChar_three_of_mod24 hp, hb]
  norm_num

private lemma three_half_mul_mem_quadRes_of_mem_quadNonRes {p : ℕ} [Fact p.Prime]
    (hp : p % 24 = 7) {b : ZMod p} (hb : b ∈ quadNonRes p) : 3 * b / 2 ∈ quadRes p := by
  rw [mem_quadNonRes_iff_quadraticChar] at hb
  rw [mem_quadRes_iff_quadraticChar, quadraticChar_div_eq, map_mul,
    quadraticChar_three_of_mod24 hp, quadraticChar_two_of_mod24 hp, hb]
  norm_num

private lemma mem_of_two_points {p : ℕ} {S : Finset (Fin 3 → ZMod p)}
    {c d u v : Fin 3 → ZMod p} (hall : ∀ t : ZMod p, c + t • d ∈ S)
    (hu : ∃ t : ZMod p, c + t • d = u) (hv : ∃ t : ZMod p, c + t • d = v) (k : ZMod p) :
    u + k • (v - u) ∈ S := by
  rcases hu with ⟨t₀, rfl⟩; rcases hv with ⟨t₁, rfl⟩
  have heq : c + t₀ • d + k • (c + t₁ • d - (c + t₀ • d)) =
      c + (t₀ + k * (t₁ - t₀)) • d := by
    ext i; simp [smul_eq_mul]; ring
  rw [heq]; exact hall _

private lemma no_ap_thd_step_zero_aux {p : ℕ} [Fact p.Prime] (hp : p % 24 = 7)
    {c d : Fin 3 → ZMod p} (hall : ∀ t : ZMod p, c + t • d ∈ mod24Set p)
    (hd0 : d 0 = 0) (hd1 : d 1 ≠ 0) (hd2 : d 2 = 0) : False := by
  have h0 : ![c 0, 0, c 2] ∈ mod24Set p := by
    have heq : c + (-c 1 / d 1) • d = ![c 0, 0, c 2] := by
      ext i; fin_cases i <;> simp [hd0, hd2, smul_eq_mul, div_mul_cancel₀ _ hd1]
    exact heq ▸ hall (-c 1 / d 1)
  rcases (snd_eq_zero_mem_mod24Set_iff hp).mp h0 with ⟨_, hc0⟩ | ⟨hb, hc0 | hc0⟩
  · have heq : c + ((c 2 - c 1) / d 1) • d = ![c 2, c 2, c 2] := by
      ext i; fin_cases i <;> simp [hc0, hd0, hd2, smul_eq_mul, div_mul_cancel₀ _ hd1]
    exact diag_notMem_mod24Set (c 2) (heq ▸ hall _)
  · have heq : c + ((3 * c 2 / 2 - c 1) / d 1) • d = ![3 * c 2 / 2, 3 * c 2 / 2, c 2] := by
      ext i; fin_cases i <;> simp [hc0, hd0, hd2, smul_eq_mul, div_mul_cancel₀ _ hd1]
    exact three_half_diag_notMem_mod24Set hb (heq ▸ hall _)
  · have heq : c + ((-3 * c 2 / 2 - c 1) / d 1) • d = ![3 * c 2, -3 * c 2 / 2, c 2] := by
      ext i; fin_cases i <;> simp [hc0, hd0, hd2, smul_eq_mul, div_mul_cancel₀ _ hd1]
    exact skew1_notMem_mod24Set hb (heq ▸ hall _)

private lemma no_ap_thd_step_zero {p : ℕ} [Fact p.Prime] (hp : p % 24 = 7)
    {c d : Fin 3 → ZMod p} (hall : ∀ t : ZMod p, c + t • d ∈ mod24Set p)
    (hd : d ≠ 0) (hd2 : d 2 = 0) : False := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    simpa using small_natCast_ne_zero hp 2 (by omega) (by omega) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by
    simpa using small_natCast_ne_zero hp 3 (by omega) (by omega) (by omega)
  by_cases hd0 : d 0 = 0
  · have hd1 : d 1 ≠ 0 := fun hd1 ↦ hd (by ext i; fin_cases i <;> assumption)
    exact no_ap_thd_step_zero_aux hp hall hd0 hd1 hd2
  · by_cases hd1 : d 1 = 0
    · exact no_ap_thd_step_zero_aux (c := swap12 c) (d := swap12 d) hp
        (fun t ↦ by rw [← swap12_ap, swap12_mem_mod24Set_iff]; exact hall t) hd1 hd0 hd2
    · have hu_eq : c + (-c 1 / d 1) • d = ![c 0 - c 1 / d 1 * d 0, 0, c 2] := by
        ext i; fin_cases i <;> simp [hd2, smul_eq_mul, div_mul_cancel₀ _ hd1]; ring
      have hv_eq : c + (-c 0 / d 0) • d = ![0, c 1 - c 0 / d 0 * d 1, c 2] := by
        ext i; fin_cases i <;> simp [hd2, smul_eq_mul, div_mul_cancel₀ _ hd0]; ring
      have hu := (snd_eq_zero_mem_mod24Set_iff hp).mp (hu_eq ▸ hall (-c 1 / d 1))
      have hv := (fst_eq_zero_mem_mod24Set_iff hp).mp (hv_eq ▸ hall (-c 0 / d 0))
      rcases quad_trichotomy (c 2) with hc2 | hc2 | hc2
      · rw [hc2] at hu; simp at hu
      · have hB : c 2 ∉ quadNonRes p := Finset.disjoint_left.mp disjoint_quadRes_quadNonRes hc2
        have hu' : c 0 - c 1 / d 1 * d 0 = c 2 := by simpa [hc2, hB] using hu
        have hv' : c 1 - c 0 / d 0 * d 1 = c 2 := by simpa [hc2, hB] using hv
        have hmid := mem_of_two_points hall ⟨-c 1 / d 1, hu_eq.trans (by rw [hu'])⟩
          ⟨-c 0 / d 0, hv_eq.trans (by rw [hv'])⟩ (1 / 2)
        have hpt : ![c 2, 0, c 2] + (1 / 2 : ZMod p) • (![0, c 2, c 2] - ![c 2, 0, c 2]) =
            ![c 2 / 2, c 2 / 2, c 2] := by
          ext i; fin_cases i <;> simp [smul_eq_mul] <;> field_simp; ring
        exact half_diag_notMem_mod24Set hc2 (hpt ▸ hmid)
      · have hA : c 2 ∉ quadRes p := Finset.disjoint_right.mp disjoint_quadRes_quadNonRes hc2
        have hu' : c 0 - c 1 / d 1 * d 0 = 3 * c 2 / 2 ∨ c 0 - c 1 / d 1 * d 0 = 3 * c 2 := by
          simpa [hc2, hA] using hu
        have hv' : c 1 - c 0 / d 0 * d 1 = 3 * c 2 / 2 ∨ c 1 - c 0 / d 0 * d 1 = 3 * c 2 := by
          simpa [hc2, hA] using hv
        rcases hu' with hu1 | hu2 <;> rcases hv' with hv1 | hv2
        · have hmid := mem_of_two_points hall ⟨-c 1 / d 1, hu_eq.trans (by rw [hu1])⟩
            ⟨-c 0 / d 0, hv_eq.trans (by rw [hv1])⟩ 2
          have hpt : ![3 * c 2 / 2, 0, c 2] + (2 : ZMod p) •
              (![0, 3 * c 2 / 2, c 2] - ![3 * c 2 / 2, 0, c 2]) =
              ![-3 * c 2 / 2, 3 * c 2, c 2] := by
            ext i; fin_cases i <;> simp [smul_eq_mul] <;> field_simp; ring
          exact skew2_notMem_mod24Set hc2 (hpt ▸ hmid)
        · have hmid := mem_of_two_points hall ⟨-c 1 / d 1, hu_eq.trans (by rw [hu1])⟩
            ⟨-c 0 / d 0, hv_eq.trans (by rw [hv2])⟩ (1 / 3)
          have hpt : ![3 * c 2 / 2, 0, c 2] + (1 / 3 : ZMod p) •
              (![0, 3 * c 2, c 2] - ![3 * c 2 / 2, 0, c 2]) = ![c 2, c 2, c 2] := by
            ext i; fin_cases i <;> simp [smul_eq_mul] <;> field_simp; ring
          exact diag_notMem_mod24Set (c 2) (hpt ▸ hmid)
        · have hmid := mem_of_two_points hall ⟨-c 1 / d 1, hu_eq.trans (by rw [hu2])⟩
            ⟨-c 0 / d 0, hv_eq.trans (by rw [hv1])⟩ (2 / 3)
          have hpt : ![3 * c 2, 0, c 2] + (2 / 3 : ZMod p) •
              (![0, 3 * c 2 / 2, c 2] - ![3 * c 2, 0, c 2]) = ![c 2, c 2, c 2] := by
            ext i; fin_cases i <;> simp [smul_eq_mul] <;> field_simp; ring
          exact diag_notMem_mod24Set (c 2) (hpt ▸ hmid)
        · have hmid := mem_of_two_points hall ⟨-c 1 / d 1, hu_eq.trans (by rw [hu2])⟩
            ⟨-c 0 / d 0, hv_eq.trans (by rw [hv2])⟩ (1 / 2)
          have hpt : ![3 * c 2, 0, c 2] + (1 / 2 : ZMod p) •
              (![0, 3 * c 2, c 2] - ![3 * c 2, 0, c 2]) =
              ![3 * c 2 / 2, 3 * c 2 / 2, c 2] := by
            ext i; fin_cases i <;> simp [smul_eq_mul] <;> field_simp; ring
          exact three_half_diag_notMem_mod24Set hc2 (hpt ▸ hmid)

private lemma vec3_add_smul_sub_eq {α : Type*} [CommRing α]
    {a₀ a₁ a₂ b₀ b₁ b₂ k c₀ c₁ c₂ : α}
    (h0 : a₀ + k * (b₀ - a₀) = c₀)
    (h1 : a₁ + k * (b₁ - a₁) = c₁)
    (h2 : a₂ + k * (b₂ - a₂) = c₂) :
    ![a₀, a₁, a₂] + k • (![b₀, b₁, b₂] - ![a₀, a₁, a₂]) = ![c₀, c₁, c₂] := by
  ext i; fin_cases i
  · simpa [smul_eq_mul] using h0
  · simpa [smul_eq_mul] using h1
  · simpa [smul_eq_mul] using h2

private lemma no_line_diag_zero_fst_zero {p : ℕ} [Fact p.Prime] (hp : p % 24 = 7)
    {b y z : ZMod p} (hb : b ∈ quadNonRes p) (hv : ![0, y, z] ∈ mod24Set p)
    (hline : ∀ k : ZMod p, ![b, b, 0] + k • (![0, y, z] - ![b, b, 0]) ∈ mod24Set p) :
    False := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    simpa using small_natCast_ne_zero hp 2 (by omega) (by omega) (by omega)
  have h4 : (4 : ZMod p) ≠ 0 := by
    simpa using small_natCast_ne_zero hp 4 (by omega) (by omega) (by omega)
  have h5 : (5 : ZMod p) ≠ 0 := by
    simpa using small_natCast_ne_zero hp 5 (by omega) (by omega) (by omega)
  have h6 : (6 : ZMod p) ≠ 0 := by
    simpa using small_natCast_ne_zero hp 6 (by omega) (by omega) (by omega)
  have h9 : (9 : ZMod p) ≠ 0 := by
    simpa using small_natCast_ne_zero hp 9 (by omega) (by omega) (by omega)
  have h12 : (12 : ZMod p) ≠ 0 := by
    simpa using small_natCast_ne_zero hp 12 (by omega) (by omega) (by omega)
  rcases (fst_eq_zero_mem_mod24Set_iff hp).mp hv with ⟨ha, hy⟩ | ⟨hb', hy | hy⟩
  · rw [hy] at hline
    have hba : b - z ≠ 0 := sub_ne_zero.mpr (quadRes_ne_quadNonRes ha hb).symm
    let w := z * b / (b - z)
    have hpt : ![b, b, 0] + (b / (b - z)) • (![0, z, z] - ![b, b, 0]) =
        ![((-1 : ZMod p) / 1) * w, 0, w] :=
      vec3_add_smul_sub_eq (by dsimp only [w]; field_simp; ring)
        (by field_simp; ring) (by dsimp only [w]; field_simp; ring)
    refine ne_boundary_ratios_div (u := -1) (v := 1) hp one_ne_zero
      (by norm_num; exact h2) (by norm_num; exact h5) (by norm_num; exact h4) ?_
    exact ratio_of_snd_zero_mem_mod24Set hp (hpt ▸ hline (b / (b - z)))
  · rw [hy] at hline
    have hbb : 2 * b - 3 * z ≠ 0 := by
      intro h
      apply quadRes_ne_quadNonRes (three_half_mul_mem_quadRes_of_mem_quadNonRes hp hb') hb
      rw [div_eq_iff h2]; linear_combination -h
    let w := 2 * b * z / (2 * b - 3 * z)
    have hpt : ![b, b, 0] + (2 * b / (2 * b - 3 * z)) • (![0, 3 * z / 2, z] - ![b, b, 0]) =
        ![((-3 : ZMod p) / 2) * w, 0, w] :=
      vec3_add_smul_sub_eq
        (by dsimp only [w]
            have hinv : (2 * b - 3 * z) * (2 * b - 3 * z)⁻¹ = 1 := mul_inv_cancel₀ hbb
            have hinv2 : (2 : ZMod p) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
            calc b + 2 * b / (2 * b - 3 * z) * (0 - b)
                = b * ((2 * b - 3 * z) * (2 * b - 3 * z)⁻¹) -
                    2 * b ^ 2 * (2 * b - 3 * z)⁻¹ := by
                  rw [hinv, mul_one]; simp only [div_eq_mul_inv]; ring
              _ = -(3 * b * z * (2 * b - 3 * z)⁻¹) := by ring
              _ = -(2 * 2⁻¹) * (3 * b * z * (2 * b - 3 * z)⁻¹) := by rw [hinv2, neg_mul, one_mul]
              _ = -3 / 2 * (2 * b * z / (2 * b - 3 * z)) := by
                  simp only [div_eq_mul_inv]; ring)
        (by have hinv : (2 * b - 3 * z) * (2 * b - 3 * z)⁻¹ = 1 := mul_inv_cancel₀ hbb
            have hinv2 : (2 : ZMod p) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
            calc b + 2 * b / (2 * b - 3 * z) * (3 * z / 2 - b)
                = b * ((2 * b - 3 * z) * (2 * b - 3 * z)⁻¹) +
                  (3 * b * z * (2 * 2⁻¹) - 2 * b ^ 2) * (2 * b - 3 * z)⁻¹ := by
                    rw [hinv, mul_one]; simp only [div_eq_mul_inv]; ring
              _ = b * ((2 * b - 3 * z) * (2 * b - 3 * z)⁻¹) +
                  (3 * b * z * 1 - 2 * b ^ 2) * (2 * b - 3 * z)⁻¹ := by rw [hinv2]
              _ = b * (2 * b - 3 * z) * (2 * b - 3 * z)⁻¹ +
                  (3 * b * z - 2 * b ^ 2) * (2 * b - 3 * z)⁻¹ := by ring
              _ = (b * (2 * b - 3 * z) + (3 * b * z - 2 * b ^ 2)) * (2 * b - 3 * z)⁻¹ := by ring
              _ = 0 := by ring)
        (by dsimp only [w]; ring)
    refine ne_boundary_ratios_div (u := -3) (v := 2) hp h2
      (by norm_num; exact h5) (by norm_num; exact h12) (by norm_num; exact h9) ?_
    exact ratio_of_snd_zero_mem_mod24Set hp (hpt ▸ hline (2 * b / (2 * b - 3 * z)))
  · rw [hy] at hline
    have hbb : b - 3 * z ≠ 0 :=
      sub_ne_zero.mpr (quadRes_ne_quadNonRes (three_mul_mem_quadRes_of_mem_quadNonRes hp hb')
        hb).symm
    let w := b * z / (b - 3 * z)
    have hpt : ![b, b, 0] + (b / (b - 3 * z)) • (![0, 3 * z, z] - ![b, b, 0]) =
        ![((-3 : ZMod p) / 1) * w, 0, w] :=
      vec3_add_smul_sub_eq (by dsimp only [w]; field_simp; ring)
        (by field_simp; ring) (by dsimp only [w]; ring)
    refine ne_boundary_ratios_div (u := -3) (v := 1) hp one_ne_zero
      (by norm_num; exact h4) (by norm_num; exact h9) (by norm_num; exact h6) ?_
    exact ratio_of_snd_zero_mem_mod24Set hp (hpt ▸ hline (b / (b - 3 * z)))

private lemma no_line_skew_zero {p : ℕ} [Fact p.Prime] (hp : p % 24 = 7)
    {a : ZMod p} (ha : a ∈ quadRes p) {c d : Fin 3 → ZMod p}
    (hall : ∀ t : ZMod p, c + t • d ∈ mod24Set p)
    (hu : ∃ t : ZMod p, c + t • d = ![2 * a, -a, 0]) (hd01 : d 0 ≠ 0 ∨ d 1 ≠ 0) :
    False := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    simpa using small_natCast_ne_zero hp 2 (by omega) (by omega) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by
    simpa using small_natCast_ne_zero hp 3 (by omega) (by omega) (by omega)
  have h4 : (4 : ZMod p) ≠ 0 := by
    simpa using small_natCast_ne_zero hp 4 (by omega) (by omega) (by omega)
  have h5 : (5 : ZMod p) ≠ 0 := by
    simpa using small_natCast_ne_zero hp 5 (by omega) (by omega) (by omega)
  have h6 : (6 : ZMod p) ≠ 0 := by
    simpa using small_natCast_ne_zero hp 6 (by omega) (by omega) (by omega)
  have h9 : (9 : ZMod p) ≠ 0 := by
    simpa using small_natCast_ne_zero hp 9 (by omega) (by omega) (by omega)
  have ha0 : a ≠ 0 := (mem_quadRes_iff.mp ha).1
  rcases hd01 with hd0 | hd1
  · let y := c 1 - c 0 / d 0 * d 1
    let z := c 2 - c 0 / d 0 * d 2
    have hv_eq : c + (-c 0 / d 0) • d = ![0, y, z] := by
      ext i; fin_cases i
      · simp [smul_eq_mul, div_mul_cancel₀ _ hd0]
      · simp [y, smul_eq_mul]; ring
      · simp [z, smul_eq_mul]; ring
    have hline : ∀ k : ZMod p, ![2 * a, -a, 0] + k • (![0, y, z] - ![2 * a, -a, 0]) ∈
        mod24Set p := mem_of_two_points hall hu ⟨-c 0 / d 0, hv_eq⟩
    rcases (fst_eq_zero_mem_mod24Set_iff hp).mp (hv_eq ▸ hall (-c 0 / d 0)) with
      ⟨hzA, hy⟩ | ⟨hzB, hy | hy⟩
    · rw [hy] at hline
      have hden : a + z ≠ 0 := by
        intro h
        exact quadRes_ne_quadNonRes hzA (neg_mem_quadNonRes_of_mem_quadRes hp ha)
          (eq_neg_of_add_eq_zero_right h)
      let w := a * z / (a + z)
      have hpt : ![2 * a, -a, 0] + (a / (a + z)) • (![0, z, z] - ![2 * a, -a, 0]) =
          ![((2 : ZMod p) / 1) * w, 0, w] :=
        vec3_add_smul_sub_eq (by dsimp only [w]; field_simp; ring)
          (by field_simp; ring) (by dsimp only [w]; ring)
      refine ne_boundary_ratios_div (u := 2) (v := 1) hp one_ne_zero (by norm_num)
        (by norm_num) (by norm_num) ?_
      exact ratio_of_snd_zero_mem_mod24Set hp (hpt ▸ hline (a / (a + z)))
    · rw [hy] at hline
      by_cases hcase : z + 2 * a = 0
      · have hz_eq : z = -2 * a := by linear_combination hcase
        have hpt : ![2 * a, -a, 0] + (-1 / 2 : ZMod p) •
            (![0, 3 * z / 2, z] - ![2 * a, -a, 0]) = ![3 * a, 0, a] := by
          rw [hz_eq]
          exact vec3_add_smul_sub_eq (by field_simp; ring) (by field_simp; ring)
            (by field_simp; ring)
        have hB : a ∉ quadNonRes p := Finset.disjoint_left.mp disjoint_quadRes_quadNonRes ha
        have h3a : 3 * a = a := by
          rcases (snd_eq_zero_mem_mod24Set_iff hp).mp (hpt ▸ hline (-1 / 2)) with
            ⟨-, h⟩ | ⟨hb, -⟩
          · exact h
          · exact False.elim (hB hb)
        exact ha0 (mul_left_cancel₀ h2 (by linear_combination h3a))
      · let w := 2 * a * z / (z + 2 * a)
        have hpt : ![2 * a, -a, 0] + (2 * a / (z + 2 * a)) •
            (![0, 3 * z / 2, z] - ![2 * a, -a, 0]) = ![w, w, w] :=
          vec3_add_smul_sub_eq (by dsimp only [w]; field_simp; ring)
            (by dsimp only [w]; rw [div_eq_mul_inv (3 * z) 2, div_eq_mul_inv, div_eq_mul_inv]
                have hinv2 : (2 : ZMod p) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
                have hinvz : (z + 2 * a) * (z + 2 * a)⁻¹ = 1 := mul_inv_cancel₀ hcase
                calc -a + 2 * a * (z + 2 * a)⁻¹ * (3 * z * 2⁻¹ - -a)
                    = -a * ((z + 2 * a) * (z + 2 * a)⁻¹) +
                        2 * a * (z + 2 * a)⁻¹ * (3 * z * 2⁻¹ - -a) := by rw [hinvz, mul_one]
                  _ = (-a * (z + 2 * a) + (3 * (2 * 2⁻¹) * a * z + 2 * a ^ 2)) *
                        (z + 2 * a)⁻¹ := by ring
                  _ = (-a * (z + 2 * a) + (3 * 1 * a * z + 2 * a ^ 2)) *
                        (z + 2 * a)⁻¹ := by rw [hinv2]
                  _ = 2 * a * z * (z + 2 * a)⁻¹ := by ring)
            (by dsimp only [w]; ring)
        exact diag_notMem_mod24Set w (hpt ▸ hline (2 * a / (z + 2 * a)))
    · rw [hy] at hline
      have hden : a + 3 * z ≠ 0 := by
        intro h
        exact quadRes_ne_quadNonRes (three_mul_mem_quadRes_of_mem_quadNonRes hp hzB)
          (neg_mem_quadNonRes_of_mem_quadRes hp ha) (eq_neg_of_add_eq_zero_right h)
      let w := a * z / (a + 3 * z)
      have hpt : ![2 * a, -a, 0] + (a / (a + 3 * z)) • (![0, 3 * z, z] - ![2 * a, -a, 0]) =
          ![((6 : ZMod p) / 1) * w, 0, w] :=
        vec3_add_smul_sub_eq (by dsimp only [w]; field_simp; ring)
          (by field_simp; ring) (by dsimp only [w]; ring)
      refine ne_boundary_ratios_div (u := 6) (v := 1) hp one_ne_zero (by norm_num; exact h5)
        (by norm_num; exact h9) (by norm_num; exact h3) ?_
      exact ratio_of_snd_zero_mem_mod24Set hp (hpt ▸ hline (a / (a + 3 * z)))
  · let x := c 0 - c 1 / d 1 * d 0
    let z := c 2 - c 1 / d 1 * d 2
    have hv_eq : c + (-c 1 / d 1) • d = ![x, 0, z] := by
      ext i; fin_cases i
      · simp [x, smul_eq_mul]; ring
      · simp [smul_eq_mul, div_mul_cancel₀ _ hd1]
      · simp [z, smul_eq_mul]; ring
    have hline : ∀ k : ZMod p, ![2 * a, -a, 0] + k • (![x, 0, z] - ![2 * a, -a, 0]) ∈
        mod24Set p := mem_of_two_points hall hu ⟨-c 1 / d 1, hv_eq⟩
    rcases (snd_eq_zero_mem_mod24Set_iff hp).mp (hv_eq ▸ hall (-c 1 / d 1)) with
      ⟨_, hx⟩ | ⟨hzB, hx | hx⟩
    · rw [hx] at hline
      by_cases hcase : z = 2 * a
      · have hpt : ![2 * a, -a, 0] + (3 : ZMod p) • (![z, 0, z] - ![2 * a, -a, 0]) =
            ![(6 * a) / 3, (6 * a) / 3, 6 * a] := by
          rw [hcase]
          exact vec3_add_smul_sub_eq (by field_simp; ring) (by field_simp; ring) (by ring)
        exact third_diag_notMem_mod24Set (six_mul_mem_quadNonRes_of_mem_quadRes hp ha)
          (hpt ▸ hline 3)
      · have hden : 2 * a - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hcase)
        let w := 2 * a * z / (2 * a - z)
        have hpt : ![2 * a, -a, 0] + (2 * a / (2 * a - z)) • (![z, 0, z] - ![2 * a, -a, 0]) =
            ![0, ((1 : ZMod p) / 2) * w, w] :=
          vec3_add_smul_sub_eq (by field_simp; ring)
            (by dsimp only [w]
                have hinv : (2 * a - z) * (2 * a - z)⁻¹ = 1 := mul_inv_cancel₀ hden
                have hinv2 : (2 : ZMod p) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
                calc -a + 2 * a / (2 * a - z) * (0 - -a)
                    = -a * ((2 * a - z) * (2 * a - z)⁻¹) +
                        2 * a ^ 2 * (2 * a - z)⁻¹ := by
                      rw [hinv, mul_one]; simp only [div_eq_mul_inv]; ring
                  _ = (2 * 2⁻¹) * (a * z * (2 * a - z)⁻¹) := by rw [hinv2, one_mul]; ring
                  _ = 1 / 2 * (2 * a * z / (2 * a - z)) := by
                      simp only [div_eq_mul_inv]; ring)
            (by dsimp only [w]; ring)
        refine ne_boundary_ratios_div (u := 1) (v := 2) hp h2 (by norm_num)
          (by norm_num; exact h4) (by norm_num; exact h5) ?_
        exact ratio_of_fst_zero_mem_mod24Set hp (hpt ▸ hline (2 * a / (2 * a - z)))
    · rw [hx] at hline
      by_cases hcase : 4 * a - 3 * z = 0
      · have h3z : 3 * z = 4 * a := (sub_eq_zero.mp hcase).symm
        have h3z2 : 3 * z / 2 = 2 * a := by
          rw [h3z]; rw [show (4 : ZMod p) * a = 2 * (2 * a) by ring, mul_div_cancel_left₀ _ h2]
        have hpt : ![2 * a, -a, 0] + (3 : ZMod p) • (![3 * z / 2, 0, z] - ![2 * a, -a, 0]) =
            ![(4 * a) / 2, (4 * a) / 2, 4 * a] := by
          rw [h3z2]
          exact vec3_add_smul_sub_eq
            (by rw [show (4 : ZMod p) * a = 2 * (2 * a) by ring, mul_div_cancel_left₀ _ h2]; ring)
            (by rw [show (4 : ZMod p) * a = 2 * (2 * a) by ring, mul_div_cancel_left₀ _ h2]; ring)
            (by linear_combination h3z)
        exact half_diag_notMem_mod24Set (four_mul_mem_quadRes_of_mem_quadRes hp ha)
          (hpt ▸ hline 3)
      · let w := 4 * a * z / (4 * a - 3 * z)
        have hpt : ![2 * a, -a, 0] + (4 * a / (4 * a - 3 * z)) •
            (![3 * z / 2, 0, z] - ![2 * a, -a, 0]) = ![0, ((3 : ZMod p) / 4) * w, w] :=
          vec3_add_smul_sub_eq
            (by have hinv : (4 * a - 3 * z) * (4 * a - 3 * z)⁻¹ = 1 := mul_inv_cancel₀ hcase
                have hinv2 : (2 : ZMod p) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
                calc 2 * a + 4 * a / (4 * a - 3 * z) * (3 * z / 2 - 2 * a)
                    = (2 * a * ((4 * a - 3 * z) * (4 * a - 3 * z)⁻¹) +
                        (3 * (2 * 2⁻¹) * (2 * a * z) - 8 * a ^ 2) * (4 * a - 3 * z)⁻¹) := by
                      rw [hinv, mul_one]; simp only [div_eq_mul_inv]; ring
                  _ = (2 * a * ((4 * a - 3 * z) * (4 * a - 3 * z)⁻¹) +
                        (3 * 1 * (2 * a * z) - 8 * a ^ 2) * (4 * a - 3 * z)⁻¹) := by rw [hinv2]
                  _ = 0 := by ring)
            (by dsimp only [w]
                have hinv : (4 * a - 3 * z) * (4 * a - 3 * z)⁻¹ = 1 := mul_inv_cancel₀ hcase
                have hinv4 : (4 : ZMod p) * 4⁻¹ = 1 := mul_inv_cancel₀ h4
                calc -a + 4 * a / (4 * a - 3 * z) * (0 - -a)
                    = (-a * ((4 * a - 3 * z) * (4 * a - 3 * z)⁻¹) +
                        4 * a ^ 2 * (4 * a - 3 * z)⁻¹) := by
                      rw [hinv, mul_one]; simp only [div_eq_mul_inv]; ring
                  _ = 3 * a * z * (4 * a - 3 * z)⁻¹ := by ring
                  _ = (4 * 4⁻¹) * (3 * a * z * (4 * a - 3 * z)⁻¹) := by rw [hinv4, one_mul]
                  _ = 3 / 4 * (4 * a * z / (4 * a - 3 * z)) := by
                        simp only [div_eq_mul_inv]; ring)
            (by dsimp only [w]; ring)
        refine ne_boundary_ratios_div (u := 3) (v := 4) hp h4 (by norm_num)
          (by norm_num; exact h6) (by norm_num; exact h9) ?_
        exact ratio_of_fst_zero_mem_mod24Set hp (hpt ▸ hline (4 * a / (4 * a - 3 * z)))
    · rw [hx] at hline
      have hden : a - z ≠ 0 := sub_ne_zero.mpr (quadRes_ne_quadNonRes ha hzB)
      let w := a * z / (a - z)
      have hpt : ![2 * a, -a, 0] + (a / (a - z)) • (![3 * z, 0, z] - ![2 * a, -a, 0]) =
          ![w, w, w] :=
        vec3_add_smul_sub_eq (by dsimp only [w]; field_simp; ring)
          (by dsimp only [w]; field_simp; ring) (by dsimp only [w]; ring)
      exact diag_notMem_mod24Set w (hpt ▸ hline (a / (a - z)))

/-- For prime $p \equiv 7 \pmod{24}$, the explicit set `mod24Set p` is $p$-progression-free. -/
theorem isAPFree_mod24Set {p : ℕ} [Fact p.Prime] (hp : p % 24 = 7) :
    IsAPFree p (mod24Set p : Set (Fin 3 → ZMod p)) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    simpa using small_natCast_ne_zero hp 2 (by omega) (by omega) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by
    simpa using small_natCast_ne_zero hp 3 (by omega) (by omega) (by omega)
  rw [isAPFree_iff]
  intro c d hd hall_fin
  have hall : ∀ t : ZMod p, c + t • d ∈ mod24Set p := fun t ↦ by
    have ht := hall_fin ⟨t.val, t.val_lt⟩
    simpa [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val] using ht
  by_cases hd2 : d 2 = 0
  · exact no_ap_thd_step_zero hp hall hd hd2
  · let t₀ : ZMod p := -c 2 / d 2
    let u : Fin 3 → ZMod p := c + t₀ • d
    have hu2 : u 2 = 0 := by simp [u, t₀, smul_eq_mul, div_mul_cancel₀ _ hd2]
    have hu_mem : u ∈ mod24Set p := hall t₀
    by_cases hd01 : d 0 = 0 ∧ d 1 = 0
    · rcases (mem_mod24Set_of_thd_eq_zero hu2).mp hu_mem with
        ⟨h01, _⟩ | ⟨a, ha, h0, h1⟩ | ⟨a, ha, h0, h1⟩
      · have hc0 : u 0 = c 0 := by simp [u, hd01.1]
        have hc1 : u 1 = c 1 := by simp [u, hd01.2]
        have hpt : c + ((u 0 - c 2) / d 2) • d = ![u 0, u 0, u 0] := by
          ext i; fin_cases i
          · simp [hc0, hd01.1]
          · simp [← hc1, ← h01, hd01.2]
          · simp [smul_eq_mul, div_mul_cancel₀ _ hd2]
        exact diag_notMem_mod24Set (u 0) (hpt ▸ hall _)
      · let b : ZMod p := 2 * a / 3
        have hb : b ∈ quadNonRes p := two_div_three_mul_mem_quadNonRes_of_mem_quadRes hp ha
        have hpt : c + ((b - c 2) / d 2) • d = ![3 * b, -3 * b / 2, b] := by
          ext i; fin_cases i
          · have hc0 : c 0 = 2 * a := by simpa [u, hd01.1] using h0
            simp [hc0, hd01.1, b]; field_simp
          · have hc1 : c 1 = -a := by simpa [u, hd01.2] using h1
            simp [hc1, hd01.2, b]; field_simp
          · simp [smul_eq_mul, div_mul_cancel₀ _ hd2]
        exact skew1_notMem_mod24Set hb (hpt ▸ hall _)
      · let b : ZMod p := 2 * a / 3
        have hb : b ∈ quadNonRes p := two_div_three_mul_mem_quadNonRes_of_mem_quadRes hp ha
        have hpt : c + ((b - c 2) / d 2) • d = ![-3 * b / 2, 3 * b, b] := by
          ext i; fin_cases i
          · have hc0 : c 0 = -a := by simpa [u, hd01.1] using h0
            simp [hc0, hd01.1, b]; field_simp
          · have hc1 : c 1 = 2 * a := by simpa [u, hd01.2] using h1
            simp [hc1, hd01.2, b]; field_simp
          · simp [smul_eq_mul, div_mul_cancel₀ _ hd2]
        exact skew2_notMem_mod24Set hb (hpt ▸ hall _)
    · have hd01' : d 0 ≠ 0 ∨ d 1 ≠ 0 := by tauto
      rcases (mem_mod24Set_of_thd_eq_zero hu2).mp hu_mem with
        ⟨h01, h0B⟩ | ⟨a, ha, h0, h1⟩ | ⟨a, ha, h0, h1⟩
      · have hu_eq : u = ![u 0, u 0, 0] := by
          ext i; fin_cases i <;> [rfl; exact h01.symm; exact hu2]
        rcases hd01' with hd0 | hd1
        · let y := c 1 - c 0 / d 0 * d 1
          let z := c 2 - c 0 / d 0 * d 2
          have hv_eq : c + (-c 0 / d 0) • d = ![0, y, z] := by
            ext i; fin_cases i
            · simp [smul_eq_mul, div_mul_cancel₀ _ hd0]
            · simp [y, smul_eq_mul]; ring
            · simp [z, smul_eq_mul]; ring
          exact no_line_diag_zero_fst_zero hp h0B (hv_eq ▸ hall (-c 0 / d 0))
            (mem_of_two_points hall ⟨t₀, hu_eq⟩ ⟨-c 0 / d 0, hv_eq⟩)
        · let x := c 0 - c 1 / d 1 * d 0
          let z := c 2 - c 1 / d 1 * d 2
          have hv_eq : swap12 c + (-c 1 / d 1) • swap12 d = ![0, x, z] := by
            ext i; fin_cases i
            · simp [swap12, smul_eq_mul, div_mul_cancel₀ _ hd1]
            · simp [swap12, x, smul_eq_mul]; ring
            · simp [swap12, z, smul_eq_mul]; ring
          have hall' : ∀ t : ZMod p, swap12 c + t • swap12 d ∈ mod24Set p := fun t ↦ by
            rw [← swap12_ap, swap12_mem_mod24Set_iff]; exact hall t
          have hu_eq' : swap12 c + t₀ • swap12 d = ![u 0, u 0, 0] := by
            rw [← swap12_ap]; change swap12 u = _; rw [hu_eq]
            ext i; fin_cases i <;> rfl
          exact no_line_diag_zero_fst_zero hp h0B (hv_eq ▸ hall' (-c 1 / d 1))
            (mem_of_two_points hall' ⟨t₀, hu_eq'⟩ ⟨-c 1 / d 1, hv_eq⟩)
      · have hu_eq : c + t₀ • d = ![2 * a, -a, 0] := by
          change u = _; ext i; fin_cases i <;> [exact h0; exact h1; exact hu2]
        exact no_line_skew_zero hp ha hall ⟨t₀, hu_eq⟩ hd01'
      · have hall' : ∀ t : ZMod p, swap12 c + t • swap12 d ∈ mod24Set p := fun t ↦ by
          rw [← swap12_ap, swap12_mem_mod24Set_iff]; exact hall t
        have hu_eq' : swap12 c + t₀ • swap12 d = ![2 * a, -a, 0] := by
          rw [← swap12_ap]; change swap12 u = _
          ext i; fin_cases i <;> [exact h1; exact h0; exact hu2]
        have hd01'' : (swap12 d) 0 ≠ 0 ∨ (swap12 d) 1 ≠ 0 := hd01'.symm
        exact no_line_skew_zero hp ha hall' ⟨t₀, hu_eq'⟩ hd01''

private noncomputable def thdFiber (p : ℕ) [Fact p.Prime] (z : ZMod p) :
    Finset (ZMod p × ZMod p) :=
  ((mod24Set p).filter (fun x ↦ x 2 = z)).image (fun x ↦ (x 0, x 1))

private lemma mem_thdFiber_iff {p : ℕ} [Fact p.Prime] {z : ZMod p} {q : ZMod p × ZMod p} :
    q ∈ thdFiber p z ↔ ![q.1, q.2, z] ∈ mod24Set p := by
  simp only [thdFiber, Finset.mem_image, Finset.mem_filter]
  refine ⟨?_, fun h ↦ ⟨![q.1, q.2, z], ⟨h, rfl⟩, rfl⟩⟩
  rintro ⟨x, ⟨hx, rfl⟩, hq⟩
  have hxeq : ![q.1, q.2, x 2] = x := by
    ext i; fin_cases i
    · exact (Prod.mk.inj hq).1.symm
    · exact (Prod.mk.inj hq).2.symm
    · rfl
  rwa [hxeq]

private lemma card_filter_thd_eq_card_thdFiber {p : ℕ} [Fact p.Prime] (z : ZMod p) :
    ((mod24Set p).filter (fun x ↦ x 2 = z)).card = (thdFiber p z).card := by
  symm
  refine Finset.card_image_of_injOn fun x₁ hx₁ x₂ hx₂ heq ↦ ?_
  rw [Finset.mem_coe, Finset.mem_filter] at hx₁ hx₂
  ext i; fin_cases i
  · exact (Prod.mk.inj heq).1
  · exact (Prod.mk.inj heq).2
  · exact hx₁.2.trans hx₂.2.symm

private lemma card_thdFiber_zero {p : ℕ} [Fact p.Prime] (hp : p % 24 = 7) :
    (thdFiber p 0).card = 3 * ((p - 1) / 2) := by
  let S₁ := (quadNonRes p).image (fun b ↦ (b, b))
  let S₂ := (quadRes p).image (fun a ↦ (2 * a, -a))
  let S₃ := (quadRes p).image (fun a ↦ (-a, 2 * a))
  have heq : thdFiber p 0 = S₁ ∪ (S₂ ∪ S₃) := by
    ext ⟨u, v⟩
    rw [mem_thdFiber_iff, mem_mod24Set_of_thd_eq_zero (x := ![u, v, 0]) rfl]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Finset.mem_union, Finset.mem_image,
      Prod.mk.injEq, S₁, S₂, S₃]
    refine or_congr ?_ (or_congr ?_ ?_)
    · exact ⟨fun ⟨huv, huB⟩ ↦ ⟨u, huB, rfl, huv⟩,
        fun ⟨b, hb, hbu, hbv⟩ ↦ ⟨hbu.symm.trans hbv, hbu ▸ hb⟩⟩
    · exact ⟨fun ⟨a, ha, hu, hv⟩ ↦ ⟨a, ha, hu.symm, hv.symm⟩,
        fun ⟨a, ha, hu, hv⟩ ↦ ⟨a, ha, hu.symm, hv.symm⟩⟩
    · exact ⟨fun ⟨a, ha, hu, hv⟩ ↦ ⟨a, ha, hu.symm, hv.symm⟩,
        fun ⟨a, ha, hu, hv⟩ ↦ ⟨a, ha, hu.symm, hv.symm⟩⟩
  have hdisj23 : Disjoint S₂ S₃ := by
    rw [Finset.disjoint_left]
    rintro ⟨u, v⟩ h2 h3
    obtain ⟨a₁, ha₁, heq1⟩ := Finset.mem_image.mp h2
    obtain ⟨a₂, ha₂, heq2⟩ := Finset.mem_image.mp h3
    exact quadRes_ne_quadNonRes (two_mul_mem_quadRes_of_mem_quadRes hp ha₁)
      (neg_mem_quadNonRes_of_mem_quadRes hp ha₂)
      ((Prod.mk.inj heq1).1.trans (Prod.mk.inj heq2).1.symm)
  have hdisj1 : Disjoint S₁ (S₂ ∪ S₃) := by
    rw [Finset.disjoint_left]
    rintro ⟨u, v⟩ h1 h23
    obtain ⟨b, hb, heqb⟩ := Finset.mem_image.mp h1
    rcases Finset.mem_union.mp h23 with h2 | h3
    · obtain ⟨a, ha, heqa⟩ := Finset.mem_image.mp h2
      exact quadRes_ne_quadNonRes (two_mul_mem_quadRes_of_mem_quadRes hp ha) hb
        ((Prod.mk.inj heqa).1.trans (Prod.mk.inj heqb).1.symm)
    · obtain ⟨a, ha, heqa⟩ := Finset.mem_image.mp h3
      exact quadRes_ne_quadNonRes (two_mul_mem_quadRes_of_mem_quadRes hp ha) hb
        ((Prod.mk.inj heqa).2.trans (Prod.mk.inj heqb).2.symm)
  have hc1 : S₁.card = (quadNonRes p).card :=
    Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1
  have hc2 : S₂.card = (quadRes p).card :=
    Finset.card_image_of_injective _ fun _ _ h ↦ neg_inj.mp (Prod.mk.inj h).2
  have hc3 : S₃.card = (quadRes p).card :=
    Finset.card_image_of_injective _ fun _ _ h ↦ neg_inj.mp (Prod.mk.inj h).1
  obtain ⟨hA, hB⟩ := card_quadRes_and_quadNonRes hp
  rw [heq, Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj23,
    hc1, hc2, hc3, hA, hB]
  omega

private lemma card_thdFiber_quadRes {p : ℕ} [Fact p.Prime] (hp : p % 24 = 7)
    {a : ZMod p} (ha : a ∈ quadRes p) :
    (thdFiber p a).card = (p - 1) ^ 2 := by
  have hp1 : 6 ≤ p - 1 := by omega
  have h2 : (2 : ZMod p) ≠ 0 := by
    simpa using small_natCast_ne_zero hp 2 (by omega) (by omega) (by omega)
  have ha0 : a ≠ 0 := (mem_quadRes_iff.mp ha).1
  have ha2 : a / 2 ≠ 0 := div_ne_zero ha0 h2
  let U : Finset (ZMod p) := Finset.univ.erase 0
  let R : Finset (ZMod p × ZMod p) := {(a, a), (a / 2, a / 2)}
  let E : Finset (ZMod p × ZMod p) := {(a, 0), (0, a)}
  have heq : thdFiber p a = ((U ×ˢ U) \ R) ∪ E := by
    ext ⟨u, v⟩
    rw [mem_thdFiber_iff, mem_mod24Set_of_thd_mem_quadRes ha]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Finset.mem_union, Finset.mem_sdiff, Finset.mem_product, Finset.mem_erase,
      Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, U, R, E]
    refine ⟨?_, ?_⟩
    · rintro ⟨hor | hor | hor, hn1, hn2⟩
      · exact Or.inl ⟨hor, not_or.mpr ⟨hn1, hn2⟩⟩
      · exact Or.inr (Or.inl hor)
      · exact Or.inr (Or.inr hor)
    · rintro (⟨huv, hn⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨Or.inl huv, (not_or.mp hn).1, (not_or.mp hn).2⟩
      · exact ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), fun ⟨_, h⟩ ↦ ha0 h.symm, fun ⟨_, h⟩ ↦ ha2 h.symm⟩
      · exact ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), fun ⟨h, _⟩ ↦ ha0 h.symm, fun ⟨h, _⟩ ↦ ha2 h.symm⟩
  have hR_sub : R ⊆ U ×ˢ U := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · simp [U, ha0]
    · rw [Finset.mem_singleton.mp hq]; simp [U, ha2]
  have hdisj : Disjoint ((U ×ˢ U) \ R) E := by
    rw [Finset.disjoint_right]
    rintro q hq hU
    have hUU := (Finset.mem_sdiff.mp hU).1
    rcases Finset.mem_insert.mp hq with rfl | hq
    · simp [U] at hUU
    · rw [Finset.mem_singleton.mp hq] at hUU; simp [U] at hUU
  have hR_card : R.card = 2 := by
    refine Finset.card_pair fun h ↦ ?_
    have h1 := (Prod.mk.inj h).1
    field_simp at h1
    exact one_ne_zero (by linear_combination h1)
  have hE_card : E.card = 2 := Finset.card_pair fun h ↦ ha0 (Prod.mk.inj h).1
  have hU_card : (U ×ˢ U).card = (p - 1) ^ 2 := by
    rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ 0),
      Finset.card_univ, ZMod.card p, sq]
  have hle : 2 ≤ (p - 1) ^ 2 := by nlinarith
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hR_sub,
    hU_card, hR_card, hE_card]
  omega

private lemma card_thdFiber_quadNonRes {p : ℕ} [Fact p.Prime] (hp : p % 24 = 7)
    {b : ZMod p} (hb : b ∈ quadNonRes p) :
    (thdFiber p b).card = if p = 7 then (p - 1) ^ 2 else (p - 1) ^ 2 - 1 := by
  have hp1 : 6 ≤ p - 1 := by omega
  have h2 : (2 : ZMod p) ≠ 0 := by
    simpa using small_natCast_ne_zero hp 2 (by omega) (by omega) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by
    simpa using small_natCast_ne_zero hp 3 (by omega) (by omega) (by omega)
  have hb0 : b ≠ 0 := (mem_quadNonRes_iff.mp hb).1
  have h3b : 3 * b ≠ 0 := mul_ne_zero h3 hb0
  have h3b2 : 3 * b / 2 ≠ 0 := div_ne_zero h3b h2
  have hb3 : b / 3 ≠ 0 := div_ne_zero hb0 h3
  have hm3b2 : -3 * b / 2 ≠ 0 := by
    rw [neg_mul, neg_div]
    exact neg_ne_zero.mpr h3b2
  let U : Finset (ZMod p) := Finset.univ.erase 0
  let R₄ : Finset (ZMod p × ZMod p) :=
    {(b, b), (3 * b / 2, 3 * b / 2), (3 * b, -3 * b / 2), (-3 * b / 2, 3 * b)}
  let R : Finset (ZMod p × ZMod p) := insert (b / 3, b / 3) R₄
  let E : Finset (ZMod p × ZMod p) :=
    {(3 * b / 2, 0), (0, 3 * b / 2), (3 * b, 0), (0, 3 * b)}
  have heq : thdFiber p b = ((U ×ˢ U) \ R) ∪ E := by
    ext ⟨u, v⟩
    rw [mem_thdFiber_iff, mem_mod24Set_of_thd_mem_quadNonRes hb]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Finset.mem_union, Finset.mem_sdiff, Finset.mem_product, Finset.mem_erase,
      Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      U, R, R₄, E, not_or]
    refine ⟨?_, ?_⟩
    · rintro ⟨h1 | h2 | h3' | h4 | h5, hn1, hn2, hn3, hn4, hn5⟩
      · exact Or.inl ⟨h1, hn3, hn1, hn2, hn4, hn5⟩
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3'))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
    · rintro (⟨huv, hn3, hn1, hn2, hn4, hn5⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨Or.inl huv, hn1, hn2, hn3, hn4, hn5⟩
      · exact ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), fun h ↦ hb0 h.2.symm, fun h ↦ h3b2 h.2.symm,
          fun h ↦ hb3 h.2.symm, fun h ↦ hm3b2 h.2.symm, fun h ↦ h3b h.2.symm⟩
      · exact ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), fun h ↦ hb0 h.1.symm,
          fun h ↦ h3b2 h.1.symm, fun h ↦ hb3 h.1.symm, fun h ↦ h3b h.1.symm,
          fun h ↦ hm3b2 h.1.symm⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), fun h ↦ hb0 h.2.symm,
          fun h ↦ h3b2 h.2.symm, fun h ↦ hb3 h.2.symm, fun h ↦ hm3b2 h.2.symm,
          fun h ↦ h3b h.2.symm⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))), fun h ↦ hb0 h.1.symm,
          fun h ↦ h3b2 h.1.symm, fun h ↦ hb3 h.1.symm, fun h ↦ h3b h.1.symm,
          fun h ↦ hm3b2 h.1.symm⟩
  have hR_sub : R ⊆ U ×ˢ U := by
    intro q hq
    simp only [R, R₄, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      simp [U, hb0, h3b, h3b2, hb3, h2]
  have hdisj : Disjoint ((U ×ˢ U) \ R) E := by
    rw [Finset.disjoint_right]
    intro q hq hU
    have hUU := (Finset.mem_sdiff.mp hU).1
    simp only [E, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> simp [U] at hUU
  have hne_skew : 3 * b ≠ -3 * b / 2 := by
    intro h; field_simp at h; exact h3 (by linear_combination h)
  have hne_b_3b2 : b ≠ 3 * b / 2 :=
    (quadRes_ne_quadNonRes (three_half_mul_mem_quadRes_of_mem_quadNonRes hp hb) hb).symm
  have hne_3b2_3b : 3 * b / 2 ≠ 3 * b := by
    intro h; field_simp at h; exact one_ne_zero (by linear_combination -h)
  have hR4_card : R₄.card = 4 := by
    dsimp only [R₄]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_pair (fun h ↦ hne_skew (Prod.mk.inj h).1)]
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
      exact ⟨fun h ↦ hne_skew (h.1.symm.trans h.2), fun h ↦ hne_skew (h.2.symm.trans h.1)⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
      exact ⟨fun h ↦ hne_b_3b2 h.1, fun h ↦ hne_skew (h.1.symm.trans h.2),
        fun h ↦ hne_skew (h.2.symm.trans h.1)⟩
  have hE_card : E.card = 4 := by
    dsimp only [E]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_pair (fun h ↦ h3b (Prod.mk.inj h).1)]
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
      exact ⟨fun h ↦ h3b2 h.2, fun h ↦ hne_3b2_3b h.2⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
      exact ⟨fun h ↦ h3b2 h.1, fun h ↦ hne_3b2_3b h.1, fun h ↦ h3b2 h.1⟩
  have hU_card : (U ×ˢ U).card = (p - 1) ^ 2 := by
    rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ 0),
      Finset.card_univ, ZMod.card p, sq]
  have hle : 5 ≤ (p - 1) ^ 2 := by nlinarith
  have hb3_eq_iff : b / 3 = 3 * b / 2 ↔ p = 7 := by
    rw [← seven_cast_eq_zero_iff hp]
    refine ⟨fun h ↦ ?_, fun h7 ↦ ?_⟩
    · field_simp at h
      linear_combination -h
    · rw [div_eq_div_iff h3 h2]
      linear_combination -b * h7
  split_ifs with hp7
  · have hmemR4 : (b / 3, b / 3) ∈ R₄ := by
      rw [hb3_eq_iff.mpr hp7]; simp [R₄]
    have hR_eq : R = R₄ := Finset.insert_eq_of_mem hmemR4
    rw [heq]
    rw [hR_eq] at hR_sub hdisj ⊢
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hR_sub,
      hU_card, hR4_card, hE_card]
    omega
  · have hnotMemR4 : (b / 3, b / 3) ∉ R₄ := by
      simp only [R₄, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
      refine ⟨fun h ↦ ?_, fun h ↦ mt hb3_eq_iff.mp hp7 h.1,
        fun h ↦ hne_skew (h.1.symm.trans h.2), fun h ↦ hne_skew (h.2.symm.trans h.1)⟩
      have h1 := h.1
      field_simp at h1
      exact h2 (by linear_combination -h1)
    have hR_card : R.card = 5 := by
      dsimp only [R]
      rw [Finset.card_insert_of_notMem hnotMemR4, hR4_card]
    rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hR_sub,
      hU_card, hR_card, hE_card]
    omega

private lemma sum_univ_quad_partition {p : ℕ} [NeZero p] (f : ZMod p → ℕ) :
    ∑ z : ZMod p, f z = f 0 + ∑ a ∈ quadRes p, f a + ∑ b ∈ quadNonRes p, f b := by
  have hunion : (Finset.univ : Finset (ZMod p)) = insert 0 (quadRes p ∪ quadNonRes p) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, true_iff]
    exact quad_trichotomy x
  have h0 : (0 : ZMod p) ∉ quadRes p ∪ quadNonRes p := by simp
  rw [hunion, Finset.sum_insert h0, Finset.sum_union disjoint_quadRes_quadNonRes, add_assoc]

/-- Exact cardinality of `mod24Set p` for primes $p \equiv 7 \pmod{24}$: `225` when `p = 7` and
`(p - 1) ^ 3 + (p - 1)` when `p ≠ 7`. -/
theorem card_mod24Set_eq {p : ℕ} [Fact p.Prime] (hp : p % 24 = 7) :
    (mod24Set p).card = if p = 7 then 225 else (p - 1) ^ 3 + (p - 1) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x : Fin 3 → ZMod p ↦ x 2)
    (s := mod24Set p) (t := Finset.univ) (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))]
  simp_rw [card_filter_thd_eq_card_thdFiber]
  rw [sum_univ_quad_partition, card_thdFiber_zero hp]
  have hsumA : ∑ a ∈ quadRes p, (thdFiber p a).card =
      (quadRes p).card * (p - 1) ^ 2 := by
    rw [Finset.sum_congr rfl (fun a ha ↦ card_thdFiber_quadRes hp ha),
      Finset.sum_const, smul_eq_mul]
  have hsumB : ∑ b ∈ quadNonRes p, (thdFiber p b).card =
      (quadNonRes p).card * (if p = 7 then (p - 1) ^ 2 else (p - 1) ^ 2 - 1) := by
    rw [Finset.sum_congr rfl (fun b hb ↦ card_thdFiber_quadNonRes hp hb),
      Finset.sum_const, smul_eq_mul]
  obtain ⟨hA, hB⟩ := card_quadRes_and_quadNonRes hp
  rw [hsumA, hsumB, hA, hB]
  split_ifs with hp7
  · subst hp7; norm_num
  · obtain ⟨k, hk_eq, hk3⟩ : ∃ k : ℕ, p - 1 = 2 * k ∧ 3 ≤ k :=
      ⟨12 * (p / 24) + 3, by omega, by omega⟩
    have hdiv : (p - 1) / 2 = k := by omega
    rw [hdiv, hk_eq]
    have hsq : 1 ≤ (2 * k) ^ 2 := by nlinarith
    zify [hsq]
    ring

/-- For `p = 7`, the explicit construction `mod24Set 7` contains `225` points. -/
theorem card_mod24Set_seven : (mod24Set 7).card = 225 := by
  simpa using card_mod24Set_eq (p := 7) (by decide)

/-- For prime $p \equiv 7 \pmod{24}$, $(p - 1)^3 + (p - 1) \le r_p(\mathbb{F}_p^3)$. -/
theorem maxAPFreeCard_three_ge_of_mod_twentyFour {p : ℕ} [Fact p.Prime] (hp : p % 24 = 7) :
    (p - 1) ^ 3 + (p - 1) ≤ maxAPFreeCard p 3 (ZMod p) := by
  have hle : (p - 1) ^ 3 + (p - 1) ≤ (mod24Set p).card := by
    rw [card_mod24Set_eq hp]
    split_ifs with hp7
    · subst hp7; norm_num
    · exact le_rfl
  exact hle.trans (isAPFree_mod24Set hp).card_le_maxAPFreeCard

/-- Expanded polynomial form $p^3 - 3p^2 + 4p - 2 \le r_p(\mathbb{F}_p^3)$ for prime
$p \equiv 7 \pmod{24}$. -/
theorem maxAPFreeCard_three_ge_of_mod_twentyFour_expanded {p : ℕ} [Fact p.Prime]
    (hp : p % 24 = 7) :
    p ^ 3 - 3 * p ^ 2 + 4 * p - 2 ≤ maxAPFreeCard p 3 (ZMod p) := by
  have hp_ge : 7 ≤ p := by omega
  have hp1 : 1 ≤ p := by omega
  have hpow : 3 * p ^ 2 ≤ p ^ 3 := by
    calc 3 * p ^ 2 ≤ p * p ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = p ^ 3 := by ring
  have hsub : 2 ≤ p ^ 3 - 3 * p ^ 2 + 4 * p := by omega
  have hid : p ^ 3 - 3 * p ^ 2 + 4 * p - 2 = (p - 1) ^ 3 + (p - 1) := by
    zify [hp1, hpow, hsub]
    ring
  rw [hid]
  exact maxAPFreeCard_three_ge_of_mod_twentyFour hp

/-- Sharpened three-dimensional lower bound $r_7(\mathbb{F}_7^3) \ge 225$. -/
theorem maxAPFreeCard_seven_three_ge : 225 ≤ maxAPFreeCard 7 3 (ZMod 7) := by
  have hcard : (mod24Set 7).card = 225 := by
    simpa using card_mod24Set_eq (p := 7) (by decide)
  exact hcard ▸ (isAPFree_mod24Set (p := 7) (by decide)).card_le_maxAPFreeCard

/-- Asymptotic growth base lower bound $\alpha_7 \ge 6.082$ deduced from
$r_7(\mathbb{F}_7^3) \ge 225$. -/
theorem asympBase_seven_ge : (6.082 : ℝ) ≤ asympBase 7 := by
  have hcube : (6.082 : ℝ) ^ 3 ≤ (225 : ℝ) := by norm_num
  have h6 : (6.082 : ℝ) ≤ (225 : ℝ) ^ (1 / (3 : ℝ)) := by
    calc (6.082 : ℝ) = (6.082 : ℝ) ^ ((3 : ℕ) * (1 / (3 : ℝ))) := by norm_num
      _ = ((6.082 : ℝ) ^ 3) ^ (1 / (3 : ℝ)) :=
        Real.rpow_natCast_mul (by norm_num) 3 (1 / (3 : ℝ))
      _ ≤ (225 : ℝ) ^ (1 / (3 : ℝ)) :=
        Real.rpow_le_rpow (by norm_num) hcube (by positivity)
  have h225 : (225 : ℝ) ^ (1 / (3 : ℝ)) ≤ (maxAPFreeCard 7 3 (ZMod 7) : ℝ) ^ (1 / (3 : ℝ)) :=
    Real.rpow_le_rpow (by norm_num) (by exact_mod_cast maxAPFreeCard_seven_three_ge)
      (by positivity)
  exact (h6.trans h225).trans (rpow_maxAPFreeCard_le_asympBase (p := 7) (m := 3) (by omega))

end Papers.arxiv_2310_03382

end
