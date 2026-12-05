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
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General-Dimension and Three-Dimensional $\sqrt{p}$ Lower Bounds

Explicit progression-free constructions in $\mathbb{F}_p^n$ and $\mathbb{F}_p^3$ for
`arXiv:2310.03382` under standard Lean axioms:

- Three two-dimensional layers `layerA`, `layerB`, `layerC` and three prefix classes `prefixA`,
  `prefixB`, `prefixC` assembling `highDimSet p n`, yielding
  $r_p(\mathbb{F}_p^n) \ge (p - 1)^n + \frac{n - 2}{2}(p - 1)(p - 2)^{n - 3}$ for primes
  $p \ge 3$.
- The three-dimensional modular-grid construction `highPrimeSet p` using $k = \lfloor \sqrt{p}
  \rfloor$ and $t = \lfloor p / k \rfloor$, yielding
  $r_p(\mathbb{F}_p^3) \ge (p - 1)^3 + p - 2\sqrt{p} = p^3 - 3p^2 + 4p - 2\sqrt{p} - 1$ for primes
  $p \ge 5$.
-/

public section

namespace Papers.arxiv_2310_03382

open PaperLib.AffineBlocking

/-! ## General Helper Lemmas on Prime Modular Arithmetic and Progression-Freeness -/

private lemma two_mul_half_sub_one {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) :
    2 * ((p - 1) / 2) = p - 1 := by
  obtain ⟨m, hm⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  omega

private lemma eq_natCast_iff_val {p m : ℕ} [NeZero p] (hm : m < p) (z : ZMod p) :
    z = (m : ZMod p) ↔ z.val = m :=
  ⟨fun h ↦ h ▸ ZMod.val_natCast_of_lt hm,
    fun h ↦ ZMod.val_injective p (h.trans (ZMod.val_natCast_of_lt hm).symm)⟩

private lemma ap_coord_val_at {p n : ℕ} [Fact p.Prime]
    (a b : Fin n → ZMod p) {j : Fin n} (hbj : b j ≠ 0) {m : ℕ} (hm : m < p) :
    ((a + ((((m : ℕ) : ZMod p) - a j) * (b j)⁻¹) • b) j).val = m := by
  have heq : (a + ((((m : ℕ) : ZMod p) - a j) * (b j)⁻¹) • b) j = (m : ZMod p) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_assoc, inv_mul_cancel₀ hbj, mul_one, add_sub_cancel]
  rw [heq, ZMod.val_natCast_of_lt hm]

private lemma card_diag2 (p : ℕ) [NeZero p] :
    (Finset.univ.filter fun y : Fin 2 → ZMod p ↦ y 0 = y 1).card = p := by
  have heq : (Finset.univ.filter fun y : Fin 2 → ZMod p ↦ y 0 = y 1) =
      Finset.univ.image (fun z : ZMod p ↦ ![z, z]) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun h ↦ ⟨y 0, by ext r; fin_cases r <;> simp [h]⟩, fun ⟨z, hz⟩ ↦ by rw [← hz]; rfl⟩
  rw [heq, Finset.card_image_of_injective _ (fun z₁ z₂ h ↦ congr_fun h 0), Finset.card_univ,
    ZMod.card]

private lemma isAPFree_of_card_lt {p n : ℕ} [Fact p.Prime] {S : Finset (Fin n → ZMod p)}
    (hcard : S.card < p) : IsAPFree p (S : Set (Fin n → ZMod p)) := by
  rw [isAPFree_iff]; intro a b hb hall
  have hinj : Function.Injective (fun i : Fin p ↦ a + (i : ℕ) • b) := fun i j heq ↦ by
    have hdiff := add_left_cancel heq
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ← Nat.cast_smul_eq_nsmul (ZMod p)] at hdiff
    have h0 : (((i : ℕ) : ZMod p) - ((j : ℕ) : ZMod p)) • b = 0 := by
      rw [sub_smul, hdiff, sub_self]
    have hij : ((i : ℕ) : ZMod p) = ((j : ℕ) : ZMod p) :=
      sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hb)
    exact Fin.ext (by
      have hv := congr_arg ZMod.val hij
      rwa [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt] at hv)
  have hsub : Finset.univ.image (fun i : Fin p ↦ a + (i : ℕ) • b) ⊆ S := fun x hx ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; exact hall i
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_fin] at hle; omega

private lemma isAPFree_prime_of_forall_line {p n : ℕ} [Fact p.Prime]
    {S : Finset (Fin n → ZMod p)}
    (h : ∀ a b : Fin n → ZMod p, b ≠ 0 → ¬ (∀ t : ZMod p, a + t • b ∈ S)) :
    IsAPFree p (S : Set (Fin n → ZMod p)) := by
  rw [isAPFree_iff]; intro a b hb hall
  exact h a b hb fun t ↦ by
    have ht := hall ⟨t.val, t.val_lt⟩
    simpa [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val] using ht

private lemma not_forall_line_of_isAPFree {p n : ℕ} [Fact p.Prime]
    {S : Finset (Fin n → ZMod p)} (hS : IsAPFree p (S : Set (Fin n → ZMod p)))
    {a b : Fin n → ZMod p} (hb : b ≠ 0) :
    ¬ (∀ t : ZMod p, a + t • b ∈ S) := by
  intro hall
  refine (isAPFree_iff.mp hS) a b hb fun i ↦ ?_
  have h := hall ((i : ℕ) : ZMod p)
  rw [Nat.cast_smul_eq_nsmul] at h
  exact h

/-! ## Two-Dimensional Building Layers `layerA`, `layerB`, and `layerC` -/

/-- The square layer $[0, p - 2]^2$ in `(Fin 2 → ZMod p)`. -/
def layerA (p : ℕ) [NeZero p] : Finset (Fin 2 → ZMod p) :=
  Finset.univ.filter fun y ↦ (y 0).val ≤ p - 2 ∧ (y 1).val ≤ p - 2

theorem layerA_def (p : ℕ) [NeZero p] :
    layerA p = Finset.univ.filter fun y ↦ (y 0).val ≤ p - 2 ∧ (y 1).val ≤ p - 2 := by rfl

@[simp, grind =]
theorem mem_layerA_iff {p : ℕ} [NeZero p] {y : Fin 2 → ZMod p} :
    y ∈ layerA p ↔ (y 0).val ≤ p - 2 ∧ (y 1).val ≤ p - 2 := by simp [layerA]

/-- Over prime `ZMod p`, `layerA p` coincides with `coordAvoidCubeFinset`. -/
theorem layerA_eq_coordAvoidCubeFinset {p : ℕ} [Fact p.Prime] :
    layerA p = coordAvoidCubeFinset (fun _ : Fin 2 ↦ ((p - 1 : ℕ) : ZMod p)) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  ext y
  rw [mem_layerA_iff, mem_coordAvoidCubeFinset_iff, Fin.forall_fin_two]
  have hiff : ∀ z : ZMod p, z.val ≤ p - 2 ↔ z ≠ ((p - 1 : ℕ) : ZMod p) := fun z ↦ by
    have hz := z.val_lt
    rw [ne_eq, eq_natCast_iff_val (by omega)]
    omega
  exact and_congr (hiff (y 0)) (hiff (y 1))

/-- The square layer `layerA p` has cardinality `(p - 1) ^ 2`. -/
theorem card_layerA {p : ℕ} [Fact p.Prime] : (layerA p).card = (p - 1) ^ 2 := by
  rw [layerA_eq_coordAvoidCubeFinset, card_coordAvoidCubeFinset, ZMod.card]

/-- Over prime `ZMod p`, `layerA p` is `p`-progression-free. -/
theorem isAPFree_layerA {p : ℕ} [Fact p.Prime] :
    IsAPFree p (layerA p : Set (Fin 2 → ZMod p)) := by
  rw [isAPFree_prime_iff_isLineFree, layerA_eq_coordAvoidCubeFinset, coe_coordAvoidCubeFinset]
  exact isLineFree_coordAvoidCube _

/-- The punctured off-diagonal layer in `(Fin 2 → ZMod p)` removing the main diagonal together
with `{p - 1} × [0, (p - 3) / 2]` and `[0, (p - 3) / 2] × {p - 1}`. -/
def layerB (p : ℕ) [NeZero p] : Finset (Fin 2 → ZMod p) :=
  Finset.univ.filter fun y ↦
    y 0 ≠ y 1 ∧
    ¬ ((y 0).val = p - 1 ∧ (y 1).val ≤ (p - 3) / 2) ∧
    ¬ ((y 0).val ≤ (p - 3) / 2 ∧ (y 1).val = p - 1)

theorem layerB_def (p : ℕ) [NeZero p] :
    layerB p = Finset.univ.filter fun y ↦
      y 0 ≠ y 1 ∧
      ¬ ((y 0).val = p - 1 ∧ (y 1).val ≤ (p - 3) / 2) ∧
      ¬ ((y 0).val ≤ (p - 3) / 2 ∧ (y 1).val = p - 1) := by rfl

@[simp, grind =]
theorem mem_layerB_iff {p : ℕ} [NeZero p] {y : Fin 2 → ZMod p} :
    y ∈ layerB p ↔
      y 0 ≠ y 1 ∧
      ¬ ((y 0).val = p - 1 ∧ (y 1).val ≤ (p - 3) / 2) ∧
      ¬ ((y 0).val ≤ (p - 3) / 2 ∧ (y 1).val = p - 1) := by simp [layerB]

/-- The half-diagonal layer `{(i, i) | i ∈ [0, (p - 3) / 2]}` in `(Fin 2 → ZMod p)`. -/
def layerC (p : ℕ) [NeZero p] : Finset (Fin 2 → ZMod p) :=
  Finset.univ.filter fun y ↦ y 0 = y 1 ∧ (y 0).val ≤ (p - 3) / 2

theorem layerC_def (p : ℕ) [NeZero p] :
    layerC p = Finset.univ.filter fun y ↦ y 0 = y 1 ∧ (y 0).val ≤ (p - 3) / 2 := by rfl

@[simp, grind =]
theorem mem_layerC_iff {p : ℕ} [NeZero p] {y : Fin 2 → ZMod p} :
    y ∈ layerC p ↔ y 0 = y 1 ∧ (y 0).val ≤ (p - 3) / 2 := by simp [layerC]

/-- For prime `p ≥ 3`, the half-diagonal layer `layerC p` has cardinality `(p - 1) / 2`. -/
theorem card_layerC {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) : (layerC p).card = (p - 1) / 2 := by
  have heq : layerC p = (zmodInterval p 0 ((p - 3) / 2)).image (fun z ↦ ![z, z]) := by
    ext y; rw [mem_layerC_iff, Finset.mem_image]
    refine ⟨fun ⟨h01, hle⟩ ↦ ⟨y 0, ?_, by ext r; fin_cases r <;> simp [h01]⟩, ?_⟩
    · rw [mem_zmodInterval_iff_val (by omega)]; omega
    · rintro ⟨z, hz, rfl⟩; rw [mem_zmodInterval_iff_val (by omega)] at hz; simp [hz.2]
  rw [heq, Finset.card_image_of_injective _ (fun z₁ z₂ h ↦ congr_fun h 0),
    card_zmodInterval (by omega) (by omega)]; omega

/-- For prime `p ≥ 3`, `layerC p` is `p`-progression-free. -/
theorem isAPFree_layerC {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) :
    IsAPFree p (layerC p : Set (Fin 2 → ZMod p)) := by
  refine isAPFree_of_card_lt ?_; rw [card_layerC hp]; omega

/-- For prime `p ≥ 3`, the punctured off-diagonal layer `layerB p` has cardinality
`(p - 1) ^ 2`. -/
theorem card_layerB {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) : (layerB p).card = (p - 1) ^ 2 := by
  let D : Finset (Fin 2 → ZMod p) := Finset.univ.filter fun y ↦ y 0 = y 1
  let R₁ : Finset (Fin 2 → ZMod p) :=
    Finset.univ.filter fun y ↦ (y 0).val = p - 1 ∧ (y 1).val ≤ (p - 3) / 2
  let R₂ : Finset (Fin 2 → ZMod p) :=
    Finset.univ.filter fun y ↦ (y 0).val ≤ (p - 3) / 2 ∧ (y 1).val = p - 1
  have hcompl : (layerB p)ᶜ = D ∪ (R₁ ∪ R₂) := by
    ext y; simp only [Finset.mem_compl, mem_layerB_iff, D, R₁, R₂, Finset.mem_union,
      Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have hdisj₁₂ : Disjoint R₁ R₂ := Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ by
    simp only [R₁, R₂, Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂; omega
  have hdisjD : Disjoint D (R₁ ∪ R₂) := Finset.disjoint_left.mpr fun y hyD hyR ↦ by
    simp only [D, R₁, R₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      at hyD hyR
    have hv := congr_arg ZMod.val hyD; omega
  have hcardR₁ : R₁.card = (p - 1) / 2 := by
    have heq : R₁ = (zmodInterval p 0 ((p - 3) / 2)).image
        (fun z ↦ ![((p - 1 : ℕ) : ZMod p), z]) := by
      ext y; simp only [R₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun ⟨hy0, hy1⟩ ↦ ⟨y 1, ?_, ?_⟩, fun ⟨z, hz, hy⟩ ↦ ?_⟩
      · rw [mem_zmodInterval_iff_val (by omega)]; omega
      · ext r; fin_cases r
        · simp [(eq_natCast_iff_val (by omega) (y 0)).mpr hy0]
        · rfl
      · rw [← hy]; rw [mem_zmodInterval_iff_val (by omega)] at hz
        simp [ZMod.val_natCast_of_lt (by omega : p - 1 < p), hz.2]
    rw [heq, Finset.card_image_of_injective _ (fun z₁ z₂ h ↦ congr_fun h 1),
      card_zmodInterval (by omega) (by omega)]; omega
  have hcardR₂ : R₂.card = (p - 1) / 2 := by
    have heq : R₂ = (zmodInterval p 0 ((p - 3) / 2)).image
        (fun z ↦ ![z, ((p - 1 : ℕ) : ZMod p)]) := by
      ext y; simp only [R₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun ⟨hy0, hy1⟩ ↦ ⟨y 0, ?_, ?_⟩, fun ⟨z, hz, hy⟩ ↦ ?_⟩
      · rw [mem_zmodInterval_iff_val (by omega)]; omega
      · ext r; fin_cases r
        · rfl
        · simp [(eq_natCast_iff_val (by omega) (y 1)).mpr hy1]
      · rw [← hy]; rw [mem_zmodInterval_iff_val (by omega)] at hz
        simp [ZMod.val_natCast_of_lt (by omega : p - 1 < p), hz.2]
    rw [heq, Finset.card_image_of_injective _ (fun z₁ z₂ h ↦ congr_fun h 0),
      card_zmodInterval (by omega) (by omega)]; omega
  have hcompl_card : (layerB p)ᶜ.card = 2 * p - 1 := by
    rw [hcompl, Finset.card_union_of_disjoint hdisjD, Finset.card_union_of_disjoint hdisj₁₂,
      card_diag2, hcardR₁, hcardR₂]
    have := two_mul_half_sub_one hp; omega
  have htot : (layerB p).card + (layerB p)ᶜ.card = p ^ 2 := by simp [sq]
  have hp_sq : (p - 1) ^ 2 + (2 * p - 1) = p ^ 2 := by
    zify [show 1 ≤ p by omega, show 1 ≤ 2 * p by omega]; ring
  omega

/-- For prime `p ≥ 3`, the punctured off-diagonal layer `layerB p` is `p`-progression-free. -/
theorem isAPFree_layerB {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) :
    IsAPFree p (layerB p : Set (Fin 2 → ZMod p)) := by
  refine isAPFree_prime_of_forall_line fun a b hb hall ↦ ?_
  by_cases hpar : b 0 = b 1
  · have hb0 : b 0 ≠ 0 := fun h0 ↦ hb (by ext r; fin_cases r <;> simp [h0, ← hpar])
    let c : ZMod p := a 1 - a 0
    by_cases hc0 : c = 0
    · exact (mem_layerB_iff.mp (hall 0)).1 (by simp [sub_eq_zero.mp hc0])
    · have hc_pos : 1 ≤ c.val :=
        Nat.one_le_iff_ne_zero.mpr (by simpa [ZMod.val_eq_zero] using hc0)
      have hc_le : c.val ≤ p - 1 := by have := c.val_lt; omega
      have h2 := two_mul_half_sub_one hp
      have hdiv3 : (p - 3) / 2 + 1 = (p - 1) / 2 := by omega
      have hpoint : ∀ x₀ : ZMod p,
          let t := (x₀ - a 0) * (b 0)⁻¹
          (a + t • b) 0 = x₀ ∧ (a + t • b) 1 = x₀ + c := fun x₀ ↦ by
        refine ⟨?_, ?_⟩
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [mul_assoc, inv_mul_cancel₀ hb0, mul_one, add_sub_cancel]
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hpar, c]
          rw [mul_assoc, inv_mul_cancel₀ hb0, mul_one]; ring
      by_cases hhalf : c.val ≤ (p - 1) / 2
      · let x₀ : ZMod p := ((p - 1 : ℕ) : ZMod p)
        obtain ⟨hy0, hy1⟩ := hpoint x₀
        apply (mem_layerB_iff.mp (hall ((x₀ - a 0) * (b 0)⁻¹))).2.1
        have hx1 : x₀ + c = ((c.val - 1 : ℕ) : ZMod p) := by
          calc
            x₀ + c = ((p - 1 : ℕ) : ZMod p) + (c.val : ZMod p) := by rw [ZMod.natCast_zmod_val]
            _ = ((p + (c.val - 1) : ℕ) : ZMod p) := by rw [← Nat.cast_add]; congr 1; omega
            _ = ((c.val - 1 : ℕ) : ZMod p) := by simp
        refine ⟨by rw [hy0, ZMod.val_natCast_of_lt (by omega)], ?_⟩
        rw [hy1, hx1, ZMod.val_natCast_of_lt (by omega)]; omega
      · let x₀ : ZMod p := ((p - 1 - c.val : ℕ) : ZMod p)
        obtain ⟨hy0, hy1⟩ := hpoint x₀
        apply (mem_layerB_iff.mp (hall ((x₀ - a 0) * (b 0)⁻¹))).2.2
        have hx1 : x₀ + c = ((p - 1 : ℕ) : ZMod p) := by
          calc
            x₀ + c = ((p - 1 - c.val : ℕ) : ZMod p) + (c.val : ZMod p) := by
              rw [ZMod.natCast_zmod_val]
            _ = ((p - 1 : ℕ) : ZMod p) := by rw [← Nat.cast_add]; congr 1; omega
        refine ⟨by rw [hy0, ZMod.val_natCast_of_lt (by omega)]; omega, ?_⟩
        rw [hy1, hx1, ZMod.val_natCast_of_lt (by omega)]
  · have hsub : b 0 - b 1 ≠ 0 := sub_ne_zero.mpr hpar
    let t : ZMod p := (a 1 - a 0) * (b 0 - b 1)⁻¹
    apply (mem_layerB_iff.mp (hall t)).1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, t]
    have hcalc : (a 0 + (a 1 - a 0) * (b 0 - b 1)⁻¹ * b 0) -
        (a 1 + (a 1 - a 0) * (b 0 - b 1)⁻¹ * b 1) =
        (a 0 - a 1) + (a 1 - a 0) * ((b 0 - b 1)⁻¹ * (b 0 - b 1)) := by ring
    rw [inv_mul_cancel₀ hsub, mul_one] at hcalc
    exact sub_eq_zero.mp (by linear_combination hcalc)

/-! ## Prefix Families and General-Dimension Construction `highDimSet` -/

/-- Prefix class $[0, p - 3]^m$ inside `(Fin m → ZMod p)`. -/
def prefixA (p m : ℕ) [NeZero p] : Finset (Fin m → ZMod p) :=
  Finset.univ.filter fun u ↦ ∀ i : Fin m, (u i).val ≤ p - 3

theorem prefixA_def (p m : ℕ) [NeZero p] :
    prefixA p m = Finset.univ.filter fun u ↦ ∀ i : Fin m, (u i).val ≤ p - 3 := by rfl

@[simp, grind =]
theorem mem_prefixA_iff {p m : ℕ} [NeZero p] {u : Fin m → ZMod p} :
    u ∈ prefixA p m ↔ ∀ i : Fin m, (u i).val ≤ p - 3 := by simp [prefixA]

/-- Prefix class $[0, p - 2]^m \setminus [0, p - 3]^m$ inside `(Fin m → ZMod p)`. -/
def prefixB (p m : ℕ) [NeZero p] : Finset (Fin m → ZMod p) :=
  Finset.univ.filter fun u ↦
    (∀ i : Fin m, (u i).val ≤ p - 2) ∧ ¬ (∀ i : Fin m, (u i).val ≤ p - 3)

theorem prefixB_def (p m : ℕ) [NeZero p] :
    prefixB p m = Finset.univ.filter fun u ↦
      (∀ i : Fin m, (u i).val ≤ p - 2) ∧ ¬ (∀ i : Fin m, (u i).val ≤ p - 3) := by rfl

@[simp, grind =]
theorem mem_prefixB_iff {p m : ℕ} [NeZero p] {u : Fin m → ZMod p} :
    u ∈ prefixB p m ↔
      (∀ i : Fin m, (u i).val ≤ p - 2) ∧ ¬ (∀ i : Fin m, (u i).val ≤ p - 3) := by simp [prefixB]

/-- Prefix class of vectors in `(Fin m → ZMod p)` having a single coordinate equal to `p - 1` and
all remaining coordinates in `[0, p - 3]`. -/
def prefixC (p m : ℕ) [NeZero p] : Finset (Fin m → ZMod p) :=
  Finset.univ.filter fun u ↦
    ∃ j : Fin m, (u j).val = p - 1 ∧ ∀ i : Fin m, i ≠ j → (u i).val ≤ p - 3

theorem prefixC_def (p m : ℕ) [NeZero p] :
    prefixC p m = Finset.univ.filter fun u ↦
      ∃ j : Fin m, (u j).val = p - 1 ∧ ∀ i : Fin m, i ≠ j → (u i).val ≤ p - 3 := by rfl

@[simp, grind =]
theorem mem_prefixC_iff {p m : ℕ} [NeZero p] {u : Fin m → ZMod p} :
    u ∈ prefixC p m ↔
      ∃ j : Fin m, (u j).val = p - 1 ∧ ∀ i : Fin m, i ≠ j → (u i).val ≤ p - 3 := by simp [prefixC]

private lemma disjoint_prefixA_prefixB {p m : ℕ} [NeZero p] :
    Disjoint (prefixA p m) (prefixB p m) :=
  Finset.disjoint_left.mpr fun _ huA huB ↦ (mem_prefixB_iff.mp huB).2 (mem_prefixA_iff.mp huA)

private lemma disjoint_prefixA_prefixC {p m : ℕ} [NeZero p] (hp : 3 ≤ p) :
    Disjoint (prefixA p m) (prefixC p m) :=
  Finset.disjoint_left.mpr fun _ huA huC ↦ by
    obtain ⟨j, hj, -⟩ := mem_prefixC_iff.mp huC
    have := mem_prefixA_iff.mp huA j; omega

private lemma disjoint_prefixB_prefixC {p m : ℕ} [NeZero p] (hp : 3 ≤ p) :
    Disjoint (prefixB p m) (prefixC p m) :=
  Finset.disjoint_left.mpr fun _ huB huC ↦ by
    obtain ⟨j, hj, -⟩ := mem_prefixC_iff.mp huC
    have := (mem_prefixB_iff.mp huB).1 j; omega

/-- For prime `p ≥ 3`, `prefixA p m` has cardinality `(p - 2) ^ m`. -/
theorem card_prefixA {p m : ℕ} [Fact p.Prime] (hp : 3 ≤ p) :
    (prefixA p m).card = (p - 2) ^ m := by
  have heq : prefixA p m = Fintype.piFinset (fun _ : Fin m ↦ zmodInterval p 0 (p - 3)) := by
    ext u; simp [mem_prefixA_iff, Fintype.mem_piFinset,
      mem_zmodInterval_iff_val (p := p) (a := 0) (b := p - 3) (by omega)]
  rw [heq, Fintype.card_piFinset]
  have hcard : (zmodInterval p 0 (p - 3)).card = p - 2 := by
    rw [card_zmodInterval (by omega) (by omega)]; omega
  simp [hcard]

/-- For prime `p ≥ 3`, `prefixB p m` has cardinality `(p - 1) ^ m - (p - 2) ^ m`. -/
theorem card_prefixB {p m : ℕ} [Fact p.Prime] (hp : 3 ≤ p) :
    (prefixB p m).card = (p - 1) ^ m - (p - 2) ^ m := by
  have hp2 : 2 ≤ p := by omega
  let C : Finset (Fin m → ZMod p) :=
    coordAvoidCubeFinset (fun _ : Fin m ↦ ((p - 1 : ℕ) : ZMod p))
  have hiff : ∀ z : ZMod p, z.val ≤ p - 2 ↔ z ≠ ((p - 1 : ℕ) : ZMod p) := fun z ↦ by
    have hz := z.val_lt
    rw [ne_eq, eq_natCast_iff_val (by omega)]
    omega
  have hsub : prefixA p m ⊆ C := fun u hu ↦ by
    rw [mem_coordAvoidCubeFinset_iff]
    intro i
    exact (hiff (u i)).mp (by have := mem_prefixA_iff.mp hu i; omega)
  have heq : prefixB p m = C \ prefixA p m := by
    ext u
    simp only [mem_prefixB_iff, Finset.mem_sdiff, C, mem_coordAvoidCubeFinset_iff,
      mem_prefixA_iff, hiff]
  rw [heq, Finset.card_sdiff_of_subset hsub, card_coordAvoidCubeFinset, ZMod.card, card_prefixA hp]

/-- For prime `p ≥ 3`, `prefixC p m` has cardinality `m * (p - 2) ^ (m - 1)`. -/
theorem card_prefixC {p m : ℕ} [Fact p.Prime] (hp : 3 ≤ p) :
    (prefixC p m).card = m * (p - 2) ^ (m - 1) := by
  let fiber : Fin m → Finset (Fin m → ZMod p) := fun j ↦
    Fintype.piFinset fun i ↦
      if i = j then ({((p - 1 : ℕ) : ZMod p)} : Finset (ZMod p)) else zmodInterval p 0 (p - 3)
  have hmem_fiber : ∀ (j : Fin m) (u : Fin m → ZMod p),
      u ∈ fiber j ↔ (u j).val = p - 1 ∧ ∀ i : Fin m, i ≠ j → (u i).val ≤ p - 3 := fun j u ↦ by
    simp only [fiber, Fintype.mem_piFinset]
    refine ⟨fun hall ↦ ⟨?_, fun i hij ↦ ?_⟩, fun ⟨huj, hrest⟩ i ↦ ?_⟩
    · have hj := hall j; simp only [↓reduceIte, Finset.mem_singleton] at hj
      rw [hj, ZMod.val_natCast_of_lt (by omega)]
    · have hi := hall i; simp only [hij, ↓reduceIte] at hi
      exact ((mem_zmodInterval_iff_val (by omega)).mp hi).2
    · by_cases hij : i = j
      · subst hij; simp [(eq_natCast_iff_val (by omega) (u i)).mpr huj]
      · simp only [hij, ↓reduceIte]
        exact (mem_zmodInterval_iff_val (by omega)).mpr ⟨Nat.zero_le _, hrest i hij⟩
  have hbi : prefixC p m = Finset.univ.biUnion fiber := by
    ext u; simp [mem_prefixC_iff, Finset.mem_biUnion, hmem_fiber]
  have hdisj : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint fiber :=
    fun j₁ _ j₂ _ hj₁₂ ↦ Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ by
      rw [hmem_fiber] at hu₁ hu₂; have := hu₁.2 j₂ hj₁₂.symm; omega
  have hcard_fiber : ∀ j : Fin m, (fiber j).card = (p - 2) ^ (m - 1) := fun j ↦ by
    rw [Fintype.card_piFinset]
    have hint : (zmodInterval p 0 (p - 3)).card = p - 2 := by
      rw [card_zmodInterval (by omega) (by omega)]; omega
    have hprod : (∏ i : Fin m, (if i = j then ({((p - 1 : ℕ) : ZMod p)} : Finset (ZMod p))
        else zmodInterval p 0 (p - 3)).card) = ∏ _ ∈ Finset.univ.erase j, (p - 2) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      simp only [↓reduceIte, Finset.card_singleton, one_mul]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hi).1, hint]
    rw [hprod, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
  rw [hbi, Finset.card_biUnion hdisj]; simp [hcard_fiber]

/-- Explicit progression-free construction $(\mathcal{A} \times A) \cup (\mathcal{B} \times B)
\cup (\mathcal{C} \times C)$ inside `(Fin n → ZMod p)`. -/
def highDimSet (p n : ℕ) [NeZero p] : Finset (Fin n → ZMod p) :=
  if hn : 2 ≤ n then
    Finset.univ.filter fun x ↦
      let u : Fin (n - 2) → ZMod p := fun i ↦ x ⟨i.val, by omega⟩
      let y : Fin 2 → ZMod p := ![x ⟨n - 2, by omega⟩, x ⟨n - 1, by omega⟩]
      (u ∈ prefixA p (n - 2) ∧ y ∈ layerA p) ∨
      (u ∈ prefixB p (n - 2) ∧ y ∈ layerB p) ∨
      (u ∈ prefixC p (n - 2) ∧ y ∈ layerC p)
  else ∅

theorem highDimSet_def (p n : ℕ) [NeZero p] :
    highDimSet p n =
      if hn : 2 ≤ n then
        Finset.univ.filter fun x ↦
          let u : Fin (n - 2) → ZMod p := fun i ↦ x ⟨i.val, by omega⟩
          let y : Fin 2 → ZMod p := ![x ⟨n - 2, by omega⟩, x ⟨n - 1, by omega⟩]
          (u ∈ prefixA p (n - 2) ∧ y ∈ layerA p) ∨
          (u ∈ prefixB p (n - 2) ∧ y ∈ layerB p) ∨
          (u ∈ prefixC p (n - 2) ∧ y ∈ layerC p)
      else ∅ := by rfl

@[simp, grind =]
theorem mem_highDimSet_iff {p n : ℕ} [NeZero p] (hn : 2 ≤ n) {x : Fin n → ZMod p} :
    x ∈ highDimSet p n ↔
      let u : Fin (n - 2) → ZMod p := fun i ↦ x ⟨i.val, by omega⟩
      let y : Fin 2 → ZMod p := ![x ⟨n - 2, by omega⟩, x ⟨n - 1, by omega⟩]
      (u ∈ prefixA p (n - 2) ∧ y ∈ layerA p) ∨
      (u ∈ prefixB p (n - 2) ∧ y ∈ layerB p) ∨
      (u ∈ prefixC p (n - 2) ∧ y ∈ layerC p) := by simp [highDimSet, hn]

private def splitHighDim {p n : ℕ} (hn : 2 ≤ n) :
    (Fin n → ZMod p) ≃ (Fin (n - 2) → ZMod p) × (Fin 2 → ZMod p) where
  toFun x := (fun i ↦ x ⟨i.val, by omega⟩, ![x ⟨n - 2, by omega⟩, x ⟨n - 1, by omega⟩])
  invFun uy k :=
    if hk : k.val < n - 2 then uy.1 ⟨k.val, hk⟩
    else if k.val = n - 2 then uy.2 0 else uy.2 1
  left_inv x := by
    ext k; dsimp only
    split_ifs with hk hk2
    · rfl
    · exact congrArg x (Fin.ext hk2.symm)
    · have hk1 : (⟨n - 1, by omega⟩ : Fin n) = k :=
        Fin.ext (by dsimp only; have := k.isLt; omega)
      exact congrArg x hk1
  right_inv := fun ⟨u, y⟩ ↦ by
    ext i
    · simp [i.isLt]
    · fin_cases i
      · simp
      · simp only [Fin.mk_one, Matrix.cons_val_one]
        split_ifs with h1 h2
        · omega
        · omega
        · rfl

/-- For prime `p ≥ 3` and `n ≥ 3`, `highDimSet p n` has cardinality
`(p - 1) ^ n + (n - 2) * ((p - 1) / 2) * (p - 2) ^ (n - 3)`. -/
theorem card_highDimSet {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (hn : 3 ≤ n) :
    (highDimSet p n).card =
      (p - 1) ^ n + (n - 2) * ((p - 1) / 2) * (p - 2) ^ (n - 3) := by
  have hn2 : 2 ≤ n := by omega
  let m := n - 2
  let P₁ := prefixA p m ×ˢ layerA p
  let P₂ := prefixB p m ×ˢ layerB p
  let P₃ := prefixC p m ×ˢ layerC p
  have hdisj₂₃ : Disjoint P₂ P₃ :=
    Finset.disjoint_product.mpr (Or.inl (disjoint_prefixB_prefixC hp))
  have hdisj₁_₂₃ : Disjoint P₁ (P₂ ∪ P₃) := Finset.disjoint_union_right.mpr
    ⟨Finset.disjoint_product.mpr (Or.inl disjoint_prefixA_prefixB),
     Finset.disjoint_product.mpr (Or.inl (disjoint_prefixA_prefixC hp))⟩
  have hmap : highDimSet p n = (P₁ ∪ (P₂ ∪ P₃)).map (splitHighDim hn2).symm.toEmbedding := by
    ext x; rw [mem_highDimSet_iff hn2, Finset.mem_map_equiv]
    simp [splitHighDim, P₁, P₂, P₃, m]
  rw [hmap, Finset.card_map, Finset.card_union_of_disjoint hdisj₁_₂₃,
    Finset.card_union_of_disjoint hdisj₂₃, Finset.card_product, Finset.card_product,
    Finset.card_product, card_prefixA hp, card_layerA, card_prefixB hp, card_layerB hp,
    card_prefixC hp, card_layerC hp]
  have hpow_le : (p - 2) ^ m ≤ (p - 1) ^ m := Nat.pow_le_pow_left (by omega) m
  have hsum_ab : (p - 2) ^ m * (p - 1) ^ 2 + ((p - 1) ^ m - (p - 2) ^ m) * (p - 1) ^ 2 =
      (p - 1) ^ n := by
    rw [← add_mul, Nat.add_sub_of_le hpow_le, ← pow_add]; congr 1; omega
  rw [show m - 1 = n - 3 by omega]
  calc
    (p - 2) ^ m * (p - 1) ^ 2 + (((p - 1) ^ m - (p - 2) ^ m) * (p - 1) ^ 2 +
        m * (p - 2) ^ (n - 3) * ((p - 1) / 2)) =
        ((p - 2) ^ m * (p - 1) ^ 2 + ((p - 1) ^ m - (p - 2) ^ m) * (p - 1) ^ 2) +
          m * ((p - 1) / 2) * (p - 2) ^ (n - 3) := by ring
    _ = (p - 1) ^ n + (n - 2) * ((p - 1) / 2) * (p - 2) ^ (n - 3) := by rw [hsum_ab]

private lemma not_three_layer_progression {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (a b : Fin 2 → ZMod p) (h0 : a ∈ layerB p) (h1 : a + b ∈ layerC p)
    (hrest : ∀ c : ZMod p, c ≠ 0 → c ≠ 1 → a + c • b ∈ layerA p) : False := by
  have hb_ne : b ≠ 0 := fun hb0 ↦ by
    rw [hb0, add_zero] at h1; exact (mem_layerB_iff.mp h0).1 (mem_layerC_iff.mp h1).1
  have hcoord : ∀ r : Fin 2, b r ≠ 0 → (a r).val = p - 1 := fun r hbr ↦ by
    let c : ZMod p := (((p - 1 : ℕ) : ZMod p) - a r) * (b r)⁻¹
    have hval : ((a + c • b) r).val = p - 1 := ap_coord_val_at a b hbr (by omega)
    by_cases hc0 : c = 0
    · simpa [hc0] using hval
    · by_cases hc1 : c = 1
      · rw [hc1, one_smul] at hval
        have hC := mem_layerC_iff.mp h1
        have hle : ((a + b) r).val ≤ (p - 3) / 2 := by
          fin_cases r
          · exact hC.2
          · simpa [← hC.1] using hC.2
        omega
      · have hA := mem_layerA_iff.mp (hrest c hc0 hc1)
        have hle : ((a + c • b) r).val ≤ p - 2 := by
          fin_cases r
          · exact hA.1
          · exact hA.2
        omega
  obtain ⟨h0_ne, h0_n1, h0_n2⟩ := mem_layerB_iff.mp h0
  obtain ⟨h1_eq, h1_le⟩ := mem_layerC_iff.mp h1
  have hb0 : b 0 ≠ 0 := fun hb0 ↦ by
    have hb1 : b 1 ≠ 0 := fun hb1 ↦ hb_ne (by ext r; fin_cases r <;> assumption)
    exact h0_n2 ⟨by simpa [hb0] using h1_le, hcoord 1 hb1⟩
  have hb1 : b 1 ≠ 0 := fun hb1 ↦ by
    have ha1_le : (a 1).val ≤ (p - 3) / 2 := by
      have : (a + b) 0 = a 1 := by simpa [hb1] using h1_eq
      exact this ▸ h1_le
    exact h0_n1 ⟨hcoord 0 hb0, ha1_le⟩
  exact h0_ne (ZMod.val_injective p ((hcoord 0 hb0).trans (hcoord 1 hb1).symm))

/-- For prime `p ≥ 3` and every dimension `n`, `highDimSet p n` is `p`-progression-free. -/
theorem isAPFree_highDimSet {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p) :
    IsAPFree p (highDimSet p n : Set (Fin n → ZMod p)) := by
  by_cases hn2 : 2 ≤ n
  · refine isAPFree_prime_of_forall_line fun a b hb hall ↦ ?_
    let m := n - 2
    let u₀ : Fin m → ZMod p := fun i ↦ a ⟨i.val, by omega⟩
    let ub : Fin m → ZMod p := fun i ↦ b ⟨i.val, by omega⟩
    let y₀ : Fin 2 → ZMod p := ![a ⟨n - 2, by omega⟩, a ⟨n - 1, by omega⟩]
    let yb : Fin 2 → ZMod p := ![b ⟨n - 2, by omega⟩, b ⟨n - 1, by omega⟩]
    have hmem : ∀ t : ZMod p,
        ((u₀ + t • ub ∈ prefixA p m ∧ y₀ + t • yb ∈ layerA p) ∨
         (u₀ + t • ub ∈ prefixB p m ∧ y₀ + t • yb ∈ layerB p) ∨
         (u₀ + t • ub ∈ prefixC p m ∧ y₀ + t • yb ∈ layerC p)) := fun t ↦ by
      have ht := (mem_highDimSet_iff hn2).mp (hall t)
      have hu_eq : (fun i : Fin m ↦ (a + t • b) ⟨i.val, by omega⟩) = u₀ + t • ub := by
        ext i; simp [u₀, ub]
      have hy_eq : ![(a + t • b) ⟨n - 2, by omega⟩, (a + t • b) ⟨n - 1, by omega⟩] =
          y₀ + t • yb := by ext r; fin_cases r <;> simp [y₀, yb]
      simpa only [m, hu_eq, hy_eq] using ht
    let supp : Finset (Fin m) := Finset.univ.filter fun i ↦ ub i ≠ 0
    rcases Nat.lt_trichotomy supp.card 1 with hcard0 | hcard1 | hcard2
    · have hub0 : ub = 0 := by
        ext i; simp only [Pi.zero_apply]; by_contra hne
        have hi : i ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
        have := Finset.card_pos.mpr ⟨i, hi⟩; omega
      have hyb_ne : yb ≠ 0 := fun hyb0 ↦ hb <| funext fun k ↦ by
        by_cases hk : k.val < m
        · exact congr_fun hub0 ⟨k.val, hk⟩
        · by_cases hk2 : k.val = n - 2
          · have hkeq : k = ⟨n - 2, by omega⟩ := Fin.ext hk2
            rw [hkeq]; exact congr_fun hyb0 0
          · have hk1 : k.val = n - 1 := by have := k.isLt; omega
            have hkeq : k = ⟨n - 1, by omega⟩ := Fin.ext hk1
            rw [hkeq]; exact congr_fun hyb0 1
      have hmem0 : ∀ t : ZMod p,
          (u₀ ∈ prefixA p m ∧ y₀ + t • yb ∈ layerA p) ∨
          (u₀ ∈ prefixB p m ∧ y₀ + t • yb ∈ layerB p) ∨
          (u₀ ∈ prefixC p m ∧ y₀ + t • yb ∈ layerC p) := fun t ↦ by
        simpa [hub0] using hmem t
      rcases hmem0 0 with ⟨huA, -⟩ | ⟨huB, -⟩ | ⟨huC, -⟩
      · refine not_forall_line_of_isAPFree isAPFree_layerA (a := y₀) hyb_ne fun t ↦ ?_
        rcases hmem0 t with ⟨-, hyA⟩ | ⟨huB, -⟩ | ⟨huC, -⟩
        · exact hyA
        · exact (Finset.disjoint_left.mp disjoint_prefixA_prefixB huA huB).elim
        · exact (Finset.disjoint_left.mp (disjoint_prefixA_prefixC hp) huA huC).elim
      · refine not_forall_line_of_isAPFree (isAPFree_layerB hp) (a := y₀) hyb_ne fun t ↦ ?_
        rcases hmem0 t with ⟨huA, -⟩ | ⟨-, hyB⟩ | ⟨huC, -⟩
        · exact (Finset.disjoint_left.mp disjoint_prefixA_prefixB huA huB).elim
        · exact hyB
        · exact (Finset.disjoint_left.mp (disjoint_prefixB_prefixC hp) huB huC).elim
      · refine not_forall_line_of_isAPFree (isAPFree_layerC hp) (a := y₀) hyb_ne fun t ↦ ?_
        rcases hmem0 t with ⟨huA, -⟩ | ⟨huB, -⟩ | ⟨-, hyC⟩
        · exact (Finset.disjoint_left.mp (disjoint_prefixA_prefixC hp) huA huC).elim
        · exact (Finset.disjoint_left.mp (disjoint_prefixB_prefixC hp) huB huC).elim
        · exact hyC
    · obtain ⟨j₀, hj₀_eq⟩ := Finset.card_eq_one.mp hcard1
      have hub_j0 : ub j₀ ≠ 0 := by
        have hj0 : j₀ ∈ supp := by rw [hj₀_eq]; simp
        exact (Finset.mem_filter.mp hj0).2
      have hub_other : ∀ i : Fin m, i ≠ j₀ → ub i = 0 := fun i hij ↦ by
        by_contra hne
        have hi : i ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
        rw [hj₀_eq, Finset.mem_singleton] at hi; exact hij hi
      let t₁ : ZMod p := (((p - 1 : ℕ) : ZMod p) - u₀ j₀) * (ub j₀)⁻¹
      have ht₁_val : ((u₀ + t₁ • ub) j₀).val = p - 1 := ap_coord_val_at u₀ ub hub_j0 (by omega)
      have hu₀_other : ∀ i : Fin m, i ≠ j₀ → (u₀ i).val ≤ p - 3 := by
        rcases hmem t₁ with ⟨huA, -⟩ | ⟨huB, -⟩ | ⟨huC, -⟩
        · have := mem_prefixA_iff.mp huA j₀; omega
        · have := (mem_prefixB_iff.mp huB).1 j₀; omega
        · obtain ⟨j, -, hj_rest⟩ := mem_prefixC_iff.mp huC
          have hjj₀ : j = j₀ := by by_contra hne; have := hj_rest j₀ (Ne.symm hne); omega
          subst hjj₀; exact fun i hij ↦ by simpa [hub_other i hij] using hj_rest i hij
      let t₀ : ZMod p := (((p - 2 : ℕ) : ZMod p) - u₀ j₀) * (ub j₀)⁻¹
      let a' : Fin 2 → ZMod p := y₀ + t₀ • yb
      let b' : Fin 2 → ZMod p := (ub j₀)⁻¹ • yb
      have hp21 : ((p - 2 : ℕ) : ZMod p) + 1 = ((p - 1 : ℕ) : ZMod p) := by
        have : ((p - 2 + 1 : ℕ) : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by congr 1; omega
        simpa using this
      have hparam_u : ∀ c : ZMod p, (u₀ + (t₀ + c * (ub j₀)⁻¹) • ub) j₀ =
          ((p - 2 : ℕ) : ZMod p) + c := fun c ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, t₀]
        rw [add_mul, mul_assoc, inv_mul_cancel₀ hub_j0, mul_one, mul_assoc,
          inv_mul_cancel₀ hub_j0, mul_one]; ring
      have hparam_y : ∀ c : ZMod p, y₀ + (t₀ + c * (ub j₀)⁻¹) • yb = a' + c • b' := fun c ↦ by
        ext r; simp [a', b', add_mul, mul_assoc, add_assoc]
      have ha'_B : a' ∈ layerB p := by
        have h0 := hmem (t₀ + 0 * (ub j₀)⁻¹)
        rw [hparam_y 0, zero_smul, add_zero] at h0
        have hj0_val : ((u₀ + (t₀ + 0 * (ub j₀)⁻¹) • ub) j₀).val = p - 2 := by
          rw [hparam_u 0, add_zero, ZMod.val_natCast_of_lt (by omega)]
        rcases h0 with ⟨huA, -⟩ | ⟨-, hyB⟩ | ⟨huC, -⟩
        · have := mem_prefixA_iff.mp huA j₀; omega
        · exact hyB
        · obtain ⟨j, hj_val, hj_rest⟩ := mem_prefixC_iff.mp huC
          by_cases hjj₀ : j = j₀ <;> [subst hjj₀; have := hj_rest j₀ (Ne.symm hjj₀)] <;> omega
      have ha'b'_C : a' + b' ∈ layerC p := by
        have h1 := hmem (t₀ + 1 * (ub j₀)⁻¹)
        rw [hparam_y 1, one_smul] at h1
        have hj0_val : ((u₀ + (t₀ + 1 * (ub j₀)⁻¹) • ub) j₀).val = p - 1 := by
          rw [hparam_u 1, hp21, ZMod.val_natCast_of_lt (by omega)]
        rcases h1 with ⟨huA, -⟩ | ⟨huB, -⟩ | ⟨-, hyC⟩
        · have := mem_prefixA_iff.mp huA j₀; omega
        · have := (mem_prefixB_iff.mp huB).1 j₀; omega
        · exact hyC
      have hrest_A : ∀ c : ZMod p, c ≠ 0 → c ≠ 1 → a' + c • b' ∈ layerA p :=
        fun c hc0 hc1 ↦ by
          let s : ZMod p := t₀ + c * (ub j₀)⁻¹
          have hc := hmem s; rw [hparam_y c] at hc
          have hj0_ne1 : ((u₀ + s • ub) j₀).val ≠ p - 1 := fun hval ↦ hc1 <| add_left_cancel <| by
            rw [← hparam_u c, hp21]; exact (eq_natCast_iff_val (by omega) _).mpr hval
          have hj0_ne2 : ((u₀ + s • ub) j₀).val ≠ p - 2 := fun hval ↦ hc0 <| add_left_cancel <| by
            rw [← hparam_u c, add_zero]; exact (eq_natCast_iff_val (by omega) _).mpr hval
          have hall_le : ∀ i : Fin m, ((u₀ + s • ub) i).val ≤ p - 3 := fun i ↦ by
            by_cases hij : i = j₀
            · subst hij; have := ((u₀ + s • ub) i).val_lt; omega
            · simpa [s, hub_other i hij] using hu₀_other i hij
          rcases hc with ⟨-, hyA⟩ | ⟨huB, -⟩ | ⟨huC, -⟩
          · exact hyA
          · exact ((mem_prefixB_iff.mp huB).2 hall_le).elim
          · obtain ⟨j, hj_val, -⟩ := mem_prefixC_iff.mp huC; have := hall_le j; omega
      exact not_three_layer_progression hp a' b' ha'_B ha'b'_C hrest_A
    · obtain ⟨j₁, j₂, hj₁, hj₂, hj₁₂⟩ := Finset.one_lt_card_iff.mp hcard2
      have hub₁ : ub j₁ ≠ 0 := (Finset.mem_filter.mp hj₁).2
      have hub₂ : ub j₂ ≠ 0 := (Finset.mem_filter.mp hj₂).2
      let t₁ : ZMod p := (((p - 1 : ℕ) : ZMod p) - u₀ j₁) * (ub j₁)⁻¹
      let t₂ : ZMod p := (((p - 1 : ℕ) : ZMod p) - u₀ j₂) * (ub j₂)⁻¹
      have ht₁_val : ((u₀ + t₁ • ub) j₁).val = p - 1 := ap_coord_val_at u₀ ub hub₁ (by omega)
      have ht₂_val : ((u₀ + t₂ • ub) j₂).val = p - 1 := ap_coord_val_at u₀ ub hub₂ (by omega)
      have ht₁₂_ne : t₁ ≠ t₂ := fun heq ↦ by
        rw [← heq] at ht₂_val
        rcases hmem t₁ with ⟨huA, -⟩ | ⟨huB, -⟩ | ⟨huC, -⟩
        · have := mem_prefixA_iff.mp huA j₁; omega
        · have := (mem_prefixB_iff.mp huB).1 j₁; omega
        · obtain ⟨j, -, hj_rest⟩ := mem_prefixC_iff.mp huC
          by_cases hjj₁ : j = j₁
          · subst hjj₁; have := hj_rest j₂ hj₁₂.symm; omega
          · have := hj_rest j₁ (Ne.symm hjj₁); omega
      have hy_t₁ : (y₀ + t₁ • yb) 0 = (y₀ + t₁ • yb) 1 := by
        rcases hmem t₁ with ⟨huA, -⟩ | ⟨huB, -⟩ | ⟨-, hyC⟩
        · have := mem_prefixA_iff.mp huA j₁; omega
        · have := (mem_prefixB_iff.mp huB).1 j₁; omega
        · exact (mem_layerC_iff.mp hyC).1
      have hy_t₂ : (y₀ + t₂ • yb) 0 = (y₀ + t₂ • yb) 1 := by
        rcases hmem t₂ with ⟨huA, -⟩ | ⟨huB, -⟩ | ⟨-, hyC⟩
        · have := mem_prefixA_iff.mp huA j₂; omega
        · have := (mem_prefixB_iff.mp huB).1 j₂; omega
        · exact (mem_layerC_iff.mp hyC).1
      have hyb_diag : yb 0 = yb 1 := by
        have hdiff : (t₁ - t₂) * (yb 0 - yb 1) = 0 := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hy_t₁ hy_t₂
          linear_combination hy_t₁ - hy_t₂
        exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr ht₁₂_ne))
      have hy₀_diag : y₀ 0 = y₀ 1 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hyb_diag] at hy_t₁
        exact add_right_cancel hy_t₁
      let s₁ : ZMod p := (((p - 2 : ℕ) : ZMod p) - u₀ j₁) * (ub j₁)⁻¹
      have hs₁_val : ((u₀ + s₁ • ub) j₁).val = p - 2 := ap_coord_val_at u₀ ub hub₁ (by omega)
      rcases hmem s₁ with ⟨huA, -⟩ | ⟨-, hyB⟩ | ⟨huC, -⟩
      · have := mem_prefixA_iff.mp huA j₁; omega
      · exact (mem_layerB_iff.mp hyB).1 (by simp [hy₀_diag, hyb_diag])
      · obtain ⟨j, hj_val, hj_rest⟩ := mem_prefixC_iff.mp huC
        by_cases hjj₁ : j = j₁ <;> [subst hjj₁; have := hj_rest j₁ (Ne.symm hjj₁)] <;> omega
  · have hemp : highDimSet p n = ∅ := by simp [highDimSet, hn2]
    rw [hemp, Finset.coe_empty]
    exact isAPFree_empty (Fact.out : p.Prime).one_lt.le

/-- Discrete general-dimension lower bound for `maxAPFreeCard p n (ZMod p)` when `p ≥ 3` and
`n ≥ 3`. -/
theorem maxAPFreeCard_highDim_nat {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (hn : 3 ≤ n) :
    (p - 1) ^ n + (n - 2) * ((p - 1) / 2) * (p - 2) ^ (n - 3) ≤ maxAPFreeCard p n (ZMod p) := by
  rw [← card_highDimSet hp hn]; exact (isAPFree_highDimSet hp).card_le_maxAPFreeCard

/-- Real-valued general-dimension lower bound
$r_p(\mathbb{F}_p^n) \ge (p - 1)^n + \frac{n - 2}{2}(p - 1)(p - 2)^{n - 3}$ for primes $p \ge 3$
and all $n \in \mathbb{N}$. -/
theorem maxAPFreeCard_ge_highDim {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (n : ℕ) :
    ((p - 1 : ℝ) ^ n + ((n : ℝ) - 2) / 2 * (p - 1 : ℝ) * (p - 2 : ℝ) ^ ((n : ℤ) - 3)) ≤
      (maxAPFreeCard p n (ZMod p) : ℝ) := by
  have hp1_cast : (((p - 1 : ℕ) : ℝ)) = (p - 1 : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  by_cases hn : 3 ≤ n
  · have hnat : (((p - 1) ^ n + (n - 2) * ((p - 1) / 2) * (p - 2) ^ (n - 3) : ℕ) : ℝ) ≤
        (maxAPFreeCard p n (ZMod p) : ℝ) := by exact_mod_cast maxAPFreeCard_highDim_nat hp hn
    have hp2_cast : (((p - 2 : ℕ) : ℝ)) = (p - 2 : ℝ) := by
      rw [Nat.cast_sub (by omega)]; norm_num
    have hn2_cast : (((n - 2 : ℕ) : ℝ)) = (n : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    have hhalf_cast : ((((p - 1) / 2 : ℕ) : ℝ)) = (p - 1 : ℝ) / 2 := by
      have h2 : (2 : ℝ) * (((p - 1) / 2 : ℕ) : ℝ) = (((p - 1 : ℕ) : ℝ)) := by
        exact_mod_cast two_mul_half_sub_one hp
      rw [hp1_cast] at h2; linarith
    have hzpow : (p - 2 : ℝ) ^ ((n : ℤ) - 3) = (p - 2 : ℝ) ^ (n - 3) := by
      rw [show ((n : ℤ) - 3) = ((n - 3 : ℕ) : ℤ) by omega, zpow_natCast]
    push_cast at hnat
    rw [hp1_cast, hp2_cast, hn2_cast, hhalf_cast] at hnat
    rw [hzpow]; linarith
  · have hbase : (p - 1 : ℝ) ^ n ≤ (maxAPFreeCard p n (ZMod p) : ℝ) := by
      have hcast : (((p - 1) ^ n : ℕ) : ℝ) ≤ (maxAPFreeCard p n (ZMod p) : ℝ) := by
        exact_mod_cast pow_pred_le_maxAPFreeCard p n
      simpa [hp1_cast] using hcast
    have hn_le : (n : ℝ) - 2 ≤ 0 := by
      have : (n : ℝ) ≤ 2 := by exact_mod_cast (show n ≤ 2 by omega)
      linarith
    have hp_ge : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hterm_nonpos :
        ((n : ℝ) - 2) / 2 * (p - 1 : ℝ) * (p - 2 : ℝ) ^ ((n : ℤ) - 3) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
        (zpow_nonneg (by linarith) _)
    linarith

/-! ## Three-Dimensional $\sqrt{p}$ Construction `highPrimeSet` -/

private lemma sqrt_prime_bounds {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    2 ≤ Nat.sqrt p ∧
    Nat.sqrt p ≤ p - 2 ∧
    1 ≤ p % Nat.sqrt p ∧
    Nat.sqrt p * (p / Nat.sqrt p) ≤ p - 1 ∧
    (p / Nat.sqrt p) * Nat.sqrt p ≤ p - 1 ∧
    2 ≤ p / Nat.sqrt p ∧
    p / Nat.sqrt p < p ∧
    Nat.sqrt p + p / Nat.sqrt p ≤ p := by
  have hk2 : 2 ≤ Nat.sqrt p := Nat.le_sqrt.mpr (by omega)
  have hkk : Nat.sqrt p * Nat.sqrt p ≤ p := Nat.sqrt_le p
  have h2k : 2 * Nat.sqrt p ≤ Nat.sqrt p * Nat.sqrt p := Nat.mul_le_mul_right _ hk2
  have hk_le_p2 : Nat.sqrt p ≤ p - 2 := by omega
  have hnot_dvd : ¬ (Nat.sqrt p ∣ p) := fun hdvd ↦ by
    rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd _ hdvd with h1 | hp' <;> omega
  have hmod_pos : 1 ≤ p % Nat.sqrt p := by
    have : p % Nat.sqrt p ≠ 0 := fun h0 ↦ hnot_dvd (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hdiv_mod : Nat.sqrt p * (p / Nat.sqrt p) + p % Nat.sqrt p = p :=
    Nat.div_add_mod p (Nat.sqrt p)
  have hkt_le : Nat.sqrt p * (p / Nat.sqrt p) ≤ p - 1 := by omega
  have htk_le : (p / Nat.sqrt p) * Nat.sqrt p ≤ p - 1 := by rw [mul_comm]; exact hkt_le
  have ht2 : 2 ≤ p / Nat.sqrt p := by
    have : Nat.sqrt p ≤ p / Nat.sqrt p := (Nat.le_div_iff_mul_le (by omega)).mpr hkk
    omega
  have ht_lt : p / Nat.sqrt p < p := by
    have : 2 * (p / Nat.sqrt p) ≤ Nat.sqrt p * (p / Nat.sqrt p) := Nat.mul_le_mul_right _ hk2
    omega
  have hsum_le : Nat.sqrt p + p / Nat.sqrt p ≤ p := by
    have : 2 * (p / Nat.sqrt p) ≤ Nat.sqrt p * (p / Nat.sqrt p) := Nat.mul_le_mul_right _ hk2
    omega
  exact ⟨hk2, hk_le_p2, hmod_pos, hkt_le, htk_le, ht2, ht_lt, hsum_le⟩

private def gridK (p : ℕ) : Finset (ZMod p) := zmodInterval p 0 (Nat.sqrt p - 1)

private def gridT (p : ℕ) : Finset (ZMod p) :=
  (Finset.Icc 1 (p / Nat.sqrt p)).image fun j : ℕ ↦ ((j * Nat.sqrt p - 1 : ℕ) : ZMod p)

private lemma mem_gridK_iff {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) {z : ZMod p} :
    z ∈ gridK p ↔ z.val < Nat.sqrt p := by
  obtain ⟨hk2, hk_le_p2, _, _, _, _, _, _⟩ := sqrt_prime_bounds hp
  rw [gridK, mem_zmodInterval_iff_val (by omega)]; omega

private lemma mem_gridT_iff {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) {z : ZMod p} :
    z ∈ gridT p ↔ ∃ j ∈ Finset.Icc 1 (p / Nat.sqrt p), z.val = j * Nat.sqrt p - 1 := by
  obtain ⟨hk2, _, _, _, htk_le, _, _, _⟩ := sqrt_prime_bounds hp
  simp only [gridT, Finset.mem_image]
  refine ⟨fun ⟨j, hj, hzj⟩ ↦ ?_,
    fun ⟨j, hj, hval⟩ ↦ ⟨j, hj, by rw [← hval, ZMod.natCast_zmod_val]⟩⟩
  have hjk_le : j * Nat.sqrt p ≤ (p / Nat.sqrt p) * Nat.sqrt p :=
    Nat.mul_le_mul_right _ (Finset.mem_Icc.mp hj).2
  exact ⟨j, hj, hzj ▸ ZMod.val_natCast_of_lt (by omega)⟩

private lemma card_gridK {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    (gridK p).card = Nat.sqrt p := by
  obtain ⟨hk2, hk_le_p2, _, _, _, _, _, _⟩ := sqrt_prime_bounds hp
  rw [gridK, card_zmodInterval (by omega) (by omega)]; omega

private lemma card_gridT {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    (gridT p).card = p / Nat.sqrt p := by
  obtain ⟨hk2, _, _, _, htk_le, ht2, _, _⟩ := sqrt_prime_bounds hp
  have hinj : Set.InjOn (fun j : ℕ ↦ ((j * Nat.sqrt p - 1 : ℕ) : ZMod p))
      (Finset.Icc 1 (p / Nat.sqrt p)) := fun j₁ hj₁ j₂ hj₂ heq ↦ by
    rw [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
    have h1 := Nat.mul_le_mul_right (Nat.sqrt p) hj₁.2
    have h2 := Nat.mul_le_mul_right (Nat.sqrt p) hj₂.2
    have hv := congr_arg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    have : 1 ≤ j₁ * Nat.sqrt p := Nat.mul_pos hj₁.1 (by omega)
    have : 1 ≤ j₂ * Nat.sqrt p := Nat.mul_pos hj₂.1 (by omega)
    exact Nat.eq_of_mul_eq_mul_right (by omega) (show j₁ * Nat.sqrt p = j₂ * Nat.sqrt p by omega)
  rw [gridT, Finset.card_image_of_injOn hinj, Nat.card_Icc]; omega

/-- Three-dimensional progression-free construction in `(Fin 3 → ZMod p)` using modular grid steps
of width `k = Nat.sqrt p` and count `t = p / k`. -/
def highPrimeSet (p : ℕ) [NeZero p] : Finset (Fin 3 → ZMod p) :=
  let k := Nat.sqrt p
  let t := p / k
  let T := (Finset.Icc 1 t).image fun j ↦ j * k - 1
  Finset.univ.filter fun x ↦
    ((x 0).val ≤ p - 3 ∧ (x 1).val ≤ p - 2 ∧ (x 2).val ≤ p - 2) ∨
    ((x 0).val = p - 2 ∧ x 1 ≠ x 2 ∧
      ¬ (((x 1).val < k ∨ (x 1).val = p - 1) ∧ ((x 2).val ∈ T ∨ (x 2).val = p - 1))) ∨
    ((x 0).val = p - 1 ∧ (x 1).val < k ∧ (x 2).val ∈ T)

theorem highPrimeSet_def (p : ℕ) [NeZero p] :
    highPrimeSet p =
      let k := Nat.sqrt p
      let t := p / k
      let T := (Finset.Icc 1 t).image fun j ↦ j * k - 1
      Finset.univ.filter fun x ↦
        ((x 0).val ≤ p - 3 ∧ (x 1).val ≤ p - 2 ∧ (x 2).val ≤ p - 2) ∨
        ((x 0).val = p - 2 ∧ x 1 ≠ x 2 ∧
          ¬ (((x 1).val < k ∨ (x 1).val = p - 1) ∧ ((x 2).val ∈ T ∨ (x 2).val = p - 1))) ∨
        ((x 0).val = p - 1 ∧ (x 1).val < k ∧ (x 2).val ∈ T) := by
  rfl

@[simp, grind =]
theorem mem_highPrimeSet_iff {p : ℕ} [NeZero p] {x : Fin 3 → ZMod p} :
    x ∈ highPrimeSet p ↔
      let k := Nat.sqrt p
      let t := p / k
      ((x 0).val ≤ p - 3 ∧ (x 1).val ≤ p - 2 ∧ (x 2).val ≤ p - 2) ∨
      ((x 0).val = p - 2 ∧ x 1 ≠ x 2 ∧
        ¬ (((x 1).val < k ∨ (x 1).val = p - 1) ∧
           ((∃ j ∈ Finset.Icc 1 t, (x 2).val = j * k - 1) ∨ (x 2).val = p - 1))) ∨
      ((x 0).val = p - 1 ∧ (x 1).val < k ∧ ∃ j ∈ Finset.Icc 1 t, (x 2).val = j * k - 1) := by
  simp only [highPrimeSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  simp only [@eq_comm _ _ (x 2).val]

/-- For prime `p ≥ 5`, `highPrimeSet p` has cardinality
`(p - 1) ^ 3 + p - Nat.sqrt p - p / Nat.sqrt p`. -/
theorem card_highPrimeSet {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    (highPrimeSet p).card = (p - 1) ^ 3 + p - Nat.sqrt p - p / Nat.sqrt p := by
  obtain ⟨hk2, hk_le_p2, _, hkt_le, htk_le, ht2, ht_lt, hsum_le⟩ := sqrt_prime_bounds hp
  let p1 : ZMod p := ((p - 1 : ℕ) : ZMod p)
  have hp1_val : p1.val = p - 1 := ZMod.val_natCast_of_lt (by omega)
  have hp1_notK : p1 ∉ gridK p := by rw [mem_gridK_iff hp, hp1_val]; omega
  have hp1_notT : p1 ∉ gridT p := by
    rw [mem_gridT_iff hp]; rintro ⟨j, hj, hval⟩
    have := Nat.mul_le_mul_right (Nat.sqrt p) (Finset.mem_Icc.mp hj).2; omega
  let k1 : ZMod p := ((Nat.sqrt p - 1 : ℕ) : ZMod p)
  have hk1_val : k1.val = Nat.sqrt p - 1 := ZMod.val_natCast_of_lt (by omega)
  have hk1_ne_p1 : k1 ≠ p1 := fun h ↦ by have := congr_arg ZMod.val h; omega
  have hinter_KT : insert p1 (gridK p) ∩ insert p1 (gridT p) = {k1, p1} := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, mem_gridK_iff hp, mem_gridT_iff hp,
      Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨hz1 | hzk, hz2 | ⟨j, hj, hzj⟩⟩
      · exact Or.inr hz1
      · exfalso
        have := Nat.mul_le_mul_right (Nat.sqrt p) (Finset.mem_Icc.mp hj).2
        rw [hz1, hp1_val] at hzj; omega
      · rw [hz2, hp1_val] at hzk; omega
      · left
        rw [Finset.mem_Icc] at hj
        have hj1 : j = 1 := by
          by_contra hne
          have : 2 * Nat.sqrt p ≤ j * Nat.sqrt p := Nat.mul_le_mul_right _ (by omega)
          omega
        rw [hj1, one_mul] at hzj
        exact ZMod.val_injective p (hzj.trans hk1_val.symm)
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (by omega),
          Or.inr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by simp [hk1_val]⟩⟩
      · exact ⟨Or.inl rfl, Or.inl rfl⟩
  have hlayer_low : ∀ r : ZMod p, r.val ≤ p - 3 →
      (layer3D (highPrimeSet p) r).card = (p - 1) ^ 2 := fun r hr ↦ by
    have heq : layer3D (highPrimeSet p) r = layerA p := by
      ext y; rw [mem_layer3D_iff, mem_highPrimeSet_iff, mem_layerA_iff]; dsimp only
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      have hf1 : ¬ (r.val = p - 2) := by omega
      have hf2 : ¬ (r.val = p - 1) := by omega
      simp [hr, hf1, hf2]
    rw [heq, card_layerA]
  have hub_le : p + Nat.sqrt p * (p / Nat.sqrt p) + Nat.sqrt p + p / Nat.sqrt p - 1 ≤ p ^ 2 := by
    have hp5 : 5 * p ≤ p ^ 2 := by nlinarith
    omega
  have hlayer_p2 :
      (layer3D (highPrimeSet p) ((p - 2 : ℕ) : ZMod p)).card =
        p ^ 2 - (p + Nat.sqrt p * (p / Nat.sqrt p) + Nat.sqrt p + p / Nat.sqrt p - 1) := by
    let D : Finset (Fin 2 → ZMod p) := Finset.univ.filter fun y ↦ y 0 = y 1
    let R : Finset (Fin 2 → ZMod p) :=
      Fintype.piFinset ![insert p1 (gridK p), insert p1 (gridT p)]
    have heq : layer3D (highPrimeSet p) ((p - 2 : ℕ) : ZMod p) = (D ∪ R)ᶜ := by
      ext y; rw [mem_layer3D_iff, mem_highPrimeSet_iff]; dsimp only
      have hr_val : (((p - 2 : ℕ) : ZMod p)).val = p - 2 := ZMod.val_natCast_of_lt (by omega)
      have hyR : y ∈ R ↔ ((y 0).val < Nat.sqrt p ∨ (y 0).val = p - 1) ∧
          ((∃ j ∈ Finset.Icc 1 (p / Nat.sqrt p), (y 1).val = j * Nat.sqrt p - 1) ∨
            (y 1).val = p - 1) := by
        simp only [R, Fintype.mem_piFinset, Fin.forall_fin_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Finset.mem_insert, mem_gridK_iff hp, mem_gridT_iff hp,
          p1, eq_natCast_iff_val (by omega : p - 1 < p), or_comm]
      have hf1 : ¬ (p - 2 ≤ p - 3) := by omega
      have hf2 : ¬ (p - 2 = p - 1) := by omega
      simp only [Finset.mem_compl, Finset.mem_union, D, Finset.mem_filter, Finset.mem_univ,
        true_and, hyR, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, hr_val, hf1, hf2, false_and, true_and, false_or,
        or_false]
      exact not_or.symm
    have hcardR : R.card = (Nat.sqrt p + 1) * (p / Nat.sqrt p + 1) := by
      rw [Fintype.card_piFinset, Fin.prod_univ_two]
      simp [Finset.card_insert_of_notMem hp1_notK, Finset.card_insert_of_notMem hp1_notT,
        card_gridK hp, card_gridT hp]
    have hcardDR : (D ∩ R).card = 2 := by
      have hDR : D ∩ R = (insert p1 (gridK p) ∩ insert p1 (gridT p)).image
          (fun z : ZMod p ↦ ![z, z]) := by
        ext y
        simp only [D, R, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
          Fintype.mem_piFinset, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Finset.mem_image]
        exact ⟨fun ⟨h01, hy0, hy1⟩ ↦
            ⟨y 0, ⟨hy0, h01 ▸ hy1⟩, by ext r; fin_cases r <;> simp [h01]⟩,
          fun ⟨z, ⟨hzK, hzT⟩, h⟩ ↦ by rw [← h]; exact ⟨rfl, hzK, hzT⟩⟩
      rw [hDR, Finset.card_image_of_injective _ (fun z₁ z₂ h ↦ congr_fun h 0), hinter_KT,
        Finset.card_pair hk1_ne_p1]
    have hcard_union :
        (D ∪ R).card = p + Nat.sqrt p * (p / Nat.sqrt p) + Nat.sqrt p + p / Nat.sqrt p - 1 := by
      have hunion := Finset.card_union_add_card_inter D R
      have hcardD : D.card = p := card_diag2 p
      rw [hcardD, hcardR, hcardDR] at hunion
      have hmul : (Nat.sqrt p + 1) * (p / Nat.sqrt p + 1) =
          Nat.sqrt p * (p / Nat.sqrt p) + Nat.sqrt p + p / Nat.sqrt p + 1 := by ring
      omega
    have htot : (D ∪ R)ᶜ.card + (D ∪ R).card = p ^ 2 := by
      rw [add_comm, Finset.card_add_card_compl]; simp [sq]
    rw [heq]; omega
  have hlayer_p1 : (layer3D (highPrimeSet p) p1).card = Nat.sqrt p * (p / Nat.sqrt p) := by
    have heq : layer3D (highPrimeSet p) p1 = Fintype.piFinset ![gridK p, gridT p] := by
      ext y; rw [mem_layer3D_iff, mem_highPrimeSet_iff]; dsimp only
      have hf1 : ¬ (p - 1 ≤ p - 3) := by omega
      have hf2 : ¬ (p - 1 = p - 2) := by omega
      simp [Fintype.mem_piFinset, Fin.forall_fin_two, mem_gridK_iff hp, mem_gridT_iff hp,
        hp1_val, hf1, hf2]
    rw [heq, Fintype.card_piFinset, Fin.prod_univ_two]; simp [card_gridK hp, card_gridT hp]
  rw [card_eq_sum_card_layer3D]
  let p2 : ZMod p := ((p - 2 : ℕ) : ZMod p)
  have hp2_ne_p1 : p2 ≠ p1 := fun h ↦ by
    have hv := congr_arg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega), hp1_val] at hv; omega
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p1),
    ← Finset.add_sum_erase (Finset.univ.erase p1) _
      (Finset.mem_erase.mpr ⟨hp2_ne_p1, Finset.mem_univ p2⟩)]
  have hrest_eq : Finset.erase (Finset.univ.erase p1) p2 = zmodInterval p 0 (p - 3) := by
    ext r
    rw [Finset.mem_erase, Finset.mem_erase, mem_zmodInterval_iff_val (by omega)]
    dsimp only [p1, p2]
    rw [ne_eq, eq_natCast_iff_val (by omega : p - 2 < p),
      ne_eq, eq_natCast_iff_val (by omega : p - 1 < p)]
    have hr_lt := r.val_lt
    simp only [Finset.mem_univ, and_true, Nat.zero_le, true_and]
    omega
  have hsum_low : (∑ r ∈ Finset.erase (Finset.univ.erase p1) p2,
      (layer3D (highPrimeSet p) r).card) = (p - 2) * (p - 1) ^ 2 := by
    rw [hrest_eq]
    have hcongr : (∑ r ∈ zmodInterval p 0 (p - 3), (layer3D (highPrimeSet p) r).card) =
        ∑ _ ∈ zmodInterval p 0 (p - 3), (p - 1) ^ 2 :=
      Finset.sum_congr rfl fun r hr ↦ hlayer_low r ((mem_zmodInterval_iff_val (by omega)).mp hr).2
    rw [hcongr, Finset.sum_const, card_zmodInterval (by omega) (by omega), smul_eq_mul]
    congr 1; omega
  rw [hlayer_p1, hlayer_p2, hsum_low]
  have hpoly : (p - 2) * (p - 1) ^ 2 + p ^ 2 = (p - 1) ^ 3 + 2 * p - 1 := by
    zify [show 2 ≤ p by omega, show 1 ≤ p by omega, show 1 ≤ (p - 1) ^ 3 + 2 * p by omega]
    ring
  omega

/-- For prime `p ≥ 5`, `highPrimeSet p` is `p`-progression-free. -/
theorem isAPFree_highPrimeSet {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    IsAPFree p (highPrimeSet p : Set (Fin 3 → ZMod p)) := by
  obtain ⟨hk2, hk_le_p2, _, hkt_le, htk_le, ht2, ht_lt, _⟩ := sqrt_prime_bounds hp
  set k := Nat.sqrt p
  set t := p / k
  have hdiv_mod : t * k + p % k = p := by rw [mul_comm]; exact Nat.div_add_mod p k
  have hmod_lt : p % k < k := Nat.mod_lt p (by omega)
  refine isAPFree_prime_of_forall_line fun a b hb hall ↦ ?_
  by_cases hb0 : b 0 = 0
  · let a' : Fin 2 → ZMod p := ![a 1, a 2]
    let b' : Fin 2 → ZMod p := ![b 1, b 2]
    have hb'_ne : b' ≠ 0 := fun h0 ↦ hb <| by
      ext r; fin_cases r <;> [exact hb0; exact congr_fun h0 0; exact congr_fun h0 1]
    have hlayer_all : ∀ s : ZMod p, a' + s • b' ∈ layer3D (highPrimeSet p) (a 0) := fun s ↦ by
      rw [mem_layer3D_iff]
      have heq : ![a 0, (a' + s • b') 0, (a' + s • b') 1] = a + s • b := by
        ext r; fin_cases r <;> simp [a', b', hb0]
      exact heq.symm ▸ hall s
    by_cases ha0_p2 : (a 0).val = p - 2
    · by_cases hpar : b 1 = b 2
      · have hb1_ne : b 1 ≠ 0 := fun h0 ↦ hb'_ne (by ext r; fin_cases r <;> simp [b', h0, ← hpar])
        let c : ZMod p := a 2 - a 1
        by_cases hc0 : c = 0
        · have ha12 : a 1 = a 2 := (sub_eq_zero.mp hc0).symm
          have hmem := mem_highPrimeSet_iff.mp (hall 0)
          rw [zero_smul, add_zero] at hmem
          rcases hmem with ⟨h, -⟩ | ⟨-, hne, -⟩ | ⟨h, -⟩ <;> [omega; exact hne ha12; omega]
        · have hc_pos : 1 ≤ c.val :=
            Nat.one_le_iff_ne_zero.mpr (by simpa [ZMod.val_eq_zero] using hc0)
          have hc_le : c.val ≤ p - 1 := by have := c.val_lt; omega
          have hshift : ∀ i : ℕ, i < k →
              (((a + (((i : ZMod p) - a 1) * (b 1)⁻¹) • b) 1).val = i ∧
               (a + (((i : ZMod p) - a 1) * (b 1)⁻¹) • b) 2 = ((c.val + i : ℕ) : ZMod p)) :=
            fun i hi ↦ ⟨ap_coord_val_at a b hb1_ne (by omega), by
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hpar]
              rw [mul_assoc, inv_mul_cancel₀ hb1_ne, mul_one]
              calc
                a 2 + ((i : ZMod p) - a 1) = c + (i : ZMod p) := by simp [c]; ring
                _ = (c.val : ZMod p) + (i : ZMod p) := by rw [ZMod.natCast_zmod_val]
                _ = ((c.val + i : ℕ) : ZMod p) := by push_cast; rfl⟩
          by_cases hctk : c.val ≤ t * k - 1
          · let j : ℕ := c.val / k + 1
            let i : ℕ := j * k - 1 - c.val
            have hdiv_c : k * (c.val / k) + c.val % k = c.val := Nat.div_add_mod c.val k
            have hmod_c : c.val % k < k := Nat.mod_lt c.val (by omega)
            have hj_mul : j * k = k * (c.val / k) + k := by dsimp [j]; ring
            have hj_le_t : j ≤ t := by
              by_contra hgt
              have h1 : t * k ≤ (c.val / k) * k := Nat.mul_le_mul_right k (by omega)
              have h2 : (c.val / k) * k ≤ c.val := Nat.div_mul_le_self c.val k
              omega
            have hi_lt : i < k := by omega
            let s : ZMod p := ((i : ZMod p) - a 1) * (b 1)⁻¹
            obtain ⟨hs1, hs2⟩ := hshift i hi_lt
            have hs1_lt : ((a + s • b) 1).val < k := hs1.trans_lt hi_lt
            have hs0 : ((a + s • b) 0).val = p - 2 := by simpa [hb0] using ha0_p2
            have hs2_val : ((a + s • b) 2).val = j * k - 1 := by
              have hsum : c.val + i = j * k - 1 := by omega
              have hjk_lt : j * k - 1 < p := by
                have := Nat.mul_le_mul_right k hj_le_t; omega
              rw [hs2, hsum, ZMod.val_natCast_of_lt hjk_lt]
            have hmem := mem_highPrimeSet_iff.mp (hall s); dsimp only at hmem
            rcases hmem with ⟨h0, -⟩ | ⟨-, -, hnot⟩ | ⟨h0, -⟩
            · omega
            · exact hnot ⟨Or.inl hs1_lt,
                Or.inl ⟨j, Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 _, hj_le_t⟩, hs2_val⟩⟩
            · omega
          · let i : ℕ := p - 1 - c.val
            have hi_lt : i < k := by omega
            let s : ZMod p := ((i : ZMod p) - a 1) * (b 1)⁻¹
            obtain ⟨hs1, hs2⟩ := hshift i hi_lt
            have hs1_lt : ((a + s • b) 1).val < k := hs1.trans_lt hi_lt
            have hs0 : ((a + s • b) 0).val = p - 2 := by simpa [hb0] using ha0_p2
            have hs2_val : ((a + s • b) 2).val = p - 1 := by
              rw [hs2, show c.val + i = p - 1 by omega, ZMod.val_natCast_of_lt (by omega)]
            have hmem := mem_highPrimeSet_iff.mp (hall s); dsimp only at hmem
            rcases hmem with ⟨h0, -⟩ | ⟨-, -, hnot⟩ | ⟨h0, -⟩
            · omega
            · exact hnot ⟨Or.inl hs1_lt, Or.inr hs2_val⟩
            · omega
      · have hsub : b 1 - b 2 ≠ 0 := sub_ne_zero.mpr hpar
        let s : ZMod p := (a 2 - a 1) * (b 1 - b 2)⁻¹
        have hs0 : ((a + s • b) 0).val = p - 2 := by simpa [hb0] using ha0_p2
        have hs12 : (a + s • b) 1 = (a + s • b) 2 := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, s]
          have hcalc : (a 1 + (a 2 - a 1) * (b 1 - b 2)⁻¹ * b 1) -
              (a 2 + (a 2 - a 1) * (b 1 - b 2)⁻¹ * b 2) =
              (a 1 - a 2) + (a 2 - a 1) * ((b 1 - b 2)⁻¹ * (b 1 - b 2)) := by ring
          rw [inv_mul_cancel₀ hsub, mul_one] at hcalc
          exact sub_eq_zero.mp (by linear_combination hcalc)
        rcases mem_highPrimeSet_iff.mp (hall s) with ⟨h0, -⟩ | ⟨-, hne, -⟩ | ⟨h0, -⟩
        · omega
        · exact hne hs12
        · omega
    · by_cases ha0_le : (a 0).val ≤ p - 3
      · have hsub : layer3D (highPrimeSet p) (a 0) ⊆ layerA p := fun y hy ↦ by
          rw [mem_layer3D_iff, mem_highPrimeSet_iff] at hy; rw [mem_layerA_iff]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons] at hy
          rcases hy with ⟨-, hy1, hy2⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ <;> [exact ⟨hy1, hy2⟩; omega; omega]
        exact not_forall_line_of_isAPFree isAPFree_layerA hb'_ne fun s ↦ hsub (hlayer_all s)
      · have hsub : layer3D (highPrimeSet p) (a 0) ⊆ Fintype.piFinset ![gridK p, gridT p] :=
          fun y hy ↦ by
            rw [mem_layer3D_iff, mem_highPrimeSet_iff] at hy; dsimp only at hy
            simp only [Fintype.mem_piFinset, Fin.forall_fin_two, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
              mem_gridK_iff hp, mem_gridT_iff hp] at hy ⊢
            rcases hy with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨-, hy1, hy2⟩ <;> [omega; omega; exact ⟨hy1, hy2⟩]
        have hcard_lt : (layer3D (highPrimeSet p) (a 0)).card < p := by
          have hle := Finset.card_le_card hsub
          rw [Fintype.card_piFinset, Fin.prod_univ_two] at hle
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, card_gridK hp, card_gridT hp]
            at hle
          change (layer3D (highPrimeSet p) (a 0)).card ≤ k * t at hle
          omega
        exact not_forall_line_of_isAPFree (isAPFree_of_card_lt hcard_lt) hb'_ne hlayer_all
  · let s₀ : ZMod p := (((p - 2 : ℕ) : ZMod p) - a 0) * (b 0)⁻¹
    let a' : Fin 3 → ZMod p := a + s₀ • b
    let b' : Fin 3 → ZMod p := (b 0)⁻¹ • b
    have hp21 : ((p - 2 : ℕ) : ZMod p) + 1 = ((p - 1 : ℕ) : ZMod p) := by
      have : ((p - 2 + 1 : ℕ) : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by congr 1; omega
      simpa using this
    have hparam : ∀ c : ZMod p, a + (s₀ + c * (b 0)⁻¹) • b = a' + c • b' := fun c ↦ by
      ext r; simp [a', b', add_mul, mul_assoc, add_assoc]
    have hparam0 : ∀ c : ZMod p, (a' + c • b') 0 = ((p - 2 : ℕ) : ZMod p) + c := fun c ↦ by
      rw [← hparam c]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, s₀]
      rw [add_mul, mul_assoc, inv_mul_cancel₀ hb0, mul_one, mul_assoc,
        inv_mul_cancel₀ hb0, mul_one]; ring
    have hz_all : ∀ c : ZMod p, a' + c • b' ∈ highPrimeSet p := fun c ↦
      hparam c ▸ hall (s₀ + c * (b 0)⁻¹)
    have hz0 : ¬ (((a' 1).val < k ∨ (a' 1).val = p - 1) ∧
        ((∃ j ∈ Finset.Icc 1 t, (a' 2).val = j * k - 1) ∨ (a' 2).val = p - 1)) := by
      have ha'0 : (a' 0).val = p - 2 := by
        have h0 := hparam0 0; simp only [zero_smul, add_zero] at h0
        rw [h0, ZMod.val_natCast_of_lt (by omega)]
      have hm0 := mem_highPrimeSet_iff.mp (hz_all 0)
      rw [zero_smul, add_zero] at hm0; dsimp only at hm0
      rcases hm0 with ⟨h0, -⟩ | ⟨-, -, hnot⟩ | ⟨h0, -⟩ <;> [omega; exact hnot; omega]
    have hz1 : ((a' + b') 1).val < k ∧ ∃ j ∈ Finset.Icc 1 t, ((a' + b') 2).val = j * k - 1 := by
      have ha'1 : ((a' + b') 0).val = p - 1 := by
        have h1 := hparam0 1; simp only [one_smul] at h1
        rw [h1, hp21, ZMod.val_natCast_of_lt (by omega)]
      have hm1 := mem_highPrimeSet_iff.mp (hz_all 1)
      rw [one_smul] at hm1; dsimp only at hm1
      rcases hm1 with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨-, hy1, hy2⟩ <;> [omega; omega; exact ⟨hy1, hy2⟩]
    have hz_rest : ∀ c : ZMod p, c ≠ 0 → c ≠ 1 →
        ((a' + c • b') 1).val ≤ p - 2 ∧ ((a' + c • b') 2).val ≤ p - 2 := fun c hc0 hc1 ↦ by
      have hc_ne2 : ((a' + c • b') 0).val ≠ p - 2 := fun hval ↦ hc0 <| add_left_cancel <| by
        rw [← hparam0 c, add_zero]; exact (eq_natCast_iff_val (by omega) _).mpr hval
      have hc_ne1 : ((a' + c • b') 0).val ≠ p - 1 := fun hval ↦ hc1 <| add_left_cancel <| by
        rw [← hparam0 c, hp21]; exact (eq_natCast_iff_val (by omega) _).mpr hval
      rcases mem_highPrimeSet_iff.mp (hz_all c) with ⟨-, hy1, hy2⟩ | ⟨h0, -⟩ | ⟨h0, -⟩
      · exact ⟨hy1, hy2⟩
      · omega
      · omega
    have hcoord1 : (a' 1).val < k ∨ (a' 1).val = p - 1 := by
      by_cases hb1 : b' 1 = 0
      · left; simpa [hb1] using hz1.1
      · right
        let c : ZMod p := (((p - 1 : ℕ) : ZMod p) - a' 1) * (b' 1)⁻¹
        have hval : ((a' + c • b') 1).val = p - 1 := ap_coord_val_at a' b' hb1 (by omega)
        by_cases hc0 : c = 0
        · simpa [hc0] using hval
        · by_cases hc1 : c = 1
          · rw [hc1, one_smul] at hval; have := hz1.1; omega
          · have := (hz_rest c hc0 hc1).1; omega
    have hcoord2 : (∃ j ∈ Finset.Icc 1 t, (a' 2).val = j * k - 1) ∨ (a' 2).val = p - 1 := by
      by_cases hb2 : b' 2 = 0
      · left; simpa [hb2] using hz1.2
      · right
        let c : ZMod p := (((p - 1 : ℕ) : ZMod p) - a' 2) * (b' 2)⁻¹
        have hval : ((a' + c • b') 2).val = p - 1 := ap_coord_val_at a' b' hb2 (by omega)
        by_cases hc0 : c = 0
        · simpa [hc0] using hval
        · by_cases hc1 : c = 1
          · rw [hc1, one_smul] at hval
            obtain ⟨j, hj, hzj⟩ := hz1.2
            have := Nat.mul_le_mul_right k (Finset.mem_Icc.mp hj).2; omega
          · have := (hz_rest c hc0 hc1).2; omega
    exact hz0 ⟨hcoord1, hcoord2⟩

/-- For prime `p ≥ 5`, `⌊√p⌋ + ⌊p / ⌊√p⌋⌋ ≤ 2 √p`. -/
theorem sqrt_add_div_sqrt_le_two_sqrt {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    (Nat.sqrt p : ℝ) + ((p / Nat.sqrt p : ℕ) : ℝ) ≤ 2 * Real.sqrt p := by
  obtain ⟨hk2, _, _, hkt_le, _, _, _, _⟩ := sqrt_prime_bounds hp
  set k := Nat.sqrt p
  set t := p / k
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hkt_real : (k : ℝ) * (t : ℝ) ≤ (p : ℝ) - 1 := by
    have hcast : ((k * t : ℕ) : ℝ) ≤ (((p - 1 : ℕ) : ℝ)) := by exact_mod_cast hkt_le
    rwa [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one] at hcast
  have hk_le_sqrt : (k : ℝ) ≤ Real.sqrt p := by
    have hsq : (k : ℝ) ^ 2 ≤ (p : ℝ) := by
      have : ((k * k : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sqrt_le p
      simpa [sq] using this
    exact (Real.le_sqrt (Nat.cast_nonneg k) (Nat.cast_nonneg p)).mpr hsq
  have hsqrt_lt : Real.sqrt p < (k : ℝ) + 1 := by
    have hlt : (p : ℝ) < ((k : ℝ) + 1) ^ 2 := by
      have : (p : ℝ) < (((k + 1) * (k + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_sqrt p
      simpa [sq] using this
    exact (Real.sqrt_lt' (by positivity)).mpr hlt
  have hdiff_sq : ((k : ℝ) - Real.sqrt p) ^ 2 ≤ 1 := by nlinarith
  have hsq_p : (Real.sqrt p) ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
  have hmul : (k : ℝ) * ((k : ℝ) + (t : ℝ)) ≤ (k : ℝ) * (2 * Real.sqrt p) := by nlinarith
  exact le_of_mul_le_mul_left hmul hk_pos

/-- Discrete three-dimensional lower bound for `maxAPFreeCard p 3 (ZMod p)` when `p ≥ 5`. -/
theorem maxAPFreeCard_three_nat_ge {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    (p - 1) ^ 3 + p - Nat.sqrt p - p / Nat.sqrt p ≤ maxAPFreeCard p 3 (ZMod p) := by
  rw [← card_highPrimeSet hp]; exact (isAPFree_highPrimeSet hp).card_le_maxAPFreeCard

private lemma sub_two_sqrt_eq_expanded (p : ℕ) :
    ((p - 1 : ℝ) ^ 3 + (p : ℝ) - 2 * Real.sqrt p) =
      (p : ℝ) ^ 3 - 3 * (p : ℝ) ^ 2 + 4 * (p : ℝ) - 2 * Real.sqrt p - 1 := by ring

/-- Three-dimensional lower bound $r_p(\mathbb{F}_p^3) \ge (p - 1)^3 + p - 2\sqrt{p}$ for primes
$p \ge 5$. -/
theorem maxAPFreeCard_three_ge_sub_two_sqrt {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    ((p - 1 : ℝ) ^ 3 + (p : ℝ) - 2 * Real.sqrt p) ≤ (maxAPFreeCard p 3 (ZMod p) : ℝ) := by
  obtain ⟨_, _, _, _, _, _, _, hsum_le⟩ := sqrt_prime_bounds hp
  set k := Nat.sqrt p
  set t := p / k
  have hnat : (((p - 1) ^ 3 + p - k - t : ℕ) : ℝ) ≤ (maxAPFreeCard p 3 (ZMod p) : ℝ) := by
    exact_mod_cast maxAPFreeCard_three_nat_ge hp
  have hsub_eq : (p - 1) ^ 3 + p - k - t = (p - 1) ^ 3 + (p - (k + t)) := by omega
  rw [hsub_eq, Nat.cast_add, Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one,
    Nat.cast_sub hsum_le, Nat.cast_add] at hnat
  have hsqrt := sqrt_add_div_sqrt_le_two_sqrt hp
  linarith

/-- Expanded polynomial form $r_p(\mathbb{F}_p^3) \ge p^3 - 3p^2 + 4p - 2\sqrt{p} - 1$ of the
three-dimensional lower bound for primes $p \ge 5$. -/
theorem maxAPFreeCard_three_ge_expanded {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    ((p : ℝ) ^ 3 - 3 * (p : ℝ) ^ 2 + 4 * (p : ℝ) - 2 * Real.sqrt p - 1) ≤
      (maxAPFreeCard p 3 (ZMod p) : ℝ) := by
  rw [← sub_two_sqrt_eq_expanded p]; exact maxAPFreeCard_three_ge_sub_two_sqrt hp

end Papers.arxiv_2310_03382

end
