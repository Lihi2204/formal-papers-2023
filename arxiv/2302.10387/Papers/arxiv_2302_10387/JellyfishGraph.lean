module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleanor McSpirit, Ken Ono, "Hypergeometry
   and the AGM over Finite Fields", arXiv:2302.10387, https://arxiv.org/abs/2302.10387v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10387.Defs
public import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Jellyfish Graph Structure, Counting Theorems, and Skew-Product Scaling

This module develops the combinatorial and dynamical structure of the finite-field AGM jellyfish
swarm $\mathcal{J}_{\mathbb{F}_q}$ for finite fields $\mathbb{F}_q$ with $q \equiv 3 \pmod 4$:

1. **Square parameter carrier and skew-product bijection**:
   `SquareParam F`, cardinality $(q - 3)/2$, bijectivity of squaring on `squareParams F`,
   the skew-product equivalence `admissiblePairEquiv : AdmissiblePair F ≃ Fˣ × SquareParam F`,
   and Theorem 3.1 (`thm: counts`) giving $\#\mathcal{J}_{\mathbb{F}_q} = (q - 3)(q - 1)/2$ and
   exactly $q - 1$ admissible pairs per square Legendre parameter $\lambda$.
2. **Cycle vertices and jellyfish components**:
   characterization of cycle vertices (`isCycleVertex v ↔ IsSquare (v.a ^ 2 - v.b ^ 2)`),
   preimage classification (`exists_preimage_iff_isCycleVertex`, `agmStep_eq_iff_eq_or_swap`),
   functional graph connectivity, and the jellyfish structure theorem showing each component
   consists of a cycle of length $L$ together with one tentacle of length $1$ attached to each
   cycle vertex, so `#J = 2 * L`.
3. **Scaling action and skew-product period/multiplicity theorem**:
   `scaleJellyfish` and the exact period, jellyfish size, and scaling-orbit cardinality formulas
   relating base Legendre parameter periods to full AGM periods.
4. **Concrete $q = 7$ example**:
   explicit verification of the unique jellyfish of size $12$ in $\mathcal{J}_{\mathbb{F}_7}$
   starting from $(4, 2)$.

## Main declarations

* `Papers.arxiv_2302_10387.SquareParam`, `Papers.arxiv_2302_10387.squareParam_card`,
  `Papers.arxiv_2302_10387.sq_bijective_on_squareParams`,
  `Papers.arxiv_2302_10387.admissiblePairEquiv`: square parameter carrier and skew-product
  bijection.
* `Papers.arxiv_2302_10387.card_admissiblePair`,
  `Papers.arxiv_2302_10387.card_admissiblePair_legendreParam_eq`,
  `Papers.arxiv_2302_10387.legendreParam_eq_iff_exists_scale`: Theorem 3.1 (`thm: counts`).
* `Papers.arxiv_2302_10387.isCycleVertex`, `Papers.arxiv_2302_10387.isCycleVertex_agmStep`,
  `Papers.arxiv_2302_10387.isCycleVertex_swap_iff`,
  `Papers.arxiv_2302_10387.agmStep_eq_iff_eq_or_swap`,
  `Papers.arxiv_2302_10387.exists_preimage_iff_isCycleVertex`,
  `Papers.arxiv_2302_10387.agmStep_bijective_on_cycleVertices`: cycle/tentacle classification.
* `Papers.arxiv_2302_10387.cycleOrbit`, `Papers.arxiv_2302_10387.jellyfish_supp_eq`,
  `Papers.arxiv_2302_10387.jellyfishSize_eq_two_mul_period`: jellyfish component decomposition.
* `Papers.arxiv_2302_10387.scaleJellyfish`,
  `Papers.arxiv_2302_10387.skewProduct_minimalPeriod_eq`,
  `Papers.arxiv_2302_10387.skewProduct_jellyfishSize_eq`,
  `Papers.arxiv_2302_10387.skewProduct_scaleOrbit_ncard`,
  `Papers.arxiv_2302_10387.skewProduct_scaleOrbit_mul_size`: scaling action and skew-product
  period/multiplicity formulas.
* `Papers.arxiv_2302_10387.card_admissiblePair_zmod7`,
  `Papers.arxiv_2302_10387.jellyfishSize_zmod7`: explicit $q = 7$ example.

## Source correspondence

* Section 1 (`arXiv:2302.10387`, `Hyper_Jelly_Draft.tex` lines 78–113): $q = 7$ jellyfish example.
* Section 3 (`arXiv:2302.10387`, `Hyper_Jelly_Draft.tex` lines 384–394): Theorem 3.1
  (`thm: counts`) and scaling orbits.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2302_10387

/-! ### 1. Square parameter carrier and skew-product bijection -/

/-- The subtype of square Legendre parameters `λ ∈ Fˣ² \ {1}`. -/
abbrev SquareParam (F : Type*) [Field F] := { c : F // c ∈ squareParams F }

/-- Over a finite field `F` with `¬ IsSquare (-1 : F)`, squaring is injective on
`squareParams F`. -/
theorem sq_injective_on_squareParams {F : Type*} [Field F] (hnsq : ¬ IsSquare (-1 : F)) :
    Function.Injective (fun c : SquareParam F ↦ (⟨c.1 ^ 2,
      mem_squareParams.mpr ⟨⟨c.1, sq c.1⟩, pow_ne_zero 2 (mem_squareParams.mp c.2).2.1,
        fun h ↦ by
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans (one_pow 2).symm) with h1 | h1
          · exact (mem_squareParams.mp c.2).2.2 h1
          · exact not_isSquare_neg_of_isSquare hnsq one_ne_zero IsSquare.one
              (h1 ▸ (mem_squareParams.mp c.2).1)⟩⟩ :
      SquareParam F)) := by
  intro c₁ c₂ h
  have hc₁ := mem_squareParams.mp c₁.2
  have hc₂ := mem_squareParams.mp c₂.2
  have hsq : c₁.1 ^ 2 = c₂.1 ^ 2 := congrArg Subtype.val h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h1
  · exact Subtype.ext h1
  · exfalso
    exact not_isSquare_neg_of_isSquare hnsq hc₂.2.1 hc₂.1 (h1 ▸ hc₁.1)

/-- Over a finite field `F` with `¬ IsSquare (-1 : F)`, squaring induces a bijection on
`SquareParam F`. -/
theorem sq_bijective_on_squareParams {F : Type*} [Field F] [Finite F]
    (hnsq : ¬ IsSquare (-1 : F)) :
    Function.Bijective (fun c : SquareParam F ↦ (⟨c.1 ^ 2,
      mem_squareParams.mpr ⟨⟨c.1, sq c.1⟩, pow_ne_zero 2 (mem_squareParams.mp c.2).2.1,
        fun h ↦ by
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans (one_pow 2).symm) with h1 | h1
          · exact (mem_squareParams.mp c.2).2.2 h1
          · exact not_isSquare_neg_of_isSquare hnsq one_ne_zero IsSquare.one
              (h1 ▸ (mem_squareParams.mp c.2).1)⟩⟩ :
      SquareParam F)) :=
  Finite.injective_iff_bijective.mp (sq_injective_on_squareParams hnsq)

/-- In a finite field of cardinality `q` with `q % 4 = 3`, the number of nonzero squares in `F`
equals `(q - 1) / 2` (equivalently `2 * #{x : Fˣ | IsSquare x} = q - 1`). -/
private theorem two_mul_card_unit_squares {F : Type*} [Field F] [Finite F]
    (hq : Nat.card F % 4 = 3) :
    2 * Nat.card { u : Fˣ // IsSquare (u : F) } = Nat.card F - 1 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let f : Fˣ →* Fˣ := powMonoidHom 2
  have hrange : ∀ u : Fˣ, u ∈ f.range ↔ IsSquare (u : F) := by
    intro u
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨(x : F), by simp [f, powMonoidHom_apply, sq]⟩
    · rintro ⟨x, hx⟩
      have hx0 : x ≠ 0 := fun h ↦ u.ne_zero (by rw [hx, h, mul_zero])
      refine ⟨Units.mk0 x hx0, ?_⟩
      ext
      simp [f, powMonoidHom_apply, sq, hx]
  have hker : Nat.card f.ker = 2 := by
    have hcard_ker : Nat.card f.ker = (Nat.card Fˣ).gcd 2 :=
      IsCyclic.card_powMonoidHom_ker (G := Fˣ) 2
    rw [hcard_ker, Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card]
    have heven : 2 ∣ Nat.card F - 1 := by omega
    exact Nat.gcd_eq_right heven
  have hlag := Subgroup.card_mul_index f.ker
  have hidx : f.ker.index = Nat.card f.range := by
    have e := QuotientGroup.quotientKerEquivRange f
    rw [Subgroup.index_eq_card, Nat.card_congr e.toEquiv]
  have hcard_range : Nat.card f.range = Nat.card { u : Fˣ // IsSquare (u : F) } :=
    Nat.card_congr (Equiv.subtypeEquivRight hrange)
  have hcard_units : Nat.card Fˣ = Nat.card F - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card]
  rw [hker, hidx, hcard_range, hcard_units] at hlag
  exact hlag

/-- `2 * Nat.card (SquareParam F) = Nat.card F - 3` when `Nat.card F % 4 = 3`. -/
theorem two_mul_squareParam_card {F : Type*} [Field F] [Finite F] (hq : Nat.card F % 4 = 3) :
    2 * Nat.card (SquareParam F) = Nat.card F - 3 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hsq_card := two_mul_card_unit_squares hq
  let e : { u : Fˣ // IsSquare (u : F) } ≃ Option (SquareParam F) :=
    { toFun := fun u ↦
        if h : (u.1 : F) = 1 then none
        else some ⟨(u.1 : F), mem_squareParams.mpr ⟨u.2, u.1.ne_zero, h⟩⟩
      invFun := fun o ↦ match o with
        | none => ⟨1, IsSquare.one⟩
        | some c => ⟨Units.mk0 c.1 (mem_squareParams.mp c.2).2.1, (mem_squareParams.mp c.2).1⟩
      left_inv := fun u ↦ by
        dsimp only
        split_ifs with h
        · ext; exact h.symm
        · ext; simp
      right_inv := fun o ↦ by
        cases o with
        | none => simp
        | some c =>
          dsimp only
          split_ifs with h
          · exact absurd (by simpa using h) (mem_squareParams.mp c.2).2.2
          · simp }
  have hcard_eq : Nat.card { u : Fˣ // IsSquare (u : F) } = Nat.card (SquareParam F) + 1 := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option,
      ← Nat.card_eq_fintype_card]
  omega

/-- The number of square Legendre parameters in `F` with `q % 4 = 3` is `(q - 3) / 2`. -/
theorem squareParam_card {F : Type*} [Field F] [Finite F] (hq : Nat.card F % 4 = 3) :
    Nat.card (SquareParam F) = (Nat.card F - 3) / 2 := by
  have h := two_mul_squareParam_card hq
  omega

/-- Skew-product bijection `AdmissiblePair F ≃ Fˣ × SquareParam F` sending `(a, b)` to
`(a, b / a)` with inverse `(a, c) ↦ (a, a * c)`. -/
def admissiblePairEquiv {F : Type*} [Field F] (hnsq : ¬ IsSquare (-1 : F)) :
    AdmissiblePair F ≃ Fˣ × SquareParam F where
  toFun v :=
    (Units.mk0 v.a v.ha,
      ⟨v.b / v.a,
        mem_squareParams.mpr ⟨by
          rcases v.hsq with ⟨r, hr⟩
          refine ⟨r / v.a, ?_⟩
          have ha0 : v.a ≠ 0 := v.ha
          field_simp [ha0]
          linear_combination hr,
         div_ne_zero v.hb v.ha,
         fun h ↦ v.hne ((div_eq_one_iff_eq v.ha).mp h).symm⟩⟩)
  invFun p :=
    { a := (p.1 : F)
      b := (p.1 : F) * p.2.1
      ha := p.1.ne_zero
      hb := mul_ne_zero p.1.ne_zero (mem_squareParams.mp p.2.2).2.1
      hne := fun h ↦
        (mem_squareParams.mp p.2.2).2.2 (mul_left_cancel₀ p.1.ne_zero (by linear_combination -h))
      hne_neg := fun h ↦ by
        have hneg : p.2.1 = -1 := by
          apply mul_left_cancel₀ p.1.ne_zero
          linear_combination h
        exact not_isSquare_neg_of_isSquare hnsq one_ne_zero IsSquare.one
          (hneg ▸ (mem_squareParams.mp p.2.2).1)
      hsq := by
        rcases (mem_squareParams.mp p.2.2).1 with ⟨r, hr⟩
        refine ⟨(p.1 : F) * r, ?_⟩
        linear_combination (p.1 : F) ^ 2 * hr }
  left_inv v := by
    ext
    · simp
    · simp [mul_div_cancel₀ _ v.ha]
  right_inv p := by
    ext
    · simp
    · simp [mul_div_cancel_left₀ _ p.1.ne_zero]

@[simp]
theorem admissiblePairEquiv_apply_fst {F : Type*} [Field F] (hnsq : ¬ IsSquare (-1 : F))
    (v : AdmissiblePair F) :
    ((admissiblePairEquiv hnsq v).1 : F) = v.a := by rfl

@[simp]
theorem admissiblePairEquiv_apply_snd {F : Type*} [Field F] (hnsq : ¬ IsSquare (-1 : F))
    (v : AdmissiblePair F) :
    ((admissiblePairEquiv hnsq v).2 : F) = v.b / v.a := by rfl

@[simp]
theorem admissiblePairEquiv_symm_a {F : Type*} [Field F] (hnsq : ¬ IsSquare (-1 : F))
    (p : Fˣ × SquareParam F) :
    ((admissiblePairEquiv hnsq).symm p).a = (p.1 : F) := by rfl

@[simp]
theorem admissiblePairEquiv_symm_b {F : Type*} [Field F] (hnsq : ¬ IsSquare (-1 : F))
    (p : Fˣ × SquareParam F) :
    ((admissiblePairEquiv hnsq).symm p).b = (p.1 : F) * p.2.1 := by rfl

/-- Doubled cardinality of the jellyfish swarm: for a finite field with `q ≡ 3 (mod 4)`,
`2 * #AdmissiblePair F = (q - 3) * (q - 1)`. -/
theorem two_mul_card_admissiblePair {F : Type*} [Field F] [Finite F]
    (hq : Nat.card F % 4 = 3) :
    2 * Nat.card (AdmissiblePair F) = (Nat.card F - 3) * (Nat.card F - 1) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hnsq := not_isSquare_neg_one_of_card_mod_four hq
  rw [Nat.card_congr (admissiblePairEquiv hnsq), Nat.card_prod]
  have hunits : Nat.card Fˣ = Nat.card F - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card]
  rw [hunits, mul_comm (Nat.card F - 1), ← mul_assoc, two_mul_squareParam_card hq]

/-- Cardinality of the jellyfish swarm: for a finite field with `q ≡ 3 (mod 4)`, the jellyfish
swarm $\mathcal{J}_{\mathbb{F}_q}$ has `(q - 3) * (q - 1) / 2` vertices. -/
theorem card_admissiblePair {F : Type*} [Field F] [Finite F] (hq : Nat.card F % 4 = 3) :
    Nat.card (AdmissiblePair F) = (Nat.card F - 3) * (Nat.card F - 1) / 2 := by
  have h := two_mul_card_admissiblePair hq
  omega

/-- Two admissible pairs have the same Legendre parameter `λ = b² / a²` iff one is a scaling of
the other by a unit `k ∈ Fˣ` (when `-1` is not a square). -/
theorem legendreParam_eq_iff_exists_scale {F : Type*} [Field F] (hnsq : ¬ IsSquare (-1 : F))
    (v w : AdmissiblePair F) :
    v.legendreParam = w.legendreParam ↔ ∃ k : Fˣ, w = v.scale k := by
  constructor
  · intro h
    rw [AdmissiblePair.legendreParam_def, AdmissiblePair.legendreParam_def] at h
    have hdiv : (v.b / v.a) ^ 2 = (w.b / w.a) ^ 2 := by
      rw [div_pow, div_pow]
      exact h
    have hratio : v.b / v.a = w.b / w.a := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hdiv with h1 | h1
      · exact h1
      · exfalso
        have hv_sq : IsSquare (v.b / v.a) :=
          (mem_squareParams.mp (admissiblePairEquiv hnsq v).2.2).1
        have hw_sq : IsSquare (w.b / w.a) :=
          (mem_squareParams.mp (admissiblePairEquiv hnsq w).2.2).1
        exact not_isSquare_neg_of_isSquare hnsq (div_ne_zero w.hb w.ha) hw_sq (h1 ▸ hv_sq)
    refine ⟨Units.mk0 (w.a / v.a) (div_ne_zero w.ha v.ha), ?_⟩
    ext
    · simp [div_mul_cancel₀ _ v.ha]
    · simp only [AdmissiblePair.scale_b, Units.val_mk0]
      have hwb : w.b = w.a * (v.b / v.a) := by
        rw [hratio, mul_div_cancel₀ _ w.ha]
      rw [hwb]; ring
  · rintro ⟨k, rfl⟩
    exact (AdmissiblePair.legendreParam_scale k v).symm

/-- Scaling an admissible pair is free: `v.scale k₁ = v.scale k₂ ↔ k₁ = k₂`. -/
theorem scale_injective {F : Type*} [Field F] (v : AdmissiblePair F) :
    Function.Injective (fun k : Fˣ ↦ v.scale k) := by
  intro k₁ k₂ h
  have ha : (k₁ : F) * v.a = (k₂ : F) * v.a := by
    have := congrArg AdmissiblePair.a h
    simpa only [AdmissiblePair.scale_a] using this
  exact Units.ext (mul_right_cancel₀ v.ha ha)

/-- For any two admissible pairs with the same Legendre parameter, the scaling unit is unique. -/
theorem legendreParam_eq_iff_existsUnique_scale {F : Type*} [Field F]
    (hnsq : ¬ IsSquare (-1 : F)) (v w : AdmissiblePair F) :
    v.legendreParam = w.legendreParam ↔ ∃! k : Fˣ, w = v.scale k := by
  rw [legendreParam_eq_iff_exists_scale hnsq]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, rfl, fun k' hk' ↦ scale_injective v hk'.symm⟩
  · rintro ⟨k, hk, -⟩
    exact ⟨k, hk⟩

/-- Every square Legendre parameter `lam ∈ squareParams F` is realized by some admissible pair
(when `F` is finite and `¬ IsSquare (-1 : F)`). -/
theorem exists_admissiblePair_legendreParam_eq {F : Type*} [Field F] [Finite F]
    (hnsq : ¬ IsSquare (-1 : F)) {lam : F} (hlam : lam ∈ squareParams F) :
    ∃ v : AdmissiblePair F, v.legendreParam = lam := by
  obtain ⟨c, hc⟩ := (sq_bijective_on_squareParams hnsq).2 ⟨lam, hlam⟩
  refine ⟨(admissiblePairEquiv hnsq).symm (1, c), ?_⟩
  rw [AdmissiblePair.legendreParam_def]
  simp only [admissiblePairEquiv_symm_b, admissiblePairEquiv_symm_a, Units.val_one, one_mul,
    one_pow, div_one]
  exact congrArg Subtype.val hc

/-- Fiber cardinality for square Legendre parameters: for each `lam ∈ squareParams F`, there are
exactly `q - 1` admissible pairs with Legendre parameter `lam`, forming a single free
`Fˣ`-scaling orbit. -/
theorem card_admissiblePair_legendreParam_eq {F : Type*} [Field F] [Finite F]
    (hnsq : ¬ IsSquare (-1 : F)) {lam : F} (hlam : lam ∈ squareParams F) :
    { v : AdmissiblePair F | v.legendreParam = lam }.ncard = Nat.card F - 1 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨v₀, hv₀⟩ := exists_admissiblePair_legendreParam_eq hnsq hlam
  have hset : { v : AdmissiblePair F | v.legendreParam = lam } =
      Set.range (fun k : Fˣ ↦ v₀.scale k) := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    rw [← hv₀, eq_comm, legendreParam_eq_iff_exists_scale hnsq]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩⟩
  rw [hset, Set.ncard_range_of_injective (scale_injective v₀),
    Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card]

/-! ### 2. Cycle vertices, preimages, and jellyfish component structure -/

/-- An admissible pair `v = (a, b)` is a cycle vertex of the AGM graph if `a² - b²` is a square
in `F`. -/
def isCycleVertex {F : Type*} [Field F] (v : AdmissiblePair F) : Prop :=
  IsSquare (v.a ^ 2 - v.b ^ 2)

theorem isCycleVertex_def {F : Type*} [Field F] (v : AdmissiblePair F) :
    isCycleVertex v = IsSquare (v.a ^ 2 - v.b ^ 2) := by rfl

theorem isCycleVertex_iff {F : Type*} [Field F] (v : AdmissiblePair F) :
    isCycleVertex v ↔ IsSquare (v.a ^ 2 - v.b ^ 2) := Iff.rfl

/-- Every AGM image `agmStep hnsq v` is a cycle vertex, since `(a')² - (b')² = ((a - b)/2)²`. -/
theorem isCycleVertex_agmStep {F : Type*} [Field F] [Finite F] (hnsq : ¬ IsSquare (-1 : F))
    (v : AdmissiblePair F) :
    isCycleVertex (agmStep hnsq v) := by
  rw [isCycleVertex_iff]
  refine ⟨(v.a - v.b) / 2, ?_⟩
  rw [agmStep_a, agmStep_b_sq]
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_not_isSquare_neg_one hnsq
  field_simp [h2]
  ring

/-- Swapping coordinates toggles the cycle-vertex property: `v.swap` is a cycle vertex iff `v` is
not a cycle vertex. -/
theorem isCycleVertex_swap_iff {F : Type*} [Field F] [Finite F] (hnsq : ¬ IsSquare (-1 : F))
    (v : AdmissiblePair F) :
    isCycleVertex v.swap ↔ ¬ isCycleVertex v := by
  rw [isCycleVertex_iff, isCycleVertex_iff, AdmissiblePair.swap_a, AdmissiblePair.swap_b]
  have hne : v.a ^ 2 - v.b ^ 2 ≠ 0 := by
    intro h
    have hsq : v.a ^ 2 = v.b ^ 2 := sub_eq_zero.mp h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h1
    · exact v.hne h1
    · exact v.hne_neg h1
  have hneg : v.b ^ 2 - v.a ^ 2 = -(v.a ^ 2 - v.b ^ 2) := by ring
  rw [hneg]
  exact isSquare_neg_iff_not_isSquare hnsq hne

/-- Scaling preserves the cycle-vertex property. -/
@[simp]
theorem isCycleVertex_scale_iff {F : Type*} [Field F] (k : Fˣ) (v : AdmissiblePair F) :
    isCycleVertex (v.scale k) ↔ isCycleVertex v := by
  rw [isCycleVertex_iff, isCycleVertex_iff, AdmissiblePair.scale_a, AdmissiblePair.scale_b]
  have h : ((k : F) * v.a) ^ 2 - ((k : F) * v.b) ^ 2 = (k : F) ^ 2 * (v.a ^ 2 - v.b ^ 2) := by
    ring
  rw [h]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r / (k : F), ?_⟩
    have hk : (k : F) ≠ 0 := k.ne_zero
    field_simp [hk]
    linear_combination hr
  · rintro ⟨r, hr⟩
    refine ⟨(k : F) * r, ?_⟩
    linear_combination (k : F) ^ 2 * hr

/-- Two admissible pairs have the same AGM image iff they are equal or swaps of each other. -/
theorem agmStep_eq_iff_eq_or_swap {F : Type*} [Field F] [Finite F] (hnsq : ¬ IsSquare (-1 : F))
    (u v : AdmissiblePair F) :
    agmStep hnsq u = agmStep hnsq v ↔ u = v ∨ u = v.swap := by
  constructor
  · intro h
    have h2 : (2 : F) ≠ 0 := two_ne_zero_of_not_isSquare_neg_one hnsq
    have ha : (u.a + u.b) / 2 = (v.a + v.b) / 2 := by
      have := congrArg AdmissiblePair.a h
      simpa only [agmStep_a] using this
    have hsum : u.a + u.b = v.a + v.b := by
      field_simp [h2] at ha
      exact ha
    have hprod : u.a * u.b = v.a * v.b := by
      have := congrArg (fun x : AdmissiblePair F ↦ x.b ^ 2) h
      simpa only [agmStep_b_sq] using this
    have hfac : (u.a - v.a) * (u.a - v.b) = 0 := by
      linear_combination u.a * hsum - hprod
    rcases mul_eq_zero.mp hfac with h1 | h1
    · left
      have hua : u.a = v.a := sub_eq_zero.mp h1
      ext
      · exact hua
      · linear_combination hsum - hua
    · right
      have hua : u.a = v.b := sub_eq_zero.mp h1
      ext
      · rw [AdmissiblePair.swap_a]; exact hua
      · rw [AdmissiblePair.swap_b]; linear_combination hsum - hua
  · rintro (rfl | rfl)
    · rfl
    · exact agmStep_swap hnsq v

/-- An admissible pair `w` lies in the image of `agmStep hnsq` iff `w` is a cycle vertex. -/
theorem exists_preimage_iff_isCycleVertex {F : Type*} [Field F] [Finite F]
    (hnsq : ¬ IsSquare (-1 : F)) (w : AdmissiblePair F) :
    (∃ u : AdmissiblePair F, agmStep hnsq u = w) ↔ isCycleVertex w := by
  constructor
  · rintro ⟨u, rfl⟩
    exact isCycleVertex_agmStep hnsq u
  · rintro ⟨d, hd⟩
    have hd_sq : d ^ 2 = w.a ^ 2 - w.b ^ 2 := by rw [sq, ← hd]
    have hd0 : d ≠ 0 := by
      intro h0
      have hsq : w.a ^ 2 = w.b ^ 2 := by
        have : w.a ^ 2 - w.b ^ 2 = 0 := by rw [← hd_sq, h0, zero_pow two_ne_zero]
        exact sub_eq_zero.mp this
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h1
      · exact w.hne h1
      · exact w.hne_neg h1
    have hprod : (w.a + d) * (w.a - d) = w.b ^ 2 := by linear_combination -hd_sq
    have h2 : (2 : F) ≠ 0 := two_ne_zero_of_not_isSquare_neg_one hnsq
    have ha0 : w.a + d ≠ 0 := by
      intro h0
      exact pow_ne_zero 2 w.hb (by rw [← hprod, h0, zero_mul])
    have hb0 : w.a - d ≠ 0 := by
      intro h0
      exact pow_ne_zero 2 w.hb (by rw [← hprod, h0, mul_zero])
    let u : AdmissiblePair F :=
      { a := w.a + d
        b := w.a - d
        ha := ha0
        hb := hb0
        hne := fun h ↦ hd0 (mul_left_cancel₀ h2 (by linear_combination h))
        hne_neg := fun h ↦ w.ha (mul_left_cancel₀ h2 (by linear_combination h))
        hsq := ⟨w.b, by rw [hprod, sq]⟩ }
    refine ⟨u, (agmStep_eq_iff hnsq u w).mpr ⟨?_, ?_⟩⟩
    · change w.a = ((w.a + d) + (w.a - d)) / 2
      field_simp [h2]
      ring
    · change w.b ^ 2 = (w.a + d) * (w.a - d)
      exact hprod.symm

/-- Every cycle vertex `w` has a unique cycle-vertex preimage under `agmStep hnsq`. -/
theorem existsUnique_cycle_preimage {F : Type*} [Field F] [Finite F]
    (hnsq : ¬ IsSquare (-1 : F)) {w : AdmissiblePair F} (hw : isCycleVertex w) :
    ∃! u : AdmissiblePair F, isCycleVertex u ∧ agmStep hnsq u = w := by
  obtain ⟨u, hu⟩ := (exists_preimage_iff_isCycleVertex hnsq w).mpr hw
  have huniq : ∀ u₁ u₂ : AdmissiblePair F,
      isCycleVertex u₁ → agmStep hnsq u₁ = w →
      isCycleVertex u₂ → agmStep hnsq u₂ = w → u₁ = u₂ := by
    intro u₁ u₂ hc₁ h₁ hc₂ h₂
    rcases (agmStep_eq_iff_eq_or_swap hnsq u₁ u₂).mp (h₁.trans h₂.symm) with h | h
    · exact h
    · exfalso
      exact ((isCycleVertex_swap_iff hnsq u₂).mp (h ▸ hc₁)) hc₂
  by_cases hcu : isCycleVertex u
  · exact ⟨u, ⟨hcu, hu⟩, fun u' ⟨hc', h'⟩ ↦ huniq u' u hc' h' hcu hu⟩
  · have hcs : isCycleVertex u.swap := (isCycleVertex_swap_iff hnsq u).mpr hcu
    have hs : agmStep hnsq u.swap = w := by rw [agmStep_swap, hu]
    exact ⟨u.swap, ⟨hcs, hs⟩, fun u' ⟨hc', h'⟩ ↦ huniq u' u.swap hc' h' hcs hs⟩

/-- `agmStep hnsq` restricts to a bijection on the subtype of cycle vertices. -/
theorem agmStep_bijective_on_cycleVertices {F : Type*} [Field F] [Finite F]
    (hnsq : ¬ IsSquare (-1 : F)) :
    Function.Bijective
      (fun v : { x : AdmissiblePair F // isCycleVertex x } ↦
        (⟨agmStep hnsq v.1, isCycleVertex_agmStep hnsq v.1⟩ :
          { x : AdmissiblePair F // isCycleVertex x })) := by
  constructor
  · intro u v h
    have heq : agmStep hnsq u.1 = agmStep hnsq v.1 := congrArg Subtype.val h
    rcases (agmStep_eq_iff_eq_or_swap hnsq u.1 v.1).mp heq with h1 | h1
    · exact Subtype.ext h1
    · exfalso
      exact ((isCycleVertex_swap_iff hnsq v.1).mp (h1 ▸ u.2)) v.2
  · intro w
    obtain ⟨u, ⟨hcu, hu⟩, -⟩ := existsUnique_cycle_preimage hnsq w.2
    exact ⟨⟨u, hcu⟩, Subtype.ext hu⟩

/-- Every cycle vertex is a periodic point of `agmStep hnsq` with positive minimal period. -/
theorem isCycleVertex_mem_periodicPts {F : Type*} [Field F] [Finite F]
    (hnsq : ¬ IsSquare (-1 : F)) {v : AdmissiblePair F} (hv : isCycleVertex v) :
    v ∈ Function.periodicPts (agmStep hnsq) := by
  let g : { x : AdmissiblePair F // isCycleVertex x } →
      { x : AdmissiblePair F // isCycleVertex x } :=
    fun x ↦ ⟨agmStep hnsq x.1, isCycleVertex_agmStep hnsq x.1⟩
  have hbij : Function.Bijective g := agmStep_bijective_on_cycleVertices hnsq
  let e : Equiv.Perm { x : AdmissiblePair F // isCycleVertex x } := Equiv.ofBijective g hbij
  have hpos : 0 < orderOf e := orderOf_pos e
  have hiter : ∀ n : ℕ, ((e ^ n) ⟨v, hv⟩).1 = (agmStep hnsq)^[n] v := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply']
      change agmStep hnsq ((e ^ n) ⟨v, hv⟩).1 = agmStep hnsq ((agmStep hnsq)^[n] v)
      rw [ih]
  refine ⟨orderOf e, hpos, ?_⟩
  change (agmStep hnsq)^[orderOf e] v = v
  rw [← hiter (orderOf e), pow_orderOf_eq_one, Equiv.Perm.one_apply]

/-- Minimal period of a cycle vertex is strictly positive. -/
theorem minimalPeriod_pos_of_isCycleVertex {F : Type*} [Field F] [Finite F]
    (hnsq : ¬ IsSquare (-1 : F)) {v : AdmissiblePair F} (hv : isCycleVertex v) :
    0 < Function.minimalPeriod (agmStep hnsq) v := by
  obtain ⟨n, hn, hper⟩ := isCycleVertex_mem_periodicPts hnsq hv
  exact hper.minimalPeriod_pos hn

/-- The cycle orbit of a vertex `v₀` under `agmStep hnsq`. -/
noncomputable def cycleOrbit {F : Type*} [Field F] [Finite F] (hnsq : ¬ IsSquare (-1 : F))
    (v₀ : AdmissiblePair F) : Set (AdmissiblePair F) :=
  Set.range (fun n : ℕ ↦ (agmStep hnsq)^[n] v₀)

theorem mem_cycleOrbit_iff {F : Type*} [Field F] [Finite F] (hnsq : ¬ IsSquare (-1 : F))
    {v₀ v : AdmissiblePair F} :
    v ∈ cycleOrbit hnsq v₀ ↔ ∃ n : ℕ, (agmStep hnsq)^[n] v₀ = v := Iff.rfl

/-- Every element in the cycle orbit of a cycle vertex is a cycle vertex. -/
theorem isCycleVertex_of_mem_cycleOrbit {F : Type*} [Field F] [Finite F]
    (hnsq : ¬ IsSquare (-1 : F)) {v₀ v : AdmissiblePair F}
    (hv₀ : isCycleVertex v₀) (hv : v ∈ cycleOrbit hnsq v₀) :
    isCycleVertex v := by
  rw [mem_cycleOrbit_iff] at hv
  rcases hv with ⟨n, rfl⟩
  cases n with
  | zero => exact hv₀
  | succ k =>
    rw [Function.iterate_succ_apply']
    exact isCycleVertex_agmStep hnsq _

/-- Connectivity in the undirected functional graph `agmGraph hnsq`: two vertices are reachable
from each other iff their forward orbits eventually meet. -/
theorem agmGraph_reachable_iff {F : Type*} [Field F] [Finite F] (hnsq : ¬ IsSquare (-1 : F))
    (u v : AdmissiblePair F) :
    (agmGraph hnsq).Reachable u v ↔
      ∃ m n : ℕ, (agmStep hnsq)^[m] u = (agmStep hnsq)^[n] v := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact ⟨0, 0, rfl⟩
    | @cons x y z hadj _ ih =>
      rcases ih with ⟨m, n, hmn⟩
      rw [agmGraph_adj] at hadj
      rcases hadj with hxy | hyx
      · refine ⟨m + 1, n, ?_⟩
        rw [Function.iterate_succ_apply, hxy, hmn]
      · cases m with
        | zero =>
          refine ⟨0, n + 1, ?_⟩
          simp only [Function.iterate_zero_apply] at hmn ⊢
          rw [Function.iterate_succ_apply', ← hmn, hyx]
        | succ m' =>
          refine ⟨m', n, ?_⟩
          rw [← hmn, Function.iterate_succ_apply, hyx]
  · rintro ⟨m, n, hmn⟩
    have hstep : ∀ (x : AdmissiblePair F) (k : ℕ),
        (agmGraph hnsq).Reachable x ((agmStep hnsq)^[k] x) := by
      intro x k
      induction k with
      | zero => exact SimpleGraph.Reachable.refl x
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact ih.trans (SimpleGraph.Adj.reachable ((agmGraph_adj hnsq _ _).mpr (Or.inl rfl)))
    exact (hstep u m).trans (hmn ▸ (hstep v n).symm)

/-- On a cycle vertex `v₀`, any vertex whose forward orbit meets `v₀`'s orbit is either in
`cycleOrbit hnsq v₀` or is the swap of a vertex in `cycleOrbit hnsq v₀`. -/
theorem mem_jellyfish_supp_iff {F : Type*} [Field F] [Finite F] (hnsq : ¬ IsSquare (-1 : F))
    {v₀ : AdmissiblePair F} (hv₀ : isCycleVertex v₀) (v : AdmissiblePair F) :
    v ∈ ((agmGraph hnsq).connectedComponentMk v₀).supp ↔
      v ∈ cycleOrbit hnsq v₀ ∨ v ∈ AdmissiblePair.swap '' cycleOrbit hnsq v₀ := by
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
    agmGraph_reachable_iff]
  have hLpos : 0 < Function.minimalPeriod (agmStep hnsq) v₀ :=
    minimalPeriod_pos_of_isCycleVertex hnsq hv₀
  set L := Function.minimalPeriod (agmStep hnsq) v₀
  have hiter_L : (agmStep hnsq)^[L] v₀ = v₀ := Function.iterate_minimalPeriod
  constructor
  · rintro ⟨m, n, hmn⟩
    have hpull : ∀ (k : ℕ) (w : AdmissiblePair F),
        (agmStep hnsq)^[k] w ∈ cycleOrbit hnsq v₀ →
        w ∈ cycleOrbit hnsq v₀ ∨ w ∈ AdmissiblePair.swap '' cycleOrbit hnsq v₀ := by
      intro k
      induction k with
      | zero =>
        intro w hw
        exact Or.inl hw
      | succ k ih =>
        intro w hw
        rw [Function.iterate_succ_apply] at hw
        have hstep := ih (agmStep hnsq w) hw
        have hw1 : agmStep hnsq w ∈ cycleOrbit hnsq v₀ := by
          rcases hstep with h1 | ⟨u, hu, hsw⟩
          · exact h1
          · exfalso
            have hcu : isCycleVertex u := isCycleVertex_of_mem_cycleOrbit hnsq hv₀ hu
            have hcw : isCycleVertex u.swap := hsw ▸ isCycleVertex_agmStep hnsq w
            exact ((isCycleVertex_swap_iff hnsq u).mp hcw) hcu
        rw [mem_cycleOrbit_iff] at hw1
        rcases hw1 with ⟨r, hr⟩
        have hpred : ∃ u ∈ cycleOrbit hnsq v₀, agmStep hnsq u = agmStep hnsq w := by
          cases r with
          | zero =>
            refine ⟨(agmStep hnsq)^[L - 1] v₀, ⟨L - 1, rfl⟩, ?_⟩
            have hsucc : agmStep hnsq ((agmStep hnsq)^[L - 1] v₀) =
                (agmStep hnsq)^[(L - 1) + 1] v₀ :=
              (Function.iterate_succ_apply' (agmStep hnsq) (L - 1) v₀).symm
            rw [hsucc, Nat.sub_add_cancel hLpos, hiter_L]
            exact hr
          | succ r' =>
            refine ⟨(agmStep hnsq)^[r'] v₀, ⟨r', rfl⟩, ?_⟩
            have hsucc : agmStep hnsq ((agmStep hnsq)^[r'] v₀) =
                (agmStep hnsq)^[r' + 1] v₀ :=
              (Function.iterate_succ_apply' (agmStep hnsq) r' v₀).symm
            rw [hsucc, hr]
        rcases hpred with ⟨u, hu, heq⟩
        rcases (agmStep_eq_iff_eq_or_swap hnsq w u).mp heq.symm with rfl | rfl
        · exact Or.inl hu
        · exact Or.inr ⟨u, hu, rfl⟩
    exact hpull m v ⟨n, hmn.symm⟩
  · rintro (⟨k, rfl⟩ | ⟨u, ⟨k, rfl⟩, rfl⟩)
    · exact ⟨0, k, rfl⟩
    · refine ⟨1, k + 1, ?_⟩
      change (agmStep hnsq)^[1] ((agmStep hnsq)^[k] v₀).swap = (agmStep hnsq)^[k + 1] v₀
      rw [Function.iterate_one, agmStep_swap, Function.iterate_succ_apply']

/-- Support of the jellyfish containing a cycle vertex `v₀` is the disjoint union of its cycle
orbit and the swapped (tentacle-tip) image of its cycle orbit. -/
theorem jellyfish_supp_eq {F : Type*} [Field F] [Finite F] (hnsq : ¬ IsSquare (-1 : F))
    {v₀ : AdmissiblePair F} (hv₀ : isCycleVertex v₀) :
    ((agmGraph hnsq).connectedComponentMk v₀).supp =
      cycleOrbit hnsq v₀ ∪ AdmissiblePair.swap '' cycleOrbit hnsq v₀ := by
  ext v
  exact mem_jellyfish_supp_iff hnsq hv₀ v

/-- The cycle orbit and its swapped tentacle-tip image are disjoint. -/
theorem disjoint_cycleOrbit_swap {F : Type*} [Field F] [Finite F] (hnsq : ¬ IsSquare (-1 : F))
    {v₀ : AdmissiblePair F} (hv₀ : isCycleVertex v₀) :
    Disjoint (cycleOrbit hnsq v₀) (AdmissiblePair.swap '' cycleOrbit hnsq v₀) := by
  rw [Set.disjoint_left]
  rintro v hv ⟨u, hu, rfl⟩
  have hcu := isCycleVertex_of_mem_cycleOrbit hnsq hv₀ hu
  have hcv := isCycleVertex_of_mem_cycleOrbit hnsq hv₀ hv
  exact ((isCycleVertex_swap_iff hnsq u).mp hcv) hcu

/-- The cardinality of the cycle orbit of a cycle vertex `v₀` equals its minimal period under
`agmStep hnsq`. -/
theorem cycleOrbit_ncard {F : Type*} [Field F] [Finite F] (hnsq : ¬ IsSquare (-1 : F))
    {v₀ : AdmissiblePair F} (hv₀ : isCycleVertex v₀) :
    (cycleOrbit hnsq v₀).ncard = Function.minimalPeriod (agmStep hnsq) v₀ := by
  set L := Function.minimalPeriod (agmStep hnsq) v₀
  have hLpos : 0 < L := minimalPeriod_pos_of_isCycleVertex hnsq hv₀
  have hrange : cycleOrbit hnsq v₀ =
      Set.range (fun i : Fin L ↦ (agmStep hnsq)^[i.1] v₀) := by
    ext v
    simp only [mem_cycleOrbit_iff, Set.mem_range]
    constructor
    · rintro ⟨n, rfl⟩
      refine ⟨⟨n % L, Nat.mod_lt n hLpos⟩, ?_⟩
      exact (Function.iterate_mod_minimalPeriod_eq (f := agmStep hnsq) (x := v₀) (n := n))
    · rintro ⟨i, rfl⟩
      exact ⟨i.1, rfl⟩
  have hinj : Function.Injective (fun i : Fin L ↦ (agmStep hnsq)^[i.1] v₀) := by
    intro i j hij
    have hbij := Function.iterate_injOn_Iio_minimalPeriod (f := agmStep hnsq) (x := v₀)
    exact Fin.ext (hbij i.2 j.2 hij)
  rw [hrange, Set.ncard_range_of_injective hinj, Nat.card_fin]

/-- The size `#J` of a jellyfish containing a cycle vertex `v₀` is `2 * minimalPeriod agmStep v₀`.
-/
theorem jellyfishSize_eq_two_mul_period {F : Type*} [Field F] [Finite F]
    (hnsq : ¬ IsSquare (-1 : F)) {v₀ : AdmissiblePair F} (hv₀ : isCycleVertex v₀) :
    jellyfishSize ((agmGraph hnsq).connectedComponentMk v₀) =
      2 * Function.minimalPeriod (agmStep hnsq) v₀ := by
  rw [jellyfishSize_def, jellyfish_supp_eq hnsq hv₀,
    Set.ncard_union_eq (disjoint_cycleOrbit_swap hnsq hv₀)]
  have hswap_inj : Function.Injective (AdmissiblePair.swap (F := F)) :=
    Function.LeftInverse.injective AdmissiblePair.swap_swap
  rw [Set.ncard_image_of_injective _ hswap_inj, cycleOrbit_ncard hnsq hv₀, two_mul]

/-- For any vertex `v` (cycle or tentacle), `agmStep hnsq v` lies in the same jellyfish and is a
cycle vertex, so the jellyfish size is `2 * minimalPeriod agmStep (agmStep hnsq v)`. -/
theorem jellyfishSize_eq_two_mul_period_agmStep {F : Type*} [Field F] [Finite F]
    (hnsq : ¬ IsSquare (-1 : F)) (v : AdmissiblePair F) :
    jellyfishSize ((agmGraph hnsq).connectedComponentMk v) =
      2 * Function.minimalPeriod (agmStep hnsq) (agmStep hnsq v) := by
  have heq : (agmGraph hnsq).connectedComponentMk v =
      (agmGraph hnsq).connectedComponentMk (agmStep hnsq v) :=
    SimpleGraph.ConnectedComponent.sound
      (SimpleGraph.Adj.reachable ((agmGraph_adj hnsq _ _).mpr (Or.inl rfl)))
  rw [heq]
  exact jellyfishSize_eq_two_mul_period hnsq (isCycleVertex_agmStep hnsq v)

/-! ### 3. Scaling action on jellyfish and skew-product period/multiplicity theorem -/

/-- The `Fˣ`-scaling action on jellyfish induced by `v ↦ v.scale k`. -/
noncomputable def scaleJellyfish {F : Type*} [Field F] [Finite F] {hnsq : ¬ IsSquare (-1 : F)}
    (k : Fˣ) : Jellyfish hnsq → Jellyfish hnsq :=
  Quot.lift (fun v ↦ (agmGraph hnsq).connectedComponentMk (v.scale k)) (by
    intro u v h
    apply SimpleGraph.ConnectedComponent.sound
    rw [agmGraph_reachable_iff] at h ⊢
    rcases h with ⟨m, n, hmn⟩
    refine ⟨m, n, ?_⟩
    have hcomm : ∀ (r : ℕ) (x : AdmissiblePair F),
        (agmStep hnsq)^[r] (x.scale k) = ((agmStep hnsq)^[r] x).scale k := by
      intro r x
      induction r with
      | zero => rfl
      | succ r ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, agmStep_scale]
    rw [hcomm, hcomm, hmn])

@[simp]
theorem scaleJellyfish_mk {F : Type*} [Field F] [Finite F] {hnsq : ¬ IsSquare (-1 : F)}
    (k : Fˣ) (v : AdmissiblePair F) :
    scaleJellyfish k ((agmGraph hnsq).connectedComponentMk v) =
      (agmGraph hnsq).connectedComponentMk (v.scale k) := by rfl

@[simp]
theorem scaleJellyfish_one {F : Type*} [Field F] [Finite F] {hnsq : ¬ IsSquare (-1 : F)}
    (J : Jellyfish hnsq) :
    scaleJellyfish (1 : Fˣ) J = J := by
  induction J using SimpleGraph.ConnectedComponent.ind with
  | h v => simp

@[simp]
theorem scaleJellyfish_mul {F : Type*} [Field F] [Finite F] {hnsq : ¬ IsSquare (-1 : F)}
    (k₁ k₂ : Fˣ) (J : Jellyfish hnsq) :
    scaleJellyfish (k₁ * k₂) J = scaleJellyfish k₁ (scaleJellyfish k₂ J) := by
  induction J using SimpleGraph.ConnectedComponent.ind with
  | h v => simp

/-- Iterating `agmStep hnsq` commutes with `AdmissiblePair.scale`. -/
theorem agmStep_iterate_scale {F : Type*} [Field F] [Finite F] (hnsq : ¬ IsSquare (-1 : F))
    (k : Fˣ) (r : ℕ) (v : AdmissiblePair F) :
    (agmStep hnsq)^[r] (v.scale k) = ((agmStep hnsq)^[r] v).scale k := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, agmStep_scale]

/-- Scaling a jellyfish preserves its set of elliptic curve isomorphism classes. -/
@[simp]
theorem jellyfishCurveSet_scaleJellyfish {F : Type*} [Field F] [Finite F]
    {hnsq : ¬ IsSquare (-1 : F)} (k : Fˣ) (J : Jellyfish hnsq) :
    jellyfishCurveSet (scaleJellyfish k J) = jellyfishCurveSet J := by
  induction J using SimpleGraph.ConnectedComponent.ind with
  | h v₀ =>
    ext c
    simp only [mem_jellyfishCurveSet, scaleJellyfish_mk,
      SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
      agmGraph_reachable_iff]
    constructor
    · rintro ⟨w, ⟨m, n, hmn⟩, rfl⟩
      refine ⟨w.scale k⁻¹, ⟨m, n, ?_⟩, ?_⟩
      · rw [agmStep_iterate_scale] at hmn ⊢
        have h1 := congrArg (AdmissiblePair.scale k⁻¹) hmn
        simpa only [← AdmissiblePair.scale_mul, inv_mul_cancel, AdmissiblePair.scale_one] using h1
      · simp
    · rintro ⟨w, ⟨m, n, hmn⟩, rfl⟩
      refine ⟨w.scale k, ⟨m, n, ?_⟩, by simp⟩
      rw [agmStep_iterate_scale, agmStep_iterate_scale, hmn]

/-- Under the skew-product hypothesis (`(agmStep)^[n] v₀ = v₀.scale k` with `n` minimal positive),
iterating `m * n` times scales `v₀` by `k ^ m`. -/
private theorem agmStep_iterate_mul_eq_scale_pow {F : Type*} [Field F] [Finite F]
    (hnsq : ¬ IsSquare (-1 : F)) {v₀ : AdmissiblePair F} {n : ℕ} {k : Fˣ}
    (hn : (agmStep hnsq)^[n] v₀ = v₀.scale k) (m : ℕ) :
    (agmStep hnsq)^[m * n] v₀ = v₀.scale (k ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ih, agmStep_iterate_scale, hn,
      ← AdmissiblePair.scale_mul, pow_succ]

/-- **Skew-product minimal period theorem**: if `v₀` is a cycle vertex and `n > 0` is minimal
such that `(agmStep hnsq)^[n] v₀ = v₀.scale k`, then
`Function.minimalPeriod (agmStep hnsq) v₀ = n * orderOf k`. -/
theorem skewProduct_minimalPeriod_eq {F : Type*} [Field F] [Finite F]
    (hnsq : ¬ IsSquare (-1 : F)) {v₀ : AdmissiblePair F}
    {n : ℕ} (hn_pos : 0 < n) {k : Fˣ}
    (hn : (agmStep hnsq)^[n] v₀ = v₀.scale k)
    (hmin : ∀ r : ℕ, 0 < r → r < n → ¬ ∃ s : Fˣ, (agmStep hnsq)^[r] v₀ = v₀.scale s) :
    Function.minimalPeriod (agmStep hnsq) v₀ = n * orderOf k := by
  have hord_pos : 0 < orderOf k := orderOf_pos k
  have hper : Function.IsPeriodicPt (agmStep hnsq) (n * orderOf k) v₀ := by
    change (agmStep hnsq)^[n * orderOf k] v₀ = v₀
    rw [mul_comm, agmStep_iterate_mul_eq_scale_pow hnsq hn, pow_orderOf_eq_one,
      AdmissiblePair.scale_one]
  set L := Function.minimalPeriod (agmStep hnsq) v₀
  have hL_dvd : L ∣ n * orderOf k := hper.minimalPeriod_dvd
  have hL_eq : (agmStep hnsq)^[L] v₀ = v₀ := Function.iterate_minimalPeriod
  have hn_dvd_L : n ∣ L := by
    let q := L / n
    let r := L % n
    have hqr : n * q + r = L := Nat.div_add_mod L n
    have hr_lt : r < n := Nat.mod_lt L hn_pos
    have hstep : (agmStep hnsq)^[r] v₀ = v₀.scale (k ^ q)⁻¹ := by
      have h1 : (agmStep hnsq)^[r] ((agmStep hnsq)^[q * n] v₀) = v₀ := by
        rw [← Function.iterate_add_apply, add_comm, mul_comm q n, hqr, hL_eq]
      rw [agmStep_iterate_mul_eq_scale_pow hnsq hn, agmStep_iterate_scale] at h1
      have h2 := congrArg (AdmissiblePair.scale (k ^ q)⁻¹) h1
      simpa only [← AdmissiblePair.scale_mul, inv_mul_cancel, AdmissiblePair.scale_one] using h2
    have hr0 : r = 0 := by
      by_contra hr_ne
      exact hmin r (Nat.pos_of_ne_zero hr_ne) hr_lt ⟨(k ^ q)⁻¹, hstep⟩
    exact Nat.dvd_of_mod_eq_zero hr0
  rcases hn_dvd_L with ⟨m, hLm⟩
  have hpow : k ^ m = 1 := by
    have h1 : v₀.scale (k ^ m) = v₀.scale 1 := by
      rw [AdmissiblePair.scale_one, ← agmStep_iterate_mul_eq_scale_pow hnsq hn m, mul_comm m n,
        ← hLm, hL_eq]
    exact scale_injective v₀ h1
  have hord_dvd : orderOf k ∣ m := orderOf_dvd_of_pow_eq_one hpow
  have hdvd2 : n * orderOf k ∣ L := by
    rw [hLm]
    exact Nat.mul_dvd_mul_left n hord_dvd
  exact Nat.dvd_antisymm hL_dvd hdvd2

/-- **Skew-product jellyfish size theorem**: under the skew-product hypotheses,
`jellyfishSize J = 2 * n * orderOf k` (hence `2 * n ∣ jellyfishSize J`). -/
theorem skewProduct_jellyfishSize_eq {F : Type*} [Field F] [Finite F]
    (hnsq : ¬ IsSquare (-1 : F)) {v₀ : AdmissiblePair F} (hv₀ : isCycleVertex v₀)
    {n : ℕ} (hn_pos : 0 < n) {k : Fˣ}
    (hn : (agmStep hnsq)^[n] v₀ = v₀.scale k)
    (hmin : ∀ r : ℕ, 0 < r → r < n → ¬ ∃ s : Fˣ, (agmStep hnsq)^[r] v₀ = v₀.scale s) :
    jellyfishSize ((agmGraph hnsq).connectedComponentMk v₀) = 2 * n * orderOf k := by
  rw [jellyfishSize_eq_two_mul_period hnsq hv₀,
    skewProduct_minimalPeriod_eq hnsq hn_pos hn hmin, mul_assoc]

/-- Under the skew-product hypotheses, a unit `s ∈ Fˣ` stabilizes the jellyfish `J` under
`scaleJellyfish` iff `s ∈ Subgroup.zpowers k`. -/
theorem skewProduct_scaleJellyfish_eq_iff {F : Type*} [Field F] [Finite F]
    (hnsq : ¬ IsSquare (-1 : F)) {v₀ : AdmissiblePair F} (hv₀ : isCycleVertex v₀)
    {n : ℕ} (hn_pos : 0 < n) {k : Fˣ}
    (hn : (agmStep hnsq)^[n] v₀ = v₀.scale k)
    (hmin : ∀ r : ℕ, 0 < r → r < n → ¬ ∃ s : Fˣ, (agmStep hnsq)^[r] v₀ = v₀.scale s)
    (s : Fˣ) :
    scaleJellyfish s ((agmGraph hnsq).connectedComponentMk v₀) =
      (agmGraph hnsq).connectedComponentMk v₀ ↔ s ∈ Subgroup.zpowers k := by
  rw [scaleJellyfish_mk, SimpleGraph.ConnectedComponent.eq]
  have hmem : (agmGraph hnsq).Reachable (v₀.scale s) v₀ ↔
      v₀.scale s ∈ ((agmGraph hnsq).connectedComponentMk v₀).supp := by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
  rw [hmem, mem_jellyfish_supp_iff hnsq hv₀]
  constructor
  · rintro (⟨m, hm⟩ | ⟨u, hu, hsw⟩)
    · change (agmStep hnsq)^[m] v₀ = v₀.scale s at hm
      let q := m / n
      let r := m % n
      have hqr : n * q + r = m := Nat.div_add_mod m n
      have hr_lt : r < n := Nat.mod_lt m hn_pos
      have hstep : (agmStep hnsq)^[r] v₀ = v₀.scale ((k ^ q)⁻¹ * s) := by
        have h1 : (agmStep hnsq)^[r] ((agmStep hnsq)^[q * n] v₀) = v₀.scale s := by
          rw [← Function.iterate_add_apply, add_comm, mul_comm q n, hqr, hm]
        rw [agmStep_iterate_mul_eq_scale_pow hnsq hn, agmStep_iterate_scale] at h1
        have h2 := congrArg (AdmissiblePair.scale (k ^ q)⁻¹) h1
        simpa only [← AdmissiblePair.scale_mul, inv_mul_cancel, AdmissiblePair.scale_one] using h2
      have hr0 : r = 0 := by
        by_contra hr_ne
        exact hmin r (Nat.pos_of_ne_zero hr_ne) hr_lt ⟨(k ^ q)⁻¹ * s, hstep⟩
      rw [hr0, Function.iterate_zero_apply] at hstep
      have hks : (k ^ q)⁻¹ * s = 1 :=
        scale_injective v₀ (by
          change v₀.scale ((k ^ q)⁻¹ * s) = v₀.scale 1
          rw [AdmissiblePair.scale_one]
          exact hstep.symm)
      have hs : s = k ^ q := (eq_of_inv_mul_eq_one hks).symm
      rw [hs]
      exact Subgroup.npow_mem_zpowers k q
    · exfalso
      have hcu : isCycleVertex u := isCycleVertex_of_mem_cycleOrbit hnsq hv₀ hu
      have hcs : isCycleVertex (v₀.scale s) := (isCycleVertex_scale_iff s v₀).mpr hv₀
      exact ((isCycleVertex_swap_iff hnsq u).mp (hsw ▸ hcs)) hcu
  · intro hs
    rw [Subgroup.mem_zpowers_iff] at hs
    rcases hs with ⟨z, rfl⟩
    have hord_pos : 0 < orderOf k := orderOf_pos k
    have hpow : k ^ z = k ^ (z % (orderOf k : ℤ)).toNat := by
      have hnonneg : 0 ≤ z % (orderOf k : ℤ) :=
        Int.emod_nonneg z (Int.natCast_ne_zero.mpr hord_pos.ne')
      rw [← zpow_natCast, Int.toNat_of_nonneg hnonneg, zpow_mod_orderOf]
    rw [hpow]
    left
    exact ⟨(z % (orderOf k : ℤ)).toNat * n,
      agmStep_iterate_mul_eq_scale_pow hnsq hn _⟩

/-- **Skew-product scaling orbit cardinality**: under the skew-product hypotheses, the scaling
orbit `{ scaleJellyfish s J | s : Fˣ }` has cardinality `(Nat.card F - 1) / orderOf k`, and
`orderOf k ∣ Nat.card F - 1`. -/
theorem skewProduct_orderOf_dvd {F : Type*} [Field F] [Finite F] (k : Fˣ) :
    orderOf k ∣ Nat.card F - 1 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have h := orderOf_dvd_card (x := k)
  rw [Fintype.card_units, ← Nat.card_eq_fintype_card] at h
  exact h

/-- **Skew-product scaling orbit cardinality theorem**: the number of distinct jellyfish in the
`Fˣ`-scaling orbit of `J` equals `(Nat.card F - 1) / orderOf k`. -/
theorem skewProduct_scaleOrbit_ncard {F : Type*} [Field F] [Finite F]
    (hnsq : ¬ IsSquare (-1 : F)) {v₀ : AdmissiblePair F} (hv₀ : isCycleVertex v₀)
    {n : ℕ} (hn_pos : 0 < n) {k : Fˣ}
    (hn : (agmStep hnsq)^[n] v₀ = v₀.scale k)
    (hmin : ∀ r : ℕ, 0 < r → r < n → ¬ ∃ s : Fˣ, (agmStep hnsq)^[r] v₀ = v₀.scale s) :
    (Set.range (fun s : Fˣ ↦
        scaleJellyfish s ((agmGraph hnsq).connectedComponentMk v₀))).ncard =
      (Nat.card F - 1) / orderOf k := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  set J := (agmGraph hnsq).connectedComponentMk v₀
  set H : Subgroup Fˣ := Subgroup.zpowers k
  have hstab : ∀ s₁ s₂ : Fˣ,
      scaleJellyfish s₁ J = scaleJellyfish s₂ J ↔ s₁⁻¹ * s₂ ∈ H := by
    intro s₁ s₂
    constructor
    · intro h
      have h1 : scaleJellyfish (s₁⁻¹ * s₂) J = J := by
        rw [scaleJellyfish_mul, ← h, ← scaleJellyfish_mul, inv_mul_cancel, scaleJellyfish_one]
      exact (skewProduct_scaleJellyfish_eq_iff hnsq hv₀ hn_pos hn hmin (s₁⁻¹ * s₂)).mp h1
    · intro h
      have h1 := (skewProduct_scaleJellyfish_eq_iff hnsq hv₀ hn_pos hn hmin (s₁⁻¹ * s₂)).mpr h
      calc scaleJellyfish s₁ J
          = scaleJellyfish s₁ (scaleJellyfish (s₁⁻¹ * s₂) J) := by rw [h1]
        _ = scaleJellyfish (s₁ * (s₁⁻¹ * s₂)) J := by rw [← scaleJellyfish_mul]
        _ = scaleJellyfish s₂ J := by rw [mul_inv_cancel_left]
  have hwell : ∀ s₁ s₂ : Fˣ,
      (QuotientGroup.leftRel H) s₁ s₂ → scaleJellyfish s₁ J = scaleJellyfish s₂ J := by
    intro s₁ s₂ hr
    exact (hstab s₁ s₂).mpr ((QuotientGroup.leftRel_apply).mp hr)
  let g : Fˣ ⧸ H → Set.range (fun s : Fˣ ↦ scaleJellyfish s J) :=
    Quotient.lift (fun s : Fˣ ↦ ⟨scaleJellyfish s J, ⟨s, rfl⟩⟩) (by
      intro s₁ s₂ hr
      exact Subtype.ext (hwell s₁ s₂ hr))
  have hg_bij : Function.Bijective g := by
    constructor
    · intro q₁ q₂ hq
      induction q₁ using Quotient.inductionOn' with
      | h s₁ =>
        induction q₂ using Quotient.inductionOn' with
        | h s₂ =>
          apply Quotient.sound'
          rw [QuotientGroup.leftRel_apply]
          exact (hstab s₁ s₂).mp (congrArg Subtype.val hq)
    · rintro ⟨_, s, rfl⟩
      exact ⟨QuotientGroup.mk s, rfl⟩
  have hcard_range :
      (Set.range (fun s : Fˣ ↦ scaleJellyfish s J)).ncard = Nat.card (Fˣ ⧸ H) := by
    rw [Set.ncard_def, Set.encard_eq_coe_toFinset_card, ENat.toNat_natCast]
    have h1 : Nat.card (Set.range (fun s : Fˣ ↦ scaleJellyfish s J)) = Nat.card (Fˣ ⧸ H) :=
      (Nat.card_congr (Equiv.ofBijective g hg_bij)).symm
    rw [← h1, Nat.card_coe_set_eq, Set.ncard_def, Set.encard_eq_coe_toFinset_card,
      ENat.toNat_natCast]
  rw [hcard_range]
  have hlag := Subgroup.card_mul_index H
  have hcardH : Nat.card H = orderOf k := Nat.card_zpowers k
  have hcardU : Nat.card Fˣ = Nat.card F - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card]
  have hidx : H.index = Nat.card (Fˣ ⧸ H) := Subgroup.index_eq_card H
  rw [hcardH, hcardU, hidx] at hlag
  have hord_pos : 0 < orderOf k := orderOf_pos k
  exact Nat.eq_div_of_mul_eq_right hord_pos.ne' hlag

/-- **Skew-product product identity**:
`((Nat.card F - 1) / orderOf k) * jellyfishSize J = 2 * (Nat.card F - 1) * n`. -/
theorem skewProduct_scaleOrbit_mul_size {F : Type*} [Field F] [Finite F]
    (hnsq : ¬ IsSquare (-1 : F)) {v₀ : AdmissiblePair F} (hv₀ : isCycleVertex v₀)
    {n : ℕ} (hn_pos : 0 < n) {k : Fˣ}
    (hn : (agmStep hnsq)^[n] v₀ = v₀.scale k)
    (hmin : ∀ r : ℕ, 0 < r → r < n → ¬ ∃ s : Fˣ, (agmStep hnsq)^[r] v₀ = v₀.scale s) :
    ((Nat.card F - 1) / orderOf k) *
        jellyfishSize ((agmGraph hnsq).connectedComponentMk v₀) =
      2 * (Nat.card F - 1) * n := by
  rw [skewProduct_jellyfishSize_eq hnsq hv₀ hn_pos hn hmin]
  have hdvd : orderOf k ∣ Nat.card F - 1 := skewProduct_orderOf_dvd k
  calc ((Nat.card F - 1) / orderOf k) * (2 * n * orderOf k)
      = 2 * (((Nat.card F - 1) / orderOf k) * orderOf k) * n := by ring
    _ = 2 * (Nat.card F - 1) * n := by rw [Nat.div_mul_cancel hdvd]

/-! ### 4. Concrete `q = 7` example (Section 1) -/

section ZMod7Example

local instance instFactPrime7 : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

/-- `-1` is not a square in `ZMod 7`. -/
theorem not_isSquare_neg_one_zmod7 : ¬ IsSquare (-1 : ZMod 7) := by
  apply not_isSquare_neg_one_of_card_mod_four
  rw [Nat.card_zmod]

private theorem zmod7_isSquare_of_witness {x r : ZMod 7} (h : r * r = x) : IsSquare x :=
  ⟨r, h.symm⟩

private theorem zmod7_eq_div_two {a b c : ZMod 7} (h : c * 2 = a + b) : c = (a + b) / 2 :=
  (eq_div_iff (by decide : (2 : ZMod 7) ≠ 0)).mpr h

private def mkZMod7Pair (a b : ZMod 7) (ha : a ≠ 0) (hb : b ≠ 0) (hne : a ≠ b)
    (hne_neg : a ≠ -b) (hsq : IsSquare (a * b)) : AdmissiblePair (ZMod 7) :=
  ⟨a, b, ha, hb, hne, hne_neg, hsq⟩

/-- The concrete admissible pair `(4, 2)` in `ZMod 7`. -/
def zmod7Pair42 : AdmissiblePair (ZMod 7) :=
  mkZMod7Pair 4 2 (by decide) (by decide) (by decide) (by decide)
    (zmod7_isSquare_of_witness (r := 1) (by decide))

/-- The concrete admissible pair `(3, 6)` in `ZMod 7`. -/
def zmod7Pair36 : AdmissiblePair (ZMod 7) :=
  mkZMod7Pair 3 6 (by decide) (by decide) (by decide) (by decide)
    (zmod7_isSquare_of_witness (r := 2) (by decide))

/-- The concrete admissible pair `(1, 2)` in `ZMod 7`. -/
def zmod7Pair12 : AdmissiblePair (ZMod 7) :=
  mkZMod7Pair 1 2 (by decide) (by decide) (by decide) (by decide)
    (zmod7_isSquare_of_witness (r := 3) (by decide))

/-- The concrete admissible pair `(5, 3)` in `ZMod 7`. -/
def zmod7Pair53 : AdmissiblePair (ZMod 7) :=
  mkZMod7Pair 5 3 (by decide) (by decide) (by decide) (by decide)
    (zmod7_isSquare_of_witness (r := 1) (by decide))

/-- The concrete admissible pair `(4, 1)` in `ZMod 7`. -/
def zmod7Pair41 : AdmissiblePair (ZMod 7) :=
  mkZMod7Pair 4 1 (by decide) (by decide) (by decide) (by decide)
    (zmod7_isSquare_of_witness (r := 2) (by decide))

/-- The concrete admissible pair `(6, 5)` in `ZMod 7`. -/
def zmod7Pair65 : AdmissiblePair (ZMod 7) :=
  mkZMod7Pair 6 5 (by decide) (by decide) (by decide) (by decide)
    (zmod7_isSquare_of_witness (r := 3) (by decide))

/-- The concrete admissible pair `(2, 4)` in `ZMod 7`. -/
def zmod7Pair24 : AdmissiblePair (ZMod 7) :=
  mkZMod7Pair 2 4 (by decide) (by decide) (by decide) (by decide)
    (zmod7_isSquare_of_witness (r := 1) (by decide))

private theorem zmod7Pair42_ab : zmod7Pair42.a = 4 ∧ zmod7Pair42.b = 2 := ⟨rfl, rfl⟩
private theorem zmod7Pair36_ab : zmod7Pair36.a = 3 ∧ zmod7Pair36.b = 6 := ⟨rfl, rfl⟩
private theorem zmod7Pair12_ab : zmod7Pair12.a = 1 ∧ zmod7Pair12.b = 2 := ⟨rfl, rfl⟩
private theorem zmod7Pair53_ab : zmod7Pair53.a = 5 ∧ zmod7Pair53.b = 3 := ⟨rfl, rfl⟩
private theorem zmod7Pair41_ab : zmod7Pair41.a = 4 ∧ zmod7Pair41.b = 1 := ⟨rfl, rfl⟩
private theorem zmod7Pair65_ab : zmod7Pair65.a = 6 ∧ zmod7Pair65.b = 5 := ⟨rfl, rfl⟩
private theorem zmod7Pair24_ab : zmod7Pair24.a = 2 ∧ zmod7Pair24.b = 4 := ⟨rfl, rfl⟩

/-- Explicit AGM orbit over `ZMod 7`:
`(4,2) → (3,6) → (1,2) → (5,3) → (4,1) → (6,5) → (2,4) → (3,6)`. -/
theorem agmStep_zmod7_orbit :
    agmStep not_isSquare_neg_one_zmod7 zmod7Pair42 = zmod7Pair36 ∧
    agmStep not_isSquare_neg_one_zmod7 zmod7Pair36 = zmod7Pair12 ∧
    agmStep not_isSquare_neg_one_zmod7 zmod7Pair12 = zmod7Pair53 ∧
    agmStep not_isSquare_neg_one_zmod7 zmod7Pair53 = zmod7Pair41 ∧
    agmStep not_isSquare_neg_one_zmod7 zmod7Pair41 = zmod7Pair65 ∧
    agmStep not_isSquare_neg_one_zmod7 zmod7Pair65 = zmod7Pair24 ∧
    agmStep not_isSquare_neg_one_zmod7 zmod7Pair24 = zmod7Pair36 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [agmStep_eq_iff, zmod7Pair42_ab.1, zmod7Pair42_ab.2, zmod7Pair36_ab.1, zmod7Pair36_ab.2]
    exact ⟨zmod7_eq_div_two (by decide), by decide⟩
  · rw [agmStep_eq_iff, zmod7Pair36_ab.1, zmod7Pair36_ab.2, zmod7Pair12_ab.1, zmod7Pair12_ab.2]
    exact ⟨zmod7_eq_div_two (by decide), by decide⟩
  · rw [agmStep_eq_iff, zmod7Pair12_ab.1, zmod7Pair12_ab.2, zmod7Pair53_ab.1, zmod7Pair53_ab.2]
    exact ⟨zmod7_eq_div_two (by decide), by decide⟩
  · rw [agmStep_eq_iff, zmod7Pair53_ab.1, zmod7Pair53_ab.2, zmod7Pair41_ab.1, zmod7Pair41_ab.2]
    exact ⟨zmod7_eq_div_two (by decide), by decide⟩
  · rw [agmStep_eq_iff, zmod7Pair41_ab.1, zmod7Pair41_ab.2, zmod7Pair65_ab.1, zmod7Pair65_ab.2]
    exact ⟨zmod7_eq_div_two (by decide), by decide⟩
  · rw [agmStep_eq_iff, zmod7Pair65_ab.1, zmod7Pair65_ab.2, zmod7Pair24_ab.1, zmod7Pair24_ab.2]
    exact ⟨zmod7_eq_div_two (by decide), by decide⟩
  · rw [agmStep_eq_iff, zmod7Pair24_ab.1, zmod7Pair24_ab.2, zmod7Pair36_ab.1, zmod7Pair36_ab.2]
    exact ⟨zmod7_eq_div_two (by decide), by decide⟩

/-- The jellyfish swarm over `ZMod 7` has `12` admissible pairs. -/
theorem card_admissiblePair_zmod7 :
    Nat.card (AdmissiblePair (ZMod 7)) = 12 := by
  rw [card_admissiblePair (by rw [Nat.card_zmod])]
  rw [Nat.card_zmod]

/-- The jellyfish containing `(4, 2)` in `ZMod 7` has size `12` (the unique jellyfish of
$\mathcal{J}_{\mathbb{F}_7}$). -/
theorem jellyfishSize_zmod7 :
    jellyfishSize
      ((agmGraph not_isSquare_neg_one_zmod7).connectedComponentMk zmod7Pair42) = 12 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := agmStep_zmod7_orbit
  rw [jellyfishSize_eq_two_mul_period_agmStep, h0]
  have hper6 : Function.IsPeriodicPt (agmStep not_isSquare_neg_one_zmod7) 6 zmod7Pair36 := by
    change (agmStep not_isSquare_neg_one_zmod7)^[6] zmod7Pair36 = zmod7Pair36
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply,
      h1, h2, h3, h4, h5, h6]
  have hmp : Function.minimalPeriod (agmStep not_isSquare_neg_one_zmod7) zmod7Pair36 = 6 := by
    have hdvd := hper6.minimalPeriod_dvd
    have hpos := hper6.minimalPeriod_pos (by omega)
    have hne1 : (agmStep not_isSquare_neg_one_zmod7)^[1] zmod7Pair36 ≠ zmod7Pair36 := by
      rw [Function.iterate_one, h1]
      intro h
      have ha : (1 : ZMod 7) = 3 := by
        simpa only [zmod7Pair12_ab.1, zmod7Pair36_ab.1] using congrArg AdmissiblePair.a h
      exact absurd ha (by decide)
    have hne2 : (agmStep not_isSquare_neg_one_zmod7)^[2] zmod7Pair36 ≠ zmod7Pair36 := by
      simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, h1, h2]
      intro h
      have ha : (5 : ZMod 7) = 3 := by
        simpa only [zmod7Pair53_ab.1, zmod7Pair36_ab.1] using congrArg AdmissiblePair.a h
      exact absurd ha (by decide)
    have hne3 : (agmStep not_isSquare_neg_one_zmod7)^[3] zmod7Pair36 ≠ zmod7Pair36 := by
      simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, h1, h2, h3]
      intro h
      have ha : (4 : ZMod 7) = 3 := by
        simpa only [zmod7Pair41_ab.1, zmod7Pair36_ab.1] using congrArg AdmissiblePair.a h
      exact absurd ha (by decide)
    have hiter := Function.iterate_minimalPeriod (f := agmStep not_isSquare_neg_one_zmod7)
      (x := zmod7Pair36)
    have hle : Function.minimalPeriod (agmStep not_isSquare_neg_one_zmod7) zmod7Pair36 ≤ 6 :=
      hper6.minimalPeriod_le (by omega)
    interval_cases h : Function.minimalPeriod (agmStep not_isSquare_neg_one_zmod7) zmod7Pair36
    · exact absurd hiter hne1
    · exact absurd hiter hne2
    · exact absurd hiter hne3
    · omega
    · omega
    · rfl
  rw [hmp]

end ZMod7Example

end Papers.arxiv_2302_10387
