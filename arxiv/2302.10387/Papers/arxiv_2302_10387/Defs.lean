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

public import PaperLib.NumberTheory.ClassFieldHecke.BurnsideMass
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.AlgebraicGeometry.EllipticCurve.FreyCurve.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
public import TauCeti.NumberTheory.BinaryQuadraticForm.PrimitiveReduced
public import TauCeti.NumberTheory.HurwitzClassNumber
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Hypergeometry and the AGM over Finite Fields

This module defines the finite-field arithmetic-geometric mean (AGM) iteration, the jellyfish swarm
graph and its connected components, Legendre elliptic curves $E_\lambda$, the trace and
$j$-invariant counting functions $M_{\mathbb{F}_q}(t)$ and $L_{\mathbb{F}_q}(t, j)$, and the
primitive binary quadratic form class number $h(-D)$ used throughout the formalization of
McSpirit and Ono (`arXiv:2302.10387`).

## Main declarations

* `Papers.arxiv_2302_10387.AdmissiblePair`: admissible pairs $(a, b) \in (\mathbb{F}_q^\times)^2$
  with $a \neq \pm b$ and $ab$ a square.
* `Papers.arxiv_2302_10387.agmStep`: the AGM iteration $(a, b) \mapsto (a', b')$ over any field
  in which $-1$ is not a square.
* `Papers.arxiv_2302_10387.agmGraph`: the underlying undirected graph of the AGM jellyfish swarm
  $\mathcal{J}_{\mathbb{F}_q}$, whose connected components are jellyfish.
* `Papers.arxiv_2302_10387.legendreCurve`: the Legendre elliptic curve
  $E_\lambda : y^2 = x(x-1)(x-\lambda)$, implemented via `TauCeti.freyCurve 1 (-λ)`.
* `Papers.arxiv_2302_10387.jellyfishCurveSet` and
  `Papers.arxiv_2302_10387.jellyfishMultiplicity`: the set of $\mathbb{F}_q$-isomorphism classes
  on a jellyfish and the multiplicity $m(\mathcal{J})$.
* `Papers.arxiv_2302_10387.traceJCount` ($M_{\mathbb{F}_q}(t)$),
  `Papers.arxiv_2302_10387.traceIsoClassCount`, `Papers.arxiv_2302_10387.lambdaCount`
  ($L_{\mathbb{F}_q}(t, j)$), and `Papers.arxiv_2302_10387.quadClassNumber` ($h(-D)$).

## Source correspondence

* Section 1 (`arXiv:2302.10387`, `Hyper_Jelly_Draft.tex` lines 76–121, 136–137, 242–309).
* Section 3 (`arXiv:2302.10387`, `Hyper_Jelly_Draft.tex` lines 384–454).

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2302_10387

open TauCeti TauCeti.BurnsideMass WeierstrassCurve

/-! ### Basic field lemmas when `-1` is not a square -/

/-- In any field where `-1` is not a square, `2 ≠ 0`. -/
theorem two_ne_zero_of_not_isSquare_neg_one {F : Type*} [Field F] (hnsq : ¬ IsSquare (-1 : F)) :
    (2 : F) ≠ 0 := by
  intro h2
  apply hnsq
  refine ⟨1, ?_⟩
  have h11 : (1 : F) + 1 = 0 := by rwa [← two_mul, mul_one]
  have h : (-1 : F) = 1 := (eq_neg_of_add_eq_zero_left h11).symm
  rw [h, mul_one]

/-- In a finite field of cardinality `q ≡ 3 (mod 4)`, `-1` is not a square. -/
theorem not_isSquare_neg_one_of_card_mod_four {F : Type*} [Field F] [Finite F]
    (hq : Nat.card F % 4 = 3) : ¬ IsSquare (-1 : F) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card] at hq
  rw [FiniteField.isSquare_neg_one_iff]
  omega

/-- In a finite field of cardinality `q ≡ 3 (mod 4)`, `2 ≠ 0`. -/
theorem two_ne_zero_of_card_mod_four {F : Type*} [Field F] [Finite F]
    (hq : Nat.card F % 4 = 3) : (2 : F) ≠ 0 :=
  two_ne_zero_of_not_isSquare_neg_one (not_isSquare_neg_one_of_card_mod_four hq)

/-- If `-1` is not a square in `F`, then for any nonzero `x : F`, `x` and `-x` cannot both be
squares. -/
theorem not_isSquare_neg_of_isSquare {F : Type*} [Field F] (hnsq : ¬ IsSquare (-1 : F))
    {x : F} (hx0 : x ≠ 0) (hx : IsSquare x) : ¬ IsSquare (-x) := by
  rintro ⟨r, hr⟩
  rcases hx with ⟨s, hs⟩
  have hs0 : s ≠ 0 := by
    intro h0; apply hx0; rw [hs, h0, mul_zero]
  apply hnsq
  refine ⟨r / s, ?_⟩
  have h1 : r * r = -(s * s) := by rw [← hr, ← hs]
  field_simp [hs0]
  rw [sq, sq]
  exact h1.symm

/-- If `-1` is not a square in a finite field `F`, then for any nonzero `x : F`, exactly one of
`x` and `-x` is a square. -/
theorem isSquare_neg_iff_not_isSquare {F : Type*} [Field F] [Finite F]
    (hnsq : ¬ IsSquare (-1 : F)) {x : F} (hx0 : x ≠ 0) :
    IsSquare (-x) ↔ ¬ IsSquare x := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  constructor
  · intro hneg hpos
    exact not_isSquare_neg_of_isSquare hnsq hx0 hpos hneg
  · intro hnot
    have hq1 : quadraticChar F (-1) = -1 :=
      quadraticChar_neg_one_iff_not_isSquare.mpr hnsq
    have hqx : quadraticChar F x = -1 :=
      quadraticChar_neg_one_iff_not_isSquare.mpr hnot
    have hqneg : quadraticChar F (-x) = 1 := by
      rw [show (-x : F) = (-1) * x by ring, map_mul, hq1, hqx]
      norm_num
    exact (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr hx0)).mp hqneg

/-! ### Admissible pairs and the AGM iteration -/

/-- An admissible pair `(a, b)` for the finite-field AGM over `F`: nonzero elements `a, b ∈ F`
with `a ≠ ±b` and `a * b` a square in `F`. -/
@[ext]
structure AdmissiblePair (F : Type*) [Field F] where
  /-- First coordinate `a ∈ Fˣ`. -/
  a : F
  /-- Second coordinate `b ∈ Fˣ`. -/
  b : F
  /-- `a` is nonzero. -/
  ha : a ≠ 0
  /-- `b` is nonzero. -/
  hb : b ≠ 0
  /-- `a ≠ b`. -/
  hne : a ≠ b
  /-- `a ≠ -b`. -/
  hne_neg : a ≠ -b
  /-- `a * b` is a square in `F`. -/
  hsq : IsSquare (a * b)

namespace AdmissiblePair

/-- The underlying ordered pair `(v.a, v.b) ∈ F × F`. -/
def toProd {F : Type*} [Field F] (v : AdmissiblePair F) : F × F := (v.a, v.b)

@[simp]
theorem toProd_fst {F : Type*} [Field F] (v : AdmissiblePair F) : v.toProd.1 = v.a := by rfl

@[simp]
theorem toProd_snd {F : Type*} [Field F] (v : AdmissiblePair F) : v.toProd.2 = v.b := by rfl

theorem toProd_injective {F : Type*} [Field F] : Function.Injective (toProd (F := F)) := by
  intro u v h
  ext
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

instance instFinite {F : Type*} [Field F] [Finite F] : Finite (AdmissiblePair F) :=
  Finite.of_injective toProd toProd_injective

/-- Swap the two coordinates `(a, b) ↦ (b, a)` of an admissible pair. -/
def swap {F : Type*} [Field F] (v : AdmissiblePair F) : AdmissiblePair F where
  a := v.b
  b := v.a
  ha := v.hb
  hb := v.ha
  hne := v.hne.symm
  hne_neg := fun h ↦ v.hne_neg (neg_eq_iff_eq_neg.mp h.symm)
  hsq := by rw [mul_comm]; exact v.hsq

@[simp]
theorem swap_a {F : Type*} [Field F] (v : AdmissiblePair F) : v.swap.a = v.b := by rfl

@[simp]
theorem swap_b {F : Type*} [Field F] (v : AdmissiblePair F) : v.swap.b = v.a := by rfl

@[simp]
theorem swap_swap {F : Type*} [Field F] (v : AdmissiblePair F) : v.swap.swap = v := by
  ext <;> rfl

theorem swap_ne_self {F : Type*} [Field F] (v : AdmissiblePair F) : v.swap ≠ v := by
  intro h
  exact v.hne (congrArg AdmissiblePair.a h).symm

/-- Scaling an admissible pair `(a, b)` by `k ∈ Fˣ` produces `(k * a, k * b)`. -/
def scale {F : Type*} [Field F] (k : Fˣ) (v : AdmissiblePair F) : AdmissiblePair F where
  a := (k : F) * v.a
  b := (k : F) * v.b
  ha := mul_ne_zero k.ne_zero v.ha
  hb := mul_ne_zero k.ne_zero v.hb
  hne := fun h ↦ v.hne (mul_left_cancel₀ k.ne_zero h)
  hne_neg := fun h ↦ v.hne_neg (mul_left_cancel₀ k.ne_zero (by linear_combination h))
  hsq := by
    rcases v.hsq with ⟨r, hr⟩
    refine ⟨(k : F) * r, ?_⟩
    linear_combination (k : F) ^ 2 * hr

@[simp]
theorem scale_a {F : Type*} [Field F] (k : Fˣ) (v : AdmissiblePair F) :
    (v.scale k).a = (k : F) * v.a := by rfl

@[simp]
theorem scale_b {F : Type*} [Field F] (k : Fˣ) (v : AdmissiblePair F) :
    (v.scale k).b = (k : F) * v.b := by rfl

@[simp]
theorem scale_one {F : Type*} [Field F] (v : AdmissiblePair F) : v.scale 1 = v := by
  ext <;> simp [scale]

@[simp]
theorem scale_mul {F : Type*} [Field F] (k₁ k₂ : Fˣ) (v : AdmissiblePair F) :
    v.scale (k₁ * k₂) = (v.scale k₂).scale k₁ := by
  ext <;> simp [scale, mul_assoc]

/-- The Legendre parameter `λ = b² / a²` associated to an admissible pair `(a, b)`. -/
def legendreParam {F : Type*} [Field F] (v : AdmissiblePair F) : F := v.b ^ 2 / v.a ^ 2

theorem legendreParam_def {F : Type*} [Field F] (v : AdmissiblePair F) :
    v.legendreParam = v.b ^ 2 / v.a ^ 2 := by rfl

@[simp]
theorem legendreParam_scale {F : Type*} [Field F] (k : Fˣ) (v : AdmissiblePair F) :
    (v.scale k).legendreParam = v.legendreParam := by
  simp only [legendreParam, scale_a, scale_b, mul_pow]
  field_simp [k.ne_zero, v.ha]

@[simp]
theorem legendreParam_swap {F : Type*} [Field F] (v : AdmissiblePair F) :
    v.swap.legendreParam = v.legendreParam⁻¹ := by
  simp [legendreParam]

theorem legendreParam_isSquare {F : Type*} [Field F] (v : AdmissiblePair F) :
    IsSquare v.legendreParam :=
  ⟨v.b / v.a, by rw [legendreParam]; field_simp [v.ha]⟩

theorem legendreParam_ne_zero {F : Type*} [Field F] (v : AdmissiblePair F) :
    v.legendreParam ≠ 0 :=
  div_ne_zero (pow_ne_zero 2 v.hb) (pow_ne_zero 2 v.ha)

theorem legendreParam_ne_one {F : Type*} [Field F] (v : AdmissiblePair F) :
    v.legendreParam ≠ 1 := by
  intro h
  have hsq : v.b ^ 2 = v.a ^ 2 := (div_eq_one_iff_eq (pow_ne_zero 2 v.ha)).mp h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h2
  · exact v.hne h1.symm
  · exact v.hne_neg (neg_eq_iff_eq_neg.mp h2.symm)

end AdmissiblePair

/-- Existence and uniqueness of the geometric mean `b'` in one AGM step over a finite field where
`-1` is not a square. -/
theorem existsUnique_agm_geom {F : Type*} [Field F] [Finite F]
    (hnsq : ¬ IsSquare (-1 : F)) (v : AdmissiblePair F) :
    ∃! b' : F, b' ^ 2 = v.a * v.b ∧ IsSquare (((v.a + v.b) / 2) * b') := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_not_isSquare_neg_one hnsq
  have ha' : (v.a + v.b) / 2 ≠ 0 :=
    div_ne_zero (fun h ↦ v.hne_neg (eq_neg_of_add_eq_zero_left h)) h2
  rcases v.hsq with ⟨s, hs⟩
  have hs0 : s ≠ 0 := by
    intro h0; apply mul_ne_zero v.ha v.hb; rw [hs, h0, mul_zero]
  have hs_sq : s ^ 2 = v.a * v.b := by rw [sq, hs]
  have huniq : ∀ b₁ b₂ : F,
      b₁ ^ 2 = v.a * v.b → IsSquare (((v.a + v.b) / 2) * b₁) →
      b₂ ^ 2 = v.a * v.b → IsSquare (((v.a + v.b) / 2) * b₂) → b₁ = b₂ := by
    intro b₁ b₂ h₁ hs₁ h₂' hs₂
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h₁.trans h₂'.symm) with h | h
    · exact h
    · exfalso
      have hb₂0 : b₂ ≠ 0 := by
        intro h0; apply mul_ne_zero v.ha v.hb; rw [← h₂', h0, zero_pow two_ne_zero]
      have hneg : IsSquare (-(((v.a + v.b) / 2) * b₂)) := by
        rw [← mul_neg, ← h]; exact hs₁
      exact not_isSquare_neg_of_isSquare hnsq (mul_ne_zero ha' hb₂0) hs₂ hneg
  by_cases hpos : IsSquare (((v.a + v.b) / 2) * s)
  · exact ⟨s, ⟨hs_sq, hpos⟩, fun b' hb' ↦ huniq b' s hb'.1 hb'.2 hs_sq hpos⟩
  · have hneg : IsSquare (((v.a + v.b) / 2) * (-s)) := by
      rw [mul_neg]
      exact (isSquare_neg_iff_not_isSquare hnsq (mul_ne_zero ha' hs0)).mpr hpos
    exact ⟨-s, ⟨by rw [neg_sq, hs_sq], hneg⟩,
      fun b' hb' ↦ huniq b' (-s) hb'.1 hb'.2 (by rw [neg_sq, hs_sq]) hneg⟩

/-- The finite-field arithmetic-geometric mean step `(a, b) ↦ (a', b')`, where
`a' = (a + b) / 2` and `b'` is the unique square root of `a * b` such that `a' * b'` is a square.
-/
noncomputable def agmStep {F : Type*} [Field F] [Finite F]
    (hnsq : ¬ IsSquare (-1 : F)) (v : AdmissiblePair F) : AdmissiblePair F := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_not_isSquare_neg_one hnsq
  let a' : F := (v.a + v.b) / 2
  have hex := existsUnique_agm_geom hnsq v
  let b' : F := Classical.choose hex.exists
  have hb' : b' ^ 2 = v.a * v.b ∧ IsSquare (a' * b') := Classical.choose_spec hex.exists
  have ha'0 : a' ≠ 0 := div_ne_zero (fun h ↦ v.hne_neg (eq_neg_of_add_eq_zero_left h)) h2
  have hb'0 : b' ≠ 0 := by
    intro h0; apply mul_ne_zero v.ha v.hb; rw [← hb'.1, h0, zero_pow two_ne_zero]
  have hsq_ne : a' ^ 2 ≠ b' ^ 2 := by
    intro heq
    have hdiff : (v.a - v.b) ^ 2 = 0 := by
      have : ((v.a + v.b) / 2) ^ 2 = v.a * v.b := by rwa [← hb'.1]
      field_simp [h2] at this
      linear_combination this
    exact v.hne (sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff))
  exact
    { a := a'
      b := b'
      ha := ha'0
      hb := hb'0
      hne := fun h ↦ hsq_ne (by rw [h])
      hne_neg := fun h ↦ hsq_ne (by rw [h, neg_sq])
      hsq := hb'.2 }

@[simp]
theorem agmStep_a {F : Type*} [Field F] [Finite F]
    (hnsq : ¬ IsSquare (-1 : F)) (v : AdmissiblePair F) :
    (agmStep hnsq v).a = (v.a + v.b) / 2 := by rfl

theorem agmStep_b_sq {F : Type*} [Field F] [Finite F]
    (hnsq : ¬ IsSquare (-1 : F)) (v : AdmissiblePair F) :
    (agmStep hnsq v).b ^ 2 = v.a * v.b :=
  (Classical.choose_spec (existsUnique_agm_geom hnsq v).exists).1

theorem agmStep_eq_iff {F : Type*} [Field F] [Finite F]
    (hnsq : ¬ IsSquare (-1 : F)) (v w : AdmissiblePair F) :
    agmStep hnsq v = w ↔ w.a = (v.a + v.b) / 2 ∧ w.b ^ 2 = v.a * v.b := by
  constructor
  · rintro rfl
    exact ⟨rfl, agmStep_b_sq hnsq v⟩
  · rintro ⟨ha, hb⟩
    ext
    · exact ha.symm
    · exact (existsUnique_agm_geom hnsq v).unique
        (Classical.choose_spec (existsUnique_agm_geom hnsq v).exists)
        ⟨hb, ha ▸ w.hsq⟩

theorem agmStep_ne_self {F : Type*} [Field F] [Finite F]
    (hnsq : ¬ IsSquare (-1 : F)) (v : AdmissiblePair F) :
    agmStep hnsq v ≠ v := by
  intro h
  have ha : (v.a + v.b) / 2 = v.a := congrArg AdmissiblePair.a h
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_not_isSquare_neg_one hnsq
  field_simp [h2] at ha
  exact v.hne (by linear_combination -ha)

@[simp]
theorem agmStep_swap {F : Type*} [Field F] [Finite F]
    (hnsq : ¬ IsSquare (-1 : F)) (v : AdmissiblePair F) :
    agmStep hnsq v.swap = agmStep hnsq v := by
  rw [agmStep_eq_iff]
  refine ⟨?_, ?_⟩
  · simp [add_comm]
  · rw [agmStep_b_sq, AdmissiblePair.swap_a, AdmissiblePair.swap_b, mul_comm]

@[simp]
theorem agmStep_scale {F : Type*} [Field F] [Finite F]
    (hnsq : ¬ IsSquare (-1 : F)) (k : Fˣ) (v : AdmissiblePair F) :
    agmStep hnsq (v.scale k) = (agmStep hnsq v).scale k := by
  rw [agmStep_eq_iff]
  refine ⟨?_, ?_⟩
  · simp only [AdmissiblePair.scale_a, AdmissiblePair.scale_b, agmStep_a]
    ring
  · simp only [AdmissiblePair.scale_b, AdmissiblePair.scale_a, mul_pow, agmStep_b_sq]
    ring

/-! ### The jellyfish swarm graph -/

/-- The underlying undirected graph of the AGM jellyfish swarm $\mathcal{J}_{\mathbb{F}_q}$ on
admissible pairs over `F`: two distinct admissible pairs are adjacent when one is the AGM image of
the other. -/
noncomputable def agmGraph {F : Type*} [Field F] [Finite F] (hnsq : ¬ IsSquare (-1 : F)) :
    SimpleGraph (AdmissiblePair F) where
  Adj u v := agmStep hnsq u = v ∨ agmStep hnsq v = u
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun v h ↦ by rcases h with h | h <;> exact agmStep_ne_self hnsq v h⟩

@[simp]
theorem agmGraph_adj {F : Type*} [Field F] [Finite F] (hnsq : ¬ IsSquare (-1 : F))
    (u v : AdmissiblePair F) :
    (agmGraph hnsq).Adj u v ↔ agmStep hnsq u = v ∨ agmStep hnsq v = u := by
  rfl

/-- A jellyfish in $\mathcal{J}_{\mathbb{F}_q}$ is a connected component of `agmGraph hnsq`. -/
abbrev Jellyfish {F : Type*} [Field F] [Finite F] (hnsq : ¬ IsSquare (-1 : F)) : Type _ :=
  (agmGraph hnsq).ConnectedComponent

/-- The number of vertices `#𝓙` in a jellyfish `J`. -/
noncomputable def jellyfishSize {F : Type*} [Field F] [Finite F] {hnsq : ¬ IsSquare (-1 : F)}
    (J : Jellyfish hnsq) : ℕ :=
  J.supp.ncard

theorem jellyfishSize_def {F : Type*} [Field F] [Finite F] {hnsq : ¬ IsSquare (-1 : F)}
    (J : Jellyfish hnsq) : jellyfishSize J = J.supp.ncard := by rfl

/-! ### Legendre elliptic curves, isomorphism classes, and counting functions -/

/-- The Legendre elliptic curve $E_\lambda : y^2 = x(x - 1)(x - \lambda)$, represented via the
canonical `TauCeti.freyCurve 1 (-λ)`. -/
def legendreCurve {F : Type*} [CommRing F] (lam : F) : WeierstrassCurve F :=
  TauCeti.freyCurve 1 (-lam)

theorem legendreCurve_def {F : Type*} [CommRing F] (lam : F) :
    legendreCurve lam = TauCeti.freyCurve 1 (-lam) := by rfl

@[simp]
theorem legendreCurve_a₁ {F : Type*} [CommRing F] (lam : F) : (legendreCurve lam).a₁ = 0 :=
  TauCeti.freyCurve_a₁ 1 (-lam)

@[simp]
theorem legendreCurve_a₂ {F : Type*} [CommRing F] (lam : F) :
    (legendreCurve lam).a₂ = -(lam + 1) := by
  rw [legendreCurve, TauCeti.freyCurve_a₂]; ring

@[simp]
theorem legendreCurve_a₃ {F : Type*} [CommRing F] (lam : F) : (legendreCurve lam).a₃ = 0 :=
  TauCeti.freyCurve_a₃ 1 (-lam)

@[simp]
theorem legendreCurve_a₄ {F : Type*} [CommRing F] (lam : F) : (legendreCurve lam).a₄ = lam := by
  rw [legendreCurve, TauCeti.freyCurve_a₄]; ring

@[simp]
theorem legendreCurve_a₆ {F : Type*} [CommRing F] (lam : F) : (legendreCurve lam).a₆ = 0 :=
  TauCeti.freyCurve_a₆ 1 (-lam)

/-- `E_λ` is elliptic over a field `F` of characteristic `≠ 2` iff `λ ≠ 0` and `λ ≠ 1`. -/
theorem isElliptic_legendreCurve_iff {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (lam : F) :
    (legendreCurve lam).IsElliptic ↔ lam ≠ 0 ∧ lam ≠ 1 := by
  rw [legendreCurve, TauCeti.isElliptic_freyCurve_iff_ne_zero h2]
  constructor
  · rintro ⟨-, hneg, hsum⟩
    exact ⟨neg_ne_zero.mp hneg, fun h ↦ hsum (by rw [h]; ring)⟩
  · rintro ⟨h0, h1⟩
    exact ⟨one_ne_zero, neg_ne_zero.mpr h0, fun h ↦ h1 (by linear_combination -h)⟩

theorem isElliptic_legendreCurve {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {lam : F}
    (h0 : lam ≠ 0) (h1 : lam ≠ 1) : (legendreCurve lam).IsElliptic :=
  (isElliptic_legendreCurve_iff h2 lam).mpr ⟨h0, h1⟩

/-- The `j`-invariant formula $j(E_\lambda) = 256 (\lambda^2 - \lambda + 1)^3 / (\lambda^2
(\lambda - 1)^2)$. -/
theorem legendreCurve_j {F : Type*} [Field F] (lam : F) [(legendreCurve lam).IsElliptic] :
    (legendreCurve lam).j = 256 * (lam ^ 2 - lam + 1) ^ 3 / (lam ^ 2 * (lam - 1) ^ 2) := by
  have hE : (freyCurve 1 (-lam)).IsElliptic := ‹_›
  have h := TauCeti.freyCurve_j (1 : F) (-lam)
  change (freyCurve 1 (-lam)).j = _
  rw [h]
  congr 1
  · ring
  · ring

/-- The set of square Legendre parameters $\mathbb{F}_q^{\times 2} \setminus \{0, 1\}$. -/
def squareParams (F : Type*) [Field F] : Set F :=
  { lam : F | IsSquare lam ∧ lam ≠ 0 ∧ lam ≠ 1 }

@[simp]
theorem mem_squareParams {F : Type*} [Field F] {lam : F} :
    lam ∈ squareParams F ↔ IsSquare lam ∧ lam ≠ 0 ∧ lam ≠ 1 := by
  rfl

/-- The `F`-isomorphism class of `E_λ` in `TauCeti.BurnsideMass.IsoClass F`. -/
def legendreIsoClass {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {lam : F}
    (h0 : lam ≠ 0) (h1 : lam ≠ 1) : IsoClass F :=
  Quotient.mk (isoSetoid F) ⟨legendreCurve lam, isElliptic_legendreCurve h2 h0 h1⟩

theorem legendreIsoClass_def {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {lam : F}
    (h0 : lam ≠ 0) (h1 : lam ≠ 1) :
    legendreIsoClass h2 h0 h1 =
      Quotient.mk (isoSetoid F) ⟨legendreCurve lam, isElliptic_legendreCurve h2 h0 h1⟩ := by
  rfl

@[simp]
theorem legendreIsoClass_frobeniusTrace {F : Type*} [Field F] [Finite F] (h2 : (2 : F) ≠ 0)
    {lam : F} (h0 : lam ≠ 0) (h1 : lam ≠ 1) :
    (legendreIsoClass h2 h0 h1).frobeniusTrace = (legendreCurve lam).frobeniusTrace := by
  rw [legendreIsoClass_def, IsoClass.frobeniusTrace_mk]

@[simp]
theorem legendreIsoClass_j {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {lam : F} (h0 : lam ≠ 0) (h1 : lam ≠ 1) :
    let _ := isElliptic_legendreCurve h2 h0 h1
    (legendreIsoClass h2 h0 h1).j = (legendreCurve lam).j := by
  rw [legendreIsoClass_def]
  exact IsoClass.j_mk ⟨legendreCurve lam, isElliptic_legendreCurve h2 h0 h1⟩

/-- The `F`-isomorphism class of the Legendre curve attached to an admissible pair `v`. -/
def pairIsoClass {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (v : AdmissiblePair F) : IsoClass F :=
  legendreIsoClass h2 v.legendreParam_ne_zero v.legendreParam_ne_one

theorem pairIsoClass_def {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (v : AdmissiblePair F) :
    pairIsoClass h2 v =
      legendreIsoClass h2 v.legendreParam_ne_zero v.legendreParam_ne_one := by
  rfl

@[simp]
theorem pairIsoClass_scale {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (k : Fˣ) (v : AdmissiblePair F) :
    pairIsoClass h2 (v.scale k) = pairIsoClass h2 v := by
  simp only [pairIsoClass, legendreIsoClass, AdmissiblePair.legendreParam_scale]

/-- The set of `F`-isomorphism classes of Legendre curves appearing on a jellyfish `J`. -/
noncomputable def jellyfishCurveSet {F : Type*} [Field F] [Finite F] {hnsq : ¬ IsSquare (-1 : F)}
    (J : Jellyfish hnsq) : Set (IsoClass F) :=
  pairIsoClass (two_ne_zero_of_not_isSquare_neg_one hnsq) '' J.supp

theorem mem_jellyfishCurveSet {F : Type*} [Field F] [Finite F] {hnsq : ¬ IsSquare (-1 : F)}
    {J : Jellyfish hnsq} {c : IsoClass F} :
    c ∈ jellyfishCurveSet J ↔
      ∃ v ∈ J.supp, pairIsoClass (two_ne_zero_of_not_isSquare_neg_one hnsq) v = c := by
  rfl

/-- The multiplicity `m(𝓙)` with which a jellyfish `J` appears in $\mathcal{J}_{\mathbb{F}_q}$,
defined as the number of jellyfish having the same set of `F`-isomorphism classes of elliptic
curves. -/
noncomputable def jellyfishMultiplicity {F : Type*} [Field F] [Finite F]
    {hnsq : ¬ IsSquare (-1 : F)} (J : Jellyfish hnsq) : ℕ :=
  { J' : Jellyfish hnsq | jellyfishCurveSet J' = jellyfishCurveSet J }.ncard

theorem jellyfishMultiplicity_def {F : Type*} [Field F] [Finite F] {hnsq : ¬ IsSquare (-1 : F)}
    (J : Jellyfish hnsq) :
    jellyfishMultiplicity J =
      { J' : Jellyfish hnsq | jellyfishCurveSet J' = jellyfishCurveSet J }.ncard := by rfl

/-- The set of distinct `j`-invariants of Legendre curves `E_λ` (`λ ∈ Fˣ² \ {1}`) of trace `t`. -/
def agmJInvariants (F : Type*) [Field F] [Finite F] (h2 : (2 : F) ≠ 0) (t : ℤ) : Set F :=
  { j : F | ∃ (lam : F) (h : lam ∈ squareParams F),
      let _ := isElliptic_legendreCurve h2 h.2.1 h.2.2
      (legendreCurve lam).frobeniusTrace = t ∧ (legendreCurve lam).j = j }

@[simp]
theorem mem_agmJInvariants {F : Type*} [Field F] [Finite F] (h2 : (2 : F) ≠ 0) (t : ℤ) {j : F} :
    j ∈ agmJInvariants F h2 t ↔
      ∃ (lam : F) (_ : IsSquare lam) (h0 : lam ≠ 0) (h1 : lam ≠ 1),
        let _ := isElliptic_legendreCurve h2 h0 h1
        (legendreCurve lam).frobeniusTrace = t ∧ (legendreCurve lam).j = j := by
  constructor
  · rintro ⟨lam, h, ht, hj⟩
    exact ⟨lam, h.1, h.2.1, h.2.2, ht, hj⟩
  · rintro ⟨lam, hsq, h0, h1, ht, hj⟩
    exact ⟨lam, ⟨hsq, h0, h1⟩, ht, hj⟩

/-- `M_{\mathbb{F}_q}(t)`: the number of distinct `j`-invariants across jellyfish curves of
Frobenius trace `t`. -/
noncomputable def traceJCount (F : Type*) [Field F] [Finite F] (h2 : (2 : F) ≠ 0) (t : ℤ) : ℕ :=
  (agmJInvariants F h2 t).ncard

theorem traceJCount_def (F : Type*) [Field F] [Finite F] (h2 : (2 : F) ≠ 0) (t : ℤ) :
    traceJCount F h2 t = (agmJInvariants F h2 t).ncard := by rfl

/-- The set of `F`-isomorphism classes of Legendre curves `E_λ` (`λ ∈ Fˣ² \ {1}`) of trace `t`. -/
def agmIsoClasses (F : Type*) [Field F] [Finite F] (h2 : (2 : F) ≠ 0) (t : ℤ) :
    Set (IsoClass F) :=
  { c : IsoClass F | c.frobeniusTrace = t ∧
      ∃ (lam : F) (h : lam ∈ squareParams F), legendreIsoClass h2 h.2.1 h.2.2 = c }

@[simp]
theorem mem_agmIsoClasses {F : Type*} [Field F] [Finite F] (h2 : (2 : F) ≠ 0) (t : ℤ)
    {c : IsoClass F} :
    c ∈ agmIsoClasses F h2 t ↔
      c.frobeniusTrace = t ∧
        ∃ (lam : F) (_ : IsSquare lam) (h0 : lam ≠ 0) (h1 : lam ≠ 1),
          legendreIsoClass h2 h0 h1 = c := by
  constructor
  · rintro ⟨ht, lam, h, hc⟩
    exact ⟨ht, lam, h.1, h.2.1, h.2.2, hc⟩
  · rintro ⟨ht, lam, hsq, h0, h1, hc⟩
    exact ⟨ht, lam, ⟨hsq, h0, h1⟩, hc⟩

/-- The number of `F`-isomorphism classes of Legendre curves `E_λ` (`λ ∈ Fˣ² \ {1}`) of trace `t`.
-/
noncomputable def traceIsoClassCount (F : Type*) [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) (t : ℤ) : ℕ :=
  (agmIsoClasses F h2 t).ncard

theorem traceIsoClassCount_def (F : Type*) [Field F] [Finite F] (h2 : (2 : F) ≠ 0) (t : ℤ) :
    traceIsoClassCount F h2 t = (agmIsoClasses F h2 t).ncard := by rfl

/-- The set of square Legendre parameters `λ ∈ Fˣ² \ {1}` whose curve `E_λ` has trace `t` and
`j`-invariant `j`. -/
def agmLambdas (F : Type*) [Field F] [Finite F] (h2 : (2 : F) ≠ 0) (t : ℤ) (j : F) : Set F :=
  { lam : F | ∃ h : lam ∈ squareParams F,
      let _ := isElliptic_legendreCurve h2 h.2.1 h.2.2
      (legendreCurve lam).frobeniusTrace = t ∧ (legendreCurve lam).j = j }

@[simp]
theorem mem_agmLambdas {F : Type*} [Field F] [Finite F] (h2 : (2 : F) ≠ 0) (t : ℤ) (j : F)
    {lam : F} :
    lam ∈ agmLambdas F h2 t j ↔
      ∃ (_ : IsSquare lam) (h0 : lam ≠ 0) (h1 : lam ≠ 1),
        let _ := isElliptic_legendreCurve h2 h0 h1
        (legendreCurve lam).frobeniusTrace = t ∧ (legendreCurve lam).j = j := by
  constructor
  · rintro ⟨h, ht, hj⟩
    exact ⟨h.1, h.2.1, h.2.2, ht, hj⟩
  · rintro ⟨hsq, h0, h1, ht, hj⟩
    exact ⟨⟨hsq, h0, h1⟩, ht, hj⟩

/-- `L_{\mathbb{F}_q}(t, j)`: the number of distinct `λ ∈ Fˣ² \ {1}` such that `E_λ` has trace
`t` and `j`-invariant `j`. -/
noncomputable def lambdaCount (F : Type*) [Field F] [Finite F] (h2 : (2 : F) ≠ 0)
    (t : ℤ) (j : F) : ℕ :=
  (agmLambdas F h2 t j).ncard

theorem lambdaCount_def (F : Type*) [Field F] [Finite F] (h2 : (2 : F) ≠ 0) (t : ℤ) (j : F) :
    lambdaCount F h2 t j = (agmLambdas F h2 t j).ncard := by rfl

/-- Gauss's class number `h(-D)` of primitive positive definite binary quadratic forms of
discriminant `-D`, defined directly via `TauCeti.primitiveReducedForms D`. -/
def quadClassNumber (D : ℕ) : ℕ :=
  (TauCeti.primitiveReducedForms D).card

theorem quadClassNumber_def (D : ℕ) :
    quadClassNumber D = (TauCeti.primitiveReducedForms D).card := by rfl

end Papers.arxiv_2302_10387
