module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Maletti, Nils Oskar Nuernbergk,
   "Pumping Lemmata for Recognizable Weighted Languages over Artinian Semirings",
   arXiv:2309.02758, https://arxiv.org/abs/2309.02758, DOI:
   https://doi.org/10.4204/EPTCS.386.13. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.DualNumber
public import Mathlib.Data.NNRat.Defs
public import Mathlib.RingTheory.Artinian.Defs
public import Papers.arxiv_2309_02758.Defs

import Mathlib.Algebra.Order.Nonneg.Field
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Ideal.Span
import TauCeti.Algebra.DualNumber.Basic

/-!
# Semimodules of Finite Length and Artinian Semirings

Formalizes Section 3 of Andreas Maletti and Nils Oskar Nuernbergk, *Pumping Lemmata for
Recognizable Weighted Languages over Artinian Semirings* (`arXiv:2309.02758`).

## Main definitions

- `AddInftyNNRat`: the `ℚ≥0`-semimodule `ℚ≥0 ∪ {∞}` from Example 3.2(iii).
- `QMax`: the semifield `ℚᵐᵃˣ = (ℚ≥0, max, ·, 0, 1)` from Example 3.4 and Lemma 3.5.

## Main results

- `semimoduleLength_eq_finrank`, `hasFiniteLength_of_finiteDimensional`: finite-dimensional vector
  spaces have finite length equal to their dimension (Section 3, Example 3.2(i)).
- `semimoduleLength_int_eq_top`: `ℓ(ℤ) = ∞` as a `ℤ`-module (Section 3).
- `semimoduleLength_addInftyNNRat`, `not_exists_injective_addMonoidHom_addInftyNNRat`:
  `ℓ(ℚ≥0 ∪ {∞}) = 2` and it cannot embed into any module over a ring (Example 3.2(iii)).
- `semimoduleLength_self_of_semifield`, `semimoduleLength_qMax`: every semifield `S` has
  `ℓ(S) = 1`, in particular `ℓ(ℚᵐᵃˣ) = 1` (Example 3.4).
- `semimoduleLength_qMax_prod_eq_top`: `ℓ(ℚᵐᵃˣ ⊕ ℚᵐᵃˣ) = ∞` (Lemma 3.5, `counterexample`).
- `semimoduleLength_eq_add_quotient`, `semimoduleLength_prod_ring`,
  `semimoduleLength_le_mul_of_fin_gen`: length formulas over rings (Theorem 3.6, `artinrings`).
- `isArtinianSemiring_iff_isArtinianRing`, `isArtinianSemiring_of_field`,
  `isArtinianSemiring_dualNumber_rat`: Artinian semirings coincide with Artinian rings in the
  ring case and include all fields, finite semirings, and `ℚ[x]/(x^2)` (Section 1, Section 3).
- `surjective_of_injective_of_hasFiniteLength`, `injective_of_surjective_of_isArtinianSemiring`,
  `surjective_iff_injective_of_isArtinianSemiring`: over an Artinian semiring, an endomorphism of
  a finite-length semimodule is surjective iff it is injective (Theorem 3.8, `inj=surj`).
-/

public section

namespace Papers.arxiv_2309_02758

universe u v w

/-! ### Vector spaces and `ℤ` (Section 3, Example 3.2(i)) -/

section VectorSpaceAndInt

/-- For a finite-dimensional vector space `V` over a division ring `K`, `ℓ(V) = dim V`
(Section 3). -/
theorem semimoduleLength_eq_finrank (K : Type u) (V : Type v)
    [DivisionRing K] [AddCommGroup V] [Module K V] [Module.Finite K V] :
    semimoduleLength K V = Module.finrank K V := by
  rw [semimoduleLength_eq_moduleLength, Module.length_eq_finrank]

/-- Finite-dimensional vector spaces over fields have finite length (Section 3, Example 3.2(i)). -/
theorem hasFiniteLength_of_finiteDimensional (K : Type u) (V : Type v)
    [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V] :
    HasFiniteLength K V := by
  rw [hasFiniteLength_iff_ne_top, semimoduleLength_eq_finrank]
  exact ENat.natCast_ne_top _

/-- The `ℤ`-module `ℤ` has infinite length `ℓ(ℤ) = ∞` (Section 3). -/
theorem semimoduleLength_int_eq_top : semimoduleLength ℤ ℤ = ⊤ := by
  refine semimoduleLength_eq_top_of_forall_natCast_le fun m ↦ ?_
  let chain : Fin (m + 1) → Submodule ℤ ℤ :=
    fun i ↦ Submodule.span ℤ {((2 : ℤ) ^ (m - i.val))}
  have hstrict : StrictMono chain := by
    refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
    have hi : m - i.succ.val + 1 = m - i.castSucc.val := by
      simp only [Fin.val_succ, Fin.val_castSucc]
      omega
    have hle : chain i.castSucc ≤ chain i.succ := by
      rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
      refine ⟨2, ?_⟩
      simp only [smul_eq_mul, ← hi, pow_succ']
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hmem : (2 : ℤ) ^ (m - i.succ.val) ∈ chain i.castSucc := by
      rw [heq]
      exact Submodule.subset_span rfl
    rw [Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨k, hk⟩
    rw [smul_eq_mul, ← hi, pow_succ'] at hk
    have hpos : (2 : ℤ) ^ (m - i.succ.val) ≠ 0 := by positivity
    have h1 : k * 2 = 1 := mul_right_cancel₀ hpos (by linarith)
    omega
  let p : LTSeries (Submodule ℤ ℤ) :=
    { length := m
      toFun := chain
      step := fun i ↦ hstrict i.castSucc_lt_succ }
  exact ltSeries_length_le_semimoduleLength p

end VectorSpaceAndInt

/-! ### Example 3.2(iii): `ℚ≥0 ∪ {∞}` as a `ℚ≥0`-semimodule -/

/-- The commutative monoid `M = ℚ≥0 ∪ {∞}` with `u + ∞ = ∞` and `ℚ≥0`-action given by
`0 • u = 0`, `m • ∞ = ∞` for `m ≠ 0`, and `m • q = m * q` (Section 3, Example 3.2(iii)). -/
@[ext]
structure AddInftyNNRat where
  /-- Underlying element in `Option ℚ≥0`, where `none` represents `∞` and `some q` represents
  `q ∈ ℚ≥0`. -/
  val : Option NNRat
  deriving DecidableEq

namespace AddInftyNNRat

/-- The finite embedding `ℚ≥0 → AddInftyNNRat`. -/
def ofNNRat (q : NNRat) : AddInftyNNRat := ⟨some q⟩

/-- The absorptive infinity element `∞ ∈ AddInftyNNRat`. -/
def infty : AddInftyNNRat := ⟨none⟩

instance : Zero AddInftyNNRat := ⟨ofNNRat 0⟩

instance : Add AddInftyNNRat :=
  ⟨fun a b ↦
    match a.val, b.val with
    | some x, some y => ⟨some (x + y)⟩
    | _, _ => ⟨none⟩⟩

instance : AddCommMonoid AddInftyNNRat where
  add_assoc a b c := by
    rcases a with ⟨_ | x⟩ <;> rcases b with ⟨_ | y⟩ <;> rcases c with ⟨_ | z⟩
    all_goals first | rfl | exact AddInftyNNRat.ext (congrArg Option.some (add_assoc x y z))
  zero_add a := by
    rcases a with ⟨_ | x⟩
    · rfl
    · exact AddInftyNNRat.ext (congrArg Option.some (zero_add x))
  add_zero a := by
    rcases a with ⟨_ | x⟩
    · rfl
    · exact AddInftyNNRat.ext (congrArg Option.some (add_zero x))
  add_comm a b := by
    rcases a with ⟨_ | x⟩ <;> rcases b with ⟨_ | y⟩
    all_goals first | rfl | exact AddInftyNNRat.ext (congrArg Option.some (add_comm x y))
  nsmul := nsmulRec

instance : SMul NNRat AddInftyNNRat :=
  ⟨fun m u ↦
    if m = 0 then 0
    else
      match u.val with
      | none => infty
      | some q => ofNNRat (m * q)⟩

private theorem smul_def (m : NNRat) (u : AddInftyNNRat) :
    m • u = if m = 0 then 0 else match u.val with | none => infty | some q => ofNNRat (m * q) :=
  rfl

theorem zero_eq_ofNNRat : (0 : AddInftyNNRat) = ofNNRat 0 := by rfl

private theorem zero_smul' (u : AddInftyNNRat) : (0 : NNRat) • u = 0 := by
  simp [smul_def]

@[simp] theorem smul_ofNNRat (m q : NNRat) : m • ofNNRat q = ofNNRat (m * q) := by
  by_cases hm : m = 0
  · subst hm; simp [smul_def, zero_eq_ofNNRat]
  · simp [smul_def, hm, ofNNRat]

@[simp] theorem smul_infty_of_ne_zero {m : NNRat} (hm : m ≠ 0) : m • infty = infty := by
  simp [smul_def, hm, infty]

@[simp] theorem add_infty (u : AddInftyNNRat) : u + infty = infty := by
  rcases u with ⟨_ | x⟩ <;> rfl

@[simp] theorem infty_add (u : AddInftyNNRat) : infty + u = infty := by
  rcases u with ⟨_ | x⟩ <;> rfl

@[simp] theorem ofNNRat_add (x y : NNRat) : ofNNRat x + ofNNRat y = ofNNRat (x + y) := by rfl

instance : Module NNRat AddInftyNNRat where
  one_smul u := by
    rcases u with ⟨_ | q⟩
    · exact smul_infty_of_ne_zero one_ne_zero
    · change (1 : NNRat) • ofNNRat q = ofNNRat q
      simp
  mul_smul r s u := by
    rcases u with ⟨_ | q⟩
    · by_cases hr : r = 0
      · subst hr; simp [zero_smul']
      · by_cases hs : s = 0
        · subst hs
          change ((r * 0 : NNRat) • infty) = r • ((0 : NNRat) • infty)
          rw [mul_zero, zero_smul', zero_eq_ofNNRat, smul_ofNNRat, mul_zero]
        · change (r * s) • infty = r • (s • infty)
          rw [smul_infty_of_ne_zero (mul_ne_zero hr hs), smul_infty_of_ne_zero hs,
            smul_infty_of_ne_zero hr]
    · change (r * s) • ofNNRat q = r • (s • ofNNRat q)
      simp [mul_assoc]
  smul_zero r := by
    rw [zero_eq_ofNNRat, smul_ofNNRat, mul_zero]
  smul_add r u v := by
    by_cases hr : r = 0
    · subst hr; simp [zero_smul']
    · rcases u with ⟨_ | x⟩ <;> rcases v with ⟨_ | y⟩
      · change r • (infty + infty) = r • infty + r • infty
        simp [hr]
      · change r • (infty + ofNNRat y) = r • infty + r • ofNNRat y
        simp [hr]
      · change r • (ofNNRat x + infty) = r • ofNNRat x + r • infty
        simp [hr]
      · change r • (ofNNRat x + ofNNRat y) = r • ofNNRat x + r • ofNNRat y
        simp [mul_add]
  add_smul r s u := by
    rcases u with ⟨_ | q⟩
    · by_cases hr : r = 0 <;> by_cases hs : s = 0
      · subst hr; subst hs; simp [zero_smul']
      · subst hr; simp [zero_smul']
      · subst hs; simp [zero_smul']
      · have hrs : r + s ≠ 0 := by
          intro h
          have := (add_eq_zero.mp h).1
          exact hr this
        change (r + s) • infty = r • infty + s • infty
        rw [smul_infty_of_ne_zero hrs, smul_infty_of_ne_zero hr, smul_infty_of_ne_zero hs,
          add_infty]
    · change (r + s) • ofNNRat q = r • ofNNRat q + s • ofNNRat q
      simp [add_mul]
  zero_smul u := by exact zero_smul' u

/-- The subsemimodule `{0, ∞}` of `AddInftyNNRat`. -/
def zeroInftySub : Submodule NNRat AddInftyNNRat where
  carrier := {u | u = 0 ∨ u = infty}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> simp
  smul_mem' := by
    rintro r a (rfl | rfl)
    · exact Or.inl (smul_zero r)
    · by_cases hr : r = 0
      · subst hr; exact Or.inl (zero_smul' infty)
      · exact Or.inr (smul_infty_of_ne_zero hr)

/-- The subsemimodule `ℚ≥0` of finite elements of `AddInftyNNRat`. -/
def finiteSub : Submodule NNRat AddInftyNNRat where
  carrier := {u | ∃ q : NNRat, u = ofNNRat q}
  zero_mem' := ⟨0, rfl⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, rfl⟩
  smul_mem' := by
    rintro r _ ⟨q, rfl⟩
    exact ⟨r * q, smul_ofNNRat r q⟩

/-- Classification of all subsemimodules of `AddInftyNNRat`: the only subsemimodules are
`⊥`, `{0, ∞}`, `ℚ≥0`, and `⊤` (Section 3, Example 3.2(iii)). -/
theorem submodule_eq_cases (N : Submodule NNRat AddInftyNNRat) :
    N = ⊥ ∨ N = zeroInftySub ∨ N = finiteSub ∨ N = ⊤ := by
  by_cases hfin : ∃ q : NNRat, q ≠ 0 ∧ ofNNRat q ∈ N
  · rcases hfin with ⟨q, hq, hqN⟩
    have hall : ∀ r : NNRat, ofNNRat r ∈ N := by
      intro r
      have h := N.smul_mem (r * q⁻¹) hqN
      rw [smul_ofNNRat, mul_assoc, inv_mul_cancel₀ hq, mul_one] at h
      exact h
    by_cases hinf : infty ∈ N
    · right; right; right
      rw [eq_top_iff]
      rintro ⟨_ | r⟩ _
      · exact hinf
      · exact hall r
    · right; right; left
      ext ⟨_ | r⟩
      · exact ⟨fun h ↦ (hinf h).elim, by rintro ⟨_, h⟩; cases h⟩
      · exact ⟨fun _ ↦ ⟨r, rfl⟩, fun _ ↦ hall r⟩
  · push Not at hfin
    by_cases hinf : infty ∈ N
    · right; left
      ext ⟨_ | r⟩
      · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ hinf⟩
      · constructor
        · intro hr
          by_cases hr0 : r = 0
          · subst hr0; exact Or.inl rfl
          · exact (hfin r hr0 hr).elim
        · rintro (h | h)
          · rw [h]; exact N.zero_mem
          · cases h
    · left
      ext ⟨_ | r⟩
      · exact ⟨fun h ↦ (hinf h).elim, fun h ↦ by cases h⟩
      · constructor
        · intro hr
          by_cases hr0 : r = 0
          · subst hr0; exact Submodule.zero_mem ⊥
          · exact (hfin r hr0 hr).elim
        · intro h
          rw [Submodule.mem_bot] at h
          rw [h]; exact N.zero_mem

/-- Example 3.2(iii): `ℓ(ℚ≥0 ∪ {∞}) = 2` as a `ℚ≥0`-semimodule. -/
theorem semimoduleLength_addInftyNNRat :
    semimoduleLength NNRat AddInftyNNRat = 2 := by
  classical
  have hne_zf : ¬ (zeroInftySub ≤ finiteSub) := by
    intro h
    have : infty ∈ finiteSub := h (Or.inr rfl)
    rcases this with ⟨_, hc⟩
    cases hc
  have hne_fz : ¬ (finiteSub ≤ zeroInftySub) := by
    intro h
    have : ofNNRat 1 ∈ zeroInftySub := h ⟨1, rfl⟩
    rcases this with h1 | h2
    · exact one_ne_zero (Option.some.inj (congrArg AddInftyNNRat.val h1))
    · cases h2
  have hbot_lt : (⊥ : Submodule NNRat AddInftyNNRat) < zeroInftySub := by
    refine lt_of_le_of_ne bot_le fun h ↦ ?_
    have : infty ∈ (⊥ : Submodule NNRat AddInftyNNRat) := by rw [h]; exact Or.inr rfl
    rw [Submodule.mem_bot] at this
    cases this
  have hzi_lt : zeroInftySub < (⊤ : Submodule NNRat AddInftyNNRat) := by
    refine lt_of_le_of_ne le_top fun h ↦ ?_
    have : ofNNRat 1 ∈ zeroInftySub := by rw [h]; trivial
    rcases this with h1 | h2
    · exact one_ne_zero (Option.some.inj (congrArg AddInftyNNRat.val h1))
    · cases h2
  apply le_antisymm
  · rw [semimoduleLength_le_iff]
    intro p
    let rk : Submodule NNRat AddInftyNNRat → ℕ :=
      fun N ↦ if N = ⊥ then 0 else if N = ⊤ then 2 else 1
    have hrk_strict : StrictMono rk := by
      intro A B hAB
      have hbot_ne_top : (⊥ : Submodule NNRat AddInftyNNRat) ≠ ⊤ :=
        (lt_trans hbot_lt hzi_lt).ne
      rcases submodule_eq_cases A with rfl | rfl | rfl | rfl <;>
        rcases submodule_eq_cases B with rfl | rfl | rfl | rfl
      · exact (lt_irrefl _ hAB).elim
      · simp [rk, hbot_lt.ne', hzi_lt.ne]
      · have hne1 : finiteSub ≠ ⊥ := fun h ↦ hne_fz (by rw [h]; exact bot_le)
        have hne2 : finiteSub ≠ ⊤ := fun h ↦ hne_zf (by rw [h]; exact le_top)
        simp [rk, hne1, hne2]
      · simp [rk, hbot_ne_top.symm]
      · exact (not_lt_of_ge bot_le hAB).elim
      · exact (lt_irrefl _ hAB).elim
      · exact (hne_zf hAB.le).elim
      · simp [rk, hbot_lt.ne', hzi_lt.ne, hbot_ne_top.symm]
      · exact (not_lt_of_ge bot_le hAB).elim
      · exact (hne_fz hAB.le).elim
      · exact (lt_irrefl _ hAB).elim
      · have hne1 : finiteSub ≠ ⊥ := fun h ↦ hne_fz (by rw [h]; exact bot_le)
        have hne2 : finiteSub ≠ ⊤ := fun h ↦ hne_zf (by rw [h]; exact le_top)
        simp [rk, hne1, hne2, hbot_ne_top.symm]
      · exact (not_lt_of_ge le_top hAB).elim
      · exact (not_lt_of_ge le_top hAB).elim
      · exact (not_lt_of_ge le_top hAB).elim
      · exact (lt_irrefl _ hAB).elim
    have hbound : ∀ i : Fin (p.length + 1), i.val ≤ rk (p i) := by
      intro i
      induction i using Fin.induction with
      | zero => exact Nat.zero_le _
      | succ j ih =>
        exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hrk_strict (p.strictMono j.castSucc_lt_succ)))
    have hrk_le : rk (p (Fin.last p.length)) ≤ 2 := by
      dsimp [rk]
      split_ifs <;> omega
    exact Nat.cast_le.mpr (le_trans (hbound (Fin.last p.length)) hrk_le)
  · let p : LTSeries (Submodule NNRat AddInftyNNRat) :=
      { length := 2
        toFun := ![⊥, zeroInftySub, ⊤]
        step := fun i ↦ by
          fin_cases i
          · exact hbot_lt
          · exact hzi_lt }
    exact ltSeries_length_le_semimoduleLength p

/-- Example 3.2(iii): `AddInftyNNRat` has finite length. -/
theorem hasFiniteLength_addInftyNNRat : HasFiniteLength NNRat AddInftyNNRat := by
  rw [hasFiniteLength_iff_ne_top, semimoduleLength_addInftyNNRat]
  exact ENat.natCast_ne_top 2

/-- Example 3.2(iii): `AddInftyNNRat` cannot be embedded into any additive group (and hence into
no module over any ring), because `∞` is additively absorptive. -/
theorem not_exists_injective_addMonoidHom_addInftyNNRat (G : Type w) [AddCommGroup G] :
    ¬ ∃ φ : AddInftyNNRat →+ G, Function.Injective φ := by
  rintro ⟨φ, hinj⟩
  have h1 : φ (ofNNRat 1 + infty) = φ (ofNNRat 0 + infty) := by
    rw [add_infty, add_infty]
  rw [map_add, map_add] at h1
  have h2 : φ (ofNNRat 1) = φ (ofNNRat 0) := add_right_cancel h1
  have h3 : ofNNRat 1 = ofNNRat 0 := hinj h2
  exact one_ne_zero (Option.some.inj (congrArg AddInftyNNRat.val h3))

end AddInftyNNRat

/-! ### Example 3.4 and Lemma 3.5 (`counterexample`): `ℚᵐᵃˣ` and `ℚᵐᵃˣ ⊕ ℚᵐᵃˣ` -/

/-- Every semifield `S` has length `ℓ(S) = 1` as a semimodule over itself
(Section 3, Example 3.4). -/
theorem semimoduleLength_self_of_semifield (S : Type u) [Semifield S] :
    semimoduleLength S S = 1 := by
  have hsub : ∀ H : Submodule S S, H = ⊥ ∨ H = ⊤ := by
    intro H
    by_cases h : H = ⊥
    · exact Or.inl h
    · right
      rw [eq_top_iff]
      have hne : ∃ a ∈ H, a ≠ (0 : S) := by
        by_contra hall
        push Not at hall
        apply h
        ext x
        exact ⟨fun hx ↦ hall x hx, fun hx ↦ by
          rw [Submodule.mem_bot] at hx; rw [hx]; exact H.zero_mem⟩
      rcases hne with ⟨a, haH, ha0⟩
      intro s _
      have hs := H.smul_mem (s * a⁻¹) haH
      simpa [smul_eq_mul, mul_assoc, inv_mul_cancel₀ ha0] using hs
  apply le_antisymm
  · rw [semimoduleLength_le_iff]
    intro p
    by_contra hlt
    have h2 : 2 ≤ p.length := by
      have : ¬ (p.length ≤ 1) := fun h ↦ hlt (Nat.cast_le.mpr h)
      omega
    have h01 : p ⟨0, by omega⟩ < p ⟨1, by omega⟩ := p.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have h12 : p ⟨1, by omega⟩ < p ⟨2, by omega⟩ := p.strictMono (Fin.mk_lt_mk.mpr (by omega))
    rcases hsub (p ⟨0, by omega⟩) with h0 | h0 <;>
      rcases hsub (p ⟨1, by omega⟩) with h1 | h1 <;>
      rcases hsub (p ⟨2, by omega⟩) with h2' | h2' <;>
      rw [h0, h1] at h01 <;> rw [h1, h2'] at h12
    all_goals
      first
      | exact lt_irrefl _ h01
      | exact lt_irrefl _ h12
      | exact not_lt_of_ge bot_le h01
      | exact not_lt_of_ge bot_le h12
  · have hlt : (⊥ : Submodule S S) < ⊤ := by
      refine lt_of_le_of_ne bot_le fun h ↦ ?_
      have h1 : (1 : S) ∈ (⊥ : Submodule S S) := by rw [h]; trivial
      rw [Submodule.mem_bot] at h1
      exact one_ne_zero h1
    let p : LTSeries (Submodule S S) :=
      { length := 1
        toFun := ![⊥, ⊤]
        step := fun i ↦ by fin_cases i; exact hlt }
    exact ltSeries_length_le_semimoduleLength p

/-- The max-times semifield `ℚᵐᵃˣ = (ℚ≥0, max, ·, 0, 1)` (Section 3, Example 3.4). -/
@[ext]
structure QMax where
  /-- Underlying non-negative rational number. -/
  val : NNRat
  deriving DecidableEq

namespace QMax

instance : Zero QMax := ⟨⟨0⟩⟩
instance : One QMax := ⟨⟨1⟩⟩
instance : Add QMax := ⟨fun a b ↦ ⟨max a.val b.val⟩⟩
instance : Mul QMax := ⟨fun a b ↦ ⟨a.val * b.val⟩⟩
instance : Inv QMax := ⟨fun a ↦ ⟨a.val⁻¹⟩⟩

@[simp] theorem zero_val : (0 : QMax).val = 0 := rfl
@[simp] theorem one_val : (1 : QMax).val = 1 := rfl
@[simp] theorem add_val (a b : QMax) : (a + b).val = max a.val b.val := rfl
@[simp] theorem mul_val (a b : QMax) : (a * b).val = a.val * b.val := rfl
@[simp] theorem inv_val (a : QMax) : (a⁻¹).val = a.val⁻¹ := rfl

instance : Nontrivial QMax :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg QMax.val h)⟩⟩

instance : CommSemiring QMax where
  add_assoc a b c := QMax.ext (max_assoc a.val b.val c.val)
  zero_add a := QMax.ext (max_eq_right (zero_le : (0 : NNRat) ≤ a.val))
  add_zero a := QMax.ext (max_eq_left (zero_le : (0 : NNRat) ≤ a.val))
  add_comm a b := QMax.ext (max_comm a.val b.val)
  nsmul := nsmulRec
  left_distrib a b c := QMax.ext (mul_max_of_nonneg b.val c.val (zero_le : (0 : NNRat) ≤ a.val))
  right_distrib a b c := QMax.ext (max_mul_of_nonneg a.val b.val (zero_le : (0 : NNRat) ≤ c.val))
  zero_mul a := QMax.ext (zero_mul a.val)
  mul_zero a := QMax.ext (mul_zero a.val)
  mul_assoc a b c := QMax.ext (mul_assoc a.val b.val c.val)
  one_mul a := QMax.ext (one_mul a.val)
  mul_one a := QMax.ext (mul_one a.val)
  mul_comm a b := QMax.ext (mul_comm a.val b.val)

instance : Semifield QMax where
  inv_zero := QMax.ext inv_zero
  mul_inv_cancel a ha := by
    apply QMax.ext
    have hva : a.val ≠ 0 := fun h ↦ ha (QMax.ext h)
    exact mul_inv_cancel₀ hva
  nnqsmul := _
  nnqsmul_def := fun _ _ ↦ rfl

/-- Example 3.4: `ℓ(ℚᵐᵃˣ) = 1`. -/
theorem semimoduleLength_qMax : semimoduleLength QMax QMax = 1 :=
  semimoduleLength_self_of_semifield QMax

/-- The invariant subsemimodule `{(a, b) ∈ ℚᵐᵃˣ × ℚᵐᵃˣ | a ≤ n · b}` bounding the slope ratio
in Lemma 3.5 (`counterexample`). -/
private def slopeSub (n : ℕ) : Submodule QMax (QMax × QMax) where
  carrier := {p | p.1.val ≤ (n : NNRat) * p.2.val}
  zero_mem' := by
    change (0 : NNRat) ≤ (n : NNRat) * 0
    simp
  add_mem' := by
    rintro ⟨a, b⟩ ⟨c, d⟩ hab hcd
    change max a.val c.val ≤ (n : NNRat) * max b.val d.val
    rw [mul_max_of_nonneg b.val d.val (zero_le : (0 : NNRat) ≤ (n : NNRat))]
    exact max_le_max hab hcd
  smul_mem' := by
    rintro s ⟨a, b⟩ hab
    change s.val * a.val ≤ (n : NNRat) * (s.val * b.val)
    rw [← mul_assoc, mul_comm (n : NNRat) s.val, mul_assoc]
    exact mul_le_mul_of_nonneg_left hab (zero_le : (0 : NNRat) ≤ s.val)

private theorem mem_slopeSub {n : ℕ} {p : QMax × QMax} :
    p ∈ slopeSub n ↔ p.1.val ≤ (n : NNRat) * p.2.val :=
  Iff.rfl

/-- Lemma 3.5 (`counterexample`): The `ℚᵐᵃˣ`-semimodule `ℚᵐᵃˣ ⊕ ℚᵐᵃˣ` has infinite length
`ℓ(ℚᵐᵃˣ ⊕ ℚᵐᵃˣ) = ∞`. -/
theorem semimoduleLength_qMax_prod_eq_top :
    semimoduleLength QMax (QMax × QMax) = ⊤ := by
  refine semimoduleLength_eq_top_of_forall_natCast_le fun m ↦ ?_
  let u : ℕ → QMax × QMax := fun i ↦ (⟨(i : NNRat)⟩, 1)
  let M : ℕ → Submodule QMax (QMax × QMax) :=
    fun i ↦ Submodule.span QMax {x | ∃ j ≤ i, x = u j}
  have hM_le_slope : ∀ i, M i ≤ slopeSub i := by
    intro i
    rw [Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    rw [SetLike.mem_coe, mem_slopeSub]
    simp only [u, one_val, mul_one]
    exact Nat.cast_le.mpr hj
  have hstrict : StrictMono M := by
    refine strictMono_nat_of_lt_succ fun i ↦ ?_
    have hle : M i ≤ M (i + 1) :=
      Submodule.span_mono fun x ⟨j, hj, hx⟩ ↦ ⟨j, Nat.le_succ_of_le hj, hx⟩
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hmem : u (i + 1) ∈ M i := by
      rw [heq]
      exact Submodule.subset_span ⟨i + 1, le_rfl, rfl⟩
    have hslope := mem_slopeSub.mp (hM_le_slope i hmem)
    simp only [u, one_val, mul_one] at hslope
    have hnat : i + 1 ≤ i := Nat.cast_le.mp hslope
    omega
  let p : LTSeries (Submodule QMax (QMax × QMax)) :=
    { length := m
      toFun := fun i ↦ M i.val
      step := fun i ↦ hstrict i.castSucc_lt_succ }
  exact ltSeries_length_le_semimoduleLength p

end QMax

/-! ### Theorem 3.6 (`artinrings`): Length over rings -/

section ArtinianRings

variable {S : Type u} [CommRing S]

/-- Theorem 3.6(i) (`artinrings`): If `N ≤ M` are `S`-modules over a ring `S` such that `N` and
`M / N` have finite length, then `M` has finite length and `ℓ(M) = ℓ(N) + ℓ(M / N)`. -/
theorem semimoduleLength_eq_add_quotient {M : Type v} [AddCommGroup M] [Module S M]
    (N : Submodule S M) (hN : HasFiniteLength S N) (hQ : HasFiniteLength S (M ⧸ N)) :
    HasFiniteLength S M ∧
      semimoduleLength S M = semimoduleLength S N + semimoduleLength S (M ⧸ N) := by
  have hexact : Function.Exact N.subtype N.mkQ := by
    rw [LinearMap.exact_iff, Submodule.ker_mkQ, Submodule.range_subtype]
  have heq : semimoduleLength S M = semimoduleLength S N + semimoduleLength S (M ⧸ N) := by
    rw [semimoduleLength_eq_moduleLength, semimoduleLength_eq_moduleLength,
      semimoduleLength_eq_moduleLength]
    exact Module.length_eq_add_of_exact N.subtype N.mkQ N.injective_subtype N.mkQ_surjective
      hexact
  refine ⟨?_, heq⟩
  rw [hasFiniteLength_iff_ne_top, heq]
  exact WithTop.add_ne_top.mpr ⟨hN.ne_top, hQ.ne_top⟩

/-- Theorem 3.6(ii) (`artinrings`): For any `S`-modules `M` and `N` over a ring `S`,
`ℓ(M ⊕ N) = ℓ(M) + ℓ(N)` (generalizing the finite-length statement to `ℕ∞`). -/
theorem semimoduleLength_prod_ring {M : Type v} {N : Type w}
    [AddCommGroup M] [AddCommGroup N] [Module S M] [Module S N] :
    semimoduleLength S (M × N) = semimoduleLength S M + semimoduleLength S N := by
  rw [semimoduleLength_eq_moduleLength, semimoduleLength_eq_moduleLength,
    semimoduleLength_eq_moduleLength]
  exact Module.length_prod S M N

/-- Theorem 3.6(ii) (`artinrings`, finite-length closure): If `M` and `N` are finite-length modules
over a ring `S`, then `M ⊕ N` has finite length with `ℓ(M ⊕ N) = ℓ(M) + ℓ(N)`. -/
theorem hasFiniteLength_prod_ring {M : Type v} {N : Type w}
    [AddCommGroup M] [AddCommGroup N] [Module S M] [Module S N]
    (hM : HasFiniteLength S M) (hN : HasFiniteLength S N) :
    HasFiniteLength S (M × N) ∧
      semimoduleLength S (M × N) = semimoduleLength S M + semimoduleLength S N := by
  have heq := semimoduleLength_prod_ring (S := S) (M := M) (N := N)
  refine ⟨?_, heq⟩
  rw [hasFiniteLength_iff_ne_top, heq]
  exact WithTop.add_ne_top.mpr ⟨hM.ne_top, hN.ne_top⟩

/-- Theorem 3.6(iii) (`artinrings`): Over a ring `S`, every module `M` generated by `n` elements
has length at most `n · ℓ(S)` (and finite length whenever `S` has finite length). -/
theorem semimoduleLength_le_mul_of_fin_gen {M : Type v} [AddCommGroup M] [Module S M]
    {n : ℕ} (g : Fin n → M) (hg : Submodule.span S (Set.range g) = ⊤) :
    semimoduleLength S M ≤ (n : ℕ∞) * semimoduleLength S S := by
  let φ : (Fin n → S) →ₗ[S] M := Fintype.linearCombination S g
  have hsurj : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hg, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨Pi.single i 1, by simp [φ, Fintype.linearCombination_apply_single]⟩
  calc
    semimoduleLength S M ≤ semimoduleLength S (Fin n → S) :=
      semimoduleLength_le_of_surjective φ hsurj
    _ = Module.length S (Fin n → S) := semimoduleLength_eq_moduleLength
    _ = ∑ _i : Fin n, Module.length S S := Module.length_pi_of_fintype S (fun _ ↦ S)
    _ = (n : ℕ∞) * semimoduleLength S S := by
      simp [semimoduleLength_eq_moduleLength]

/-- For a commutative ring `S`, being an Artinian semiring (Definition 3.7) coincides with the
classical DCC notion `IsArtinianRing S` (Section 3). -/
theorem isArtinianSemiring_iff_isArtinianRing :
    IsArtinianSemiring S ↔ IsArtinianRing S := by
  constructor
  · intro hS
    have hfin : HasFiniteLength S S := hS.hasFiniteLength_of_finite inferInstance
    rw [hasFiniteLength_iff_isFiniteLength] at hfin
    exact (isArtinianRing_iff_isFiniteLength (R := S)).mpr hfin
  · intro hArt
    have hfl : IsFiniteLength S S := (isArtinianRing_iff_isFiniteLength (R := S)).mp hArt
    have hS : HasFiniteLength S S := hasFiniteLength_iff_isFiniteLength.mpr hfl
    rw [isArtinianSemiring_iff_fin_free]
    intro n
    have hlen : semimoduleLength S (Fin n → S) = (n : ℕ∞) * semimoduleLength S S := by
      rw [semimoduleLength_eq_moduleLength, Module.length_pi_of_fintype S (fun _ ↦ S)]
      simp [semimoduleLength_eq_moduleLength]
    rw [hasFiniteLength_iff_ne_top, hlen, ← hS.natCast_toNat, ← Nat.cast_mul]
    exact ENat.natCast_ne_top _

/-- Every field is an Artinian semiring (Section 3). -/
theorem isArtinianSemiring_of_field (K : Type u) [Field K] : IsArtinianSemiring K :=
  isArtinianSemiring_iff_isArtinianRing.mpr inferInstance

/-- Section 1 motivating example: the ring `ℚ[x]/(x^2)` (realized as `DualNumber ℚ`) is an
infinite Artinian semiring with zero divisors (`eps * eps = 0`, `eps ≠ 0`) that is neither a field
nor zero-sum free. -/
theorem isArtinianSemiring_dualNumber_rat : IsArtinianSemiring (DualNumber ℚ) := by
  rw [isArtinianSemiring_iff_isArtinianRing, isArtinianRing_iff_isFiniteLength,
    ← hasFiniteLength_iff_isFiniteLength, hasFiniteLength_iff_ne_top]
  have hq : Module.Finite ℚ (DualNumber ℚ) := Module.Finite.of_basis (TauCeti.dualNumberBasis ℚ)
  have hle : Module.length (DualNumber ℚ) (DualNumber ℚ) ≤ Module.length ℚ (DualNumber ℚ) := by
    have h := Submodule.length_le_length_restrictScalars (R := DualNumber ℚ) (M := DualNumber ℚ)
      ℚ (⊤ : Submodule (DualNumber ℚ) (DualNumber ℚ))
    have e1 : ((⊤ : Submodule (DualNumber ℚ) (DualNumber ℚ)) : Type) ≃ₗ[DualNumber ℚ]
        DualNumber ℚ := Submodule.topEquiv
    have e2 : ((⊤ : Submodule (DualNumber ℚ) (DualNumber ℚ)).restrictScalars ℚ : Type) ≃ₗ[ℚ]
        DualNumber ℚ := Submodule.topEquiv
    rwa [LinearEquiv.length_eq e1, LinearEquiv.length_eq e2] at h
  rw [semimoduleLength_eq_moduleLength]
  have htop : Module.length ℚ (DualNumber ℚ) ≠ ⊤ := by
    rw [Module.length_eq_finrank]
    exact ENat.natCast_ne_top _
  exact ne_top_of_le_ne_top htop hle

end ArtinianRings

/-! ### Theorem 3.8 (`inj=surj`): Injective iff surjective endomorphisms -/

section InjIffSurj

/-- Sufficiency direction of Theorem 3.8 (`inj=surj`): over any semiring `S`, an injective
endomorphism of a finite-length semimodule `M` is surjective (does not require `S` to be
Artinian). -/
theorem surjective_of_injective_of_hasFiniteLength {S : Type u} {M : Type v}
    [Semiring S] [AddCommMonoid M] [Module S M]
    (hM : HasFiniteLength S M) {α : Module.End S M} (hinj : Function.Injective α) :
    Function.Surjective α := by
  by_contra hnsurj
  have hex : ∃ u : M, u ∉ LinearMap.range α := by
    by_contra hall
    push Not at hall
    exact hnsurj fun y ↦ hall y
  rcases hex with ⟨u, hu⟩
  have hstep : ∀ j : ℕ, ∀ x : M, x ∉ LinearMap.range (α ^ j) →
      α x ∉ LinearMap.range (α ^ (j + 1)) := by
    intro j x hx hmem
    rcases hmem with ⟨v, hv⟩
    rw [pow_succ', mul_apply_eq_comp] at hv
    exact hx ⟨v, hinj hv⟩
  have hpow_notMem : ∀ j : ℕ, (α ^ j) u ∉ LinearMap.range (α ^ (j + 1)) := by
    intro j
    induction j with
    | zero => simpa using hu
    | succ j ih =>
      have hsucc : (α ^ (j + 1)) u = α ((α ^ j) u) := by
        rw [pow_succ', mul_apply_eq_comp]
      rw [hsucc]
      exact hstep (j + 1) ((α ^ j) u) ih
  have hstrict : StrictAnti (fun j : ℕ ↦ LinearMap.range (α ^ j)) := by
    refine strictAnti_nat_of_succ_lt fun j ↦ ?_
    have hle : LinearMap.range (α ^ (j + 1)) ≤ LinearMap.range (α ^ j) := by
      rintro _ ⟨v, rfl⟩
      rw [pow_succ, mul_apply_eq_comp]
      exact ⟨α v, rfl⟩
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hmem : (α ^ j) u ∈ LinearMap.range (α ^ (j + 1)) := by
      rw [heq]
      exact ⟨u, rfl⟩
    exact hpow_notMem j hmem
  let n := (semimoduleLength S M).toNat
  let p : LTSeries (Submodule S M) :=
    { length := n + 1
      toFun := fun i ↦ LinearMap.range (α ^ (n + 1 - i.val))
      step := fun i ↦ by
        apply hstrict
        simp only [Fin.val_castSucc, Fin.val_succ]
        omega }
  have hlen := ltSeries_length_le_semimoduleLength p
  rw [← hM.natCast_toNat] at hlen
  have hnat : n + 1 ≤ n := Nat.cast_le.mp hlen
  omega

/-- The kernel pair subsemimodule `Ker φ = {(u, v) ∈ M × M | φ u = φ v}` used in Theorem 3.8. -/
private def kerPair {S : Type u} {M : Type v} [Semiring S] [AddCommMonoid M] [Module S M]
    (φ : Module.End S M) : Submodule S (M × M) where
  carrier := {p | φ p.1 = φ p.2}
  zero_mem' := by simp
  add_mem' := by
    rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h₁ h₂
    change φ (u₁ + u₂) = φ (v₁ + v₂)
    rw [map_add, map_add, h₁, h₂]
  smul_mem' := by
    rintro r ⟨u, v⟩ h
    change φ (r • u) = φ (r • v)
    rw [map_smul, map_smul, h]

/-- Necessity direction of Theorem 3.8 (`inj=surj`): over an Artinian semiring `S`, a surjective
endomorphism of a finite-length semimodule `M` is injective. -/
theorem injective_of_surjective_of_isArtinianSemiring {S : Type u} {M : Type v}
    [CommSemiring S] [AddCommMonoid M] [Module S M]
    (hS : IsArtinianSemiring S) (hM : HasFiniteLength S M)
    {α : Module.End S M} (hsurj : Function.Surjective α) :
    Function.Injective α := by
  have hfinM : Module.Finite S M := hM.module_finite
  have hfinMM : Module.Finite S (M × M) := inferInstance
  have hMM : HasFiniteLength S (M × M) := hS.hasFiniteLength_of_finite hfinMM
  let c : Fin ((semimoduleLength S (M × M)).toNat + 2) → Submodule S (M × M) :=
    fun i ↦ kerPair (α ^ i.val)
  have hc : Monotone c := by
    refine Fin.monotone_iff_le_succ.mpr fun i ↦ ?_
    rintro ⟨u, v⟩ huv
    have huv' : (α ^ i.val) u = (α ^ i.val) v := huv
    change (α ^ (i.val + 1)) u = (α ^ (i.val + 1)) v
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, huv']
  obtain ⟨i, hi⟩ := hMM.exists_eq_succ_of_mono c hc
  have hpow_surj : Function.Surjective (α ^ i.val) := by
    induction i.val with
    | zero =>
      intro m
      exact ⟨m, by simp⟩
    | succ k ih =>
      intro m
      obtain ⟨y, hy⟩ := hsurj m
      obtain ⟨x, hx⟩ := ih y
      refine ⟨x, ?_⟩
      rw [pow_succ', mul_apply_eq_comp, hx, hy]
  intro u v huv
  obtain ⟨x, rfl⟩ := hpow_surj u
  obtain ⟨y, rfl⟩ := hpow_surj v
  have hmem : (x, y) ∈ c i.succ := by
    change (α ^ (i.val + 1)) x = (α ^ (i.val + 1)) y
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, huv]
  rw [← hi] at hmem
  exact hmem

/-- Theorem 3.8 (`inj=surj`): Suppose that `S` is an Artinian semiring, `M` is a finite-length
`S`-semimodule, and `α ∈ End(M)`. Then `α` is surjective if and only if `α` is injective. -/
theorem surjective_iff_injective_of_isArtinianSemiring {S : Type u} {M : Type v}
    [CommSemiring S] [AddCommMonoid M] [Module S M]
    (hS : IsArtinianSemiring S) (hM : HasFiniteLength S M)
    (α : Module.End S M) :
    Function.Surjective α ↔ Function.Injective α :=
  ⟨injective_of_surjective_of_isArtinianSemiring hS hM,
    surjective_of_injective_of_hasFiniteLength hM⟩

end InjIffSurj

end Papers.arxiv_2309_02758

end
