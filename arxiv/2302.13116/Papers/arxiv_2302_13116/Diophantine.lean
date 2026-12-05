module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Göller, Nathan Grosshans, "The
   $\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages", arXiv:2302.13116,
   https://arxiv.org/abs/2302.13116, DOI: https://doi.org/10.46298/lmcs-22(3:5)2026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13116.Defs
public import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Order.PiLex
import Mathlib.Data.DFinsupp.WellFounded
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import TauCeti.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Semilinear Presentations, Collinearity, and Effective Linear Diophantine Solvability

This module provides the constructive semilinear-set and linear-Diophantine infrastructure used in
Sections 5.3 and 6 of *"The $\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages"*
(Göller & Grosshans, `arXiv:2302.13116`):

## Main definitions

* `decideNatLinearSystem`: constructive decision procedure (with explicit $\mathbb{N}$-solution
  witness) for linear Diophantine systems $A x = c$ over $\mathbb{N}$ via Cramer's rule and
  minimal-solution bounds
* `decideSemilinearInterWitness`: effective witness/emptiness test for finite intersections of
  semilinear presentations
* `Vec2Collinear`, `decideCollinear2`: effective collinearity check and non-collinear witness
  finder for 2-dimensional semilinear presentations
* `decideExistsNeq2`: effective test for whether a 2-dimensional semilinear presentation contains
  a pair $(x_1, x_2)$ with $x_1 \neq x_2$

## Main results

* `LinearRep.isLinearSet_mathlib`, `SemilinearRep.isSemilinearSet_mathlib`,
  `SemilinearRep.ultimately_periodic_one`: bridge to Mathlib's `IsSemilinearSet` and ultimate
  periodicity in dimension $1$
* `decideNatLinearSystem_spec`, `decideSemilinearInterWitness_spec`: soundness and completeness
  of linear Diophantine and semilinear-intersection witnesses
* `semilinearRep_collinear_iff`, `decideCollinear2_spec`: Lemma `lemma collinear`
* `decideExistsNeq2_iff`: soundness and completeness of `decideExistsNeq2`
-/

public section

namespace Papers.arxiv_2302_13116

open scoped Matrix

/-! ### Bridge between `LinearRep`/`SemilinearRep` and Mathlib's `IsSemilinearSet` -/

/-- Express `linearComb ps cs` as a `Fin`-indexed sum. -/
theorem linearComb_eq_sum {d : ℕ} (ps : List (Fin d → ℕ)) (cs : List ℕ)
    (hlen : cs.length = ps.length) :
    linearComb ps cs = fun j => ∑ i : Fin ps.length, cs[i.val]'(by omega) * ps[i.val] j := by
  induction ps generalizing cs with
  | nil =>
    cases cs with
    | nil => ext j; simp
    | cons _ _ => simp at hlen
  | cons p ps ih =>
    cases cs with
    | nil => simp at hlen
    | cons c cs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      ext j
      simp only [linearComb_cons]
      rw [ih cs hlen]
      dsimp only
      have hsum := Fin.sum_univ_succ
        (f := fun i : Fin (ps.length + 1) =>
          (c :: cs)[i.val]'(by rw [List.length_cons, hlen]; exact i.isLt) * (p :: ps)[i.val] j)
      simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
        List.getElem_cons_succ] at hsum
      exact hsum.symm

/-- Helper: `linearComb` is additive in the coefficient list. -/
theorem linearComb_add {d : ℕ} :
    ∀ (ps : List (Fin d → ℕ)) (cs₁ cs₂ : List ℕ),
      cs₁.length = ps.length → cs₂.length = ps.length →
      linearComb ps (List.zipWith (· + ·) cs₁ cs₂) =
        fun j => linearComb ps cs₁ j + linearComb ps cs₂ j
  | [], [], [], _, _ => by ext j; simp [linearComb]
  | p :: ps, c₁ :: cs₁, c₂ :: cs₂, h1, h2 => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2
    ext j
    simp only [List.zipWith_cons_cons, linearComb, linearComb_add ps cs₁ cs₂ h1 h2]
    ring

/-- Every `LinearRep.toSet` is a linear set in the sense of Mathlib's Presburger library. -/
theorem LinearRep.isLinearSet_mathlib {d : ℕ} (L : LinearRep d) :
    _root_.IsLinearSet L.toSet := by
  rw [isLinearSet_iff_exists_fin_addMonoidHom]
  let f : (Fin L.periods.length → ℕ) →+ (Fin d → ℕ) := {
    toFun := fun c j => ∑ i : Fin L.periods.length, c i * L.periods[i.val] j
    map_zero' := by ext j; simp
    map_add' := fun c₁ c₂ => by
      ext j; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  }
  refine ⟨L.base, L.periods.length, f, ?_⟩
  ext v
  simp only [mem_linearRep_toSet, Set.mem_vadd_set, Set.mem_range, vadd_eq_add]
  constructor
  · rintro ⟨cs, hlen, rfl⟩
    refine ⟨f (fun i => cs[i.val]'(by omega)), ⟨fun i => cs[i.val]'(by omega), rfl⟩, ?_⟩
    ext j
    simp only [Pi.add_apply, f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [linearComb_eq_sum L.periods cs hlen]
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    refine ⟨List.ofFn c, by simp, ?_⟩
    ext j
    rw [linearComb_eq_sum L.periods (List.ofFn c) (by simp)]
    simp [f]

/-- Every `SemilinearRep.toSet` is a semilinear set in the sense of Mathlib's Presburger library. -/
theorem SemilinearRep.isSemilinearSet_mathlib {d : ℕ} (S : SemilinearRep d) :
    _root_.IsSemilinearSet S.toSet := by
  induction S with
  | nil =>
    have h : SemilinearRep.toSet ([] : SemilinearRep d) = ∅ := by
      ext v; simp [mem_semilinearRep_toSet]
    rw [h]; exact _root_.IsSemilinearSet.empty
  | cons L rest ih =>
    have h : SemilinearRep.toSet (L :: rest) = L.toSet ∪ SemilinearRep.toSet rest := by
      ext v; simp [mem_semilinearRep_toSet]
    rw [h]
    exact L.isLinearSet_mathlib.isSemilinearSet.union ih

/-- A 1-dimensional semilinear set is ultimately periodic (via Mathlib's Presburger library). -/
theorem SemilinearRep.ultimately_periodic_one (S : SemilinearRep 1) :
    ∃ k : ℕ, ∃ p > 0, ∀ x ≥ k,
      ((fun _ : Fin 1 => x) ∈ S.toSet ↔ (fun _ : Fin 1 => x + p) ∈ S.toSet) := by
  let eval0 : (Fin 1 → ℕ) →+ ℕ := {
    toFun := fun v => v 0
    map_zero' := rfl
    map_add' := fun _ _ => rfl
  }
  have hsl : _root_.IsSemilinearSet (eval0 '' S.toSet) :=
    S.isSemilinearSet_mathlib.image eval0
  obtain ⟨k, p, hp, hper⟩ := Nat.isSemilinearSet_iff_ultimately_periodic.mp hsl
  refine ⟨k, p, hp, fun x hx => ?_⟩
  have hmem : ∀ n : ℕ, n ∈ eval0 '' S.toSet ↔ (fun _ : Fin 1 => n) ∈ S.toSet := by
    intro n
    constructor
    · rintro ⟨v, hv, rfl⟩
      convert hv using 1
      ext i; fin_cases i; rfl
    · intro hn; exact ⟨fun _ => n, hn, rfl⟩
  rw [← hmem x, ← hmem (x + p)]
  exact hper x hx

/-! ### Lemma `lemma collinear` and effective collinearity check in $\mathbb{N}^2$ -/

/-- Two vectors in $\mathbb{N}^2$ are collinear (proportional by a positive rational when both are
in $\mathbb{N}_{>0}^2$) iff their cross product vanishes. -/
@[expose] def Vec2Collinear (u v : Fin 2 → ℕ) : Prop :=
  u 0 * v 1 = v 0 * u 1

instance instDecidableRelVec2Collinear : DecidableRel Vec2Collinear :=
  fun u v => inferInstanceAs (Decidable (u 0 * v 1 = v 0 * u 1))

/-- For nonzero vectors in $\mathbb{N}^2$, `Vec2Collinear u v` holds iff there exists
$\alpha \in \mathbb{Q}_{>0}$ with $v = \alpha u$. -/
theorem vec2Collinear_iff_exists_rat_pos {u v : Fin 2 → ℕ}
    (hu : u 0 ≠ 0 ∨ u 1 ≠ 0) (hv : v 0 ≠ 0 ∨ v 1 ≠ 0) :
    Vec2Collinear u v ↔
      ∃ α : ℚ, 0 < α ∧ (v 0 : ℚ) = α * u 0 ∧ (v 1 : ℚ) = α * u 1 := by
  constructor
  · intro hcol
    have hq : (u 0 : ℚ) * v 1 = (v 0 : ℚ) * u 1 := by exact_mod_cast hcol
    by_cases hu0 : u 0 = 0
    · have hu1 : u 1 ≠ 0 := hu.resolve_left (not_not.mpr hu0)
      have hv0 : v 0 = 0 := by
        unfold Vec2Collinear at hcol
        rw [hu0] at hcol; simp only [zero_mul] at hcol
        exact (Nat.mul_eq_zero.mp hcol.symm).resolve_right hu1
      have hv1 : v 1 ≠ 0 := hv.resolve_left (not_not.mpr hv0)
      refine ⟨(v 1 : ℚ) / u 1, div_pos (by positivity) (by positivity), ?_, ?_⟩
      · simp [hu0, hv0]
      · have hu1q : (u 1 : ℚ) ≠ 0 := by positivity
        field_simp [hu1q]
    · have hu0q : (u 0 : ℚ) ≠ 0 := by positivity
      have hv0 : v 0 ≠ 0 := by
        intro hv0_eq
        unfold Vec2Collinear at hcol
        rw [hv0_eq] at hcol; simp only [zero_mul] at hcol
        have hv1 : v 1 = 0 := (Nat.mul_eq_zero.mp hcol).resolve_left hu0
        exact hv.elim (fun h => h hv0_eq) (fun h => h hv1)
      refine ⟨(v 0 : ℚ) / u 0, div_pos (by positivity) (by positivity), ?_, ?_⟩
      · field_simp [hu0q]
      · field_simp [hu0q]; linarith
  · rintro ⟨α, _, h0, h1⟩
    have hq : (u 0 : ℚ) * v 1 = (v 0 : ℚ) * u 1 := by rw [h0, h1]; ring
    exact_mod_cast hq

/-- Helper: base vector of `L` lies in `L.toSet`. -/
theorem LinearRep.base_mem {d : ℕ} (L : LinearRep d) : L.base ∈ L.toSet := by
  refine ⟨List.replicate L.periods.length 0, by simp, ?_⟩
  ext j
  rw [linearComb_eq_sum L.periods _ (by simp)]
  simp

/-- Helper: `L.base + p` lies in `L.toSet` for any period `p ∈ L.periods`. -/
theorem LinearRep.base_add_period_mem {d : ℕ} (L : LinearRep d) {p : Fin d → ℕ}
    (hp : p ∈ L.periods) : (fun j => L.base j + p j) ∈ L.toSet := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
  refine ⟨List.ofFn (fun i : Fin L.periods.length => if i.val = k then 1 else 0), by simp, ?_⟩
  ext j
  rw [linearComb_eq_sum L.periods _ (by simp)]
  simp only [List.getElem_ofFn, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro b _ hne
    have hne' : b.val ≠ k := fun h => hne (Fin.ext h)
    simp [hne']
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Lemma `lemma collinear`: for a non-empty 2-dimensional semilinear presentation `S` whose
denoted set lies in $\mathbb{N}_{>0}^2$ and whose base and period vectors are all nonzero, all
elements of `S.toSet` have the same slope iff all base and period vectors are pairwise collinear. -/
theorem semilinearRep_collinear_iff (S : SemilinearRep 2) (hne : S ≠ [])
    (hpos : ∀ v ∈ S.toSet, 0 < v 0 ∧ 0 < v 1)
    (hnz : ∀ L ∈ S, ∀ u ∈ L.base :: L.periods, u 0 ≠ 0 ∨ u 1 ≠ 0) :
    (∀ v₁ ∈ S.toSet, ∀ v₂ ∈ S.toSet, (v₁ 0 : ℚ) / (v₁ 1 : ℚ) = (v₂ 0 : ℚ) / (v₂ 1 : ℚ)) ↔
      ∀ L₁ ∈ S, ∀ L₂ ∈ S, ∀ u ∈ L₁.base :: L₁.periods, ∀ v ∈ L₂.base :: L₂.periods,
        ∃ α : ℚ, 0 < α ∧ (v 0 : ℚ) = α * u 0 ∧ (v 1 : ℚ) = α * u 1 := by
  have hcol_div : ∀ v₁ ∈ S.toSet, ∀ v₂ ∈ S.toSet,
      ((v₁ 0 : ℚ) / (v₁ 1 : ℚ) = (v₂ 0 : ℚ) / (v₂ 1 : ℚ)) ↔ Vec2Collinear v₁ v₂ := by
    intro v₁ h1 v₂ h2
    have h1p : (v₁ 1 : ℚ) ≠ 0 := by have := (hpos v₁ h1).2; positivity
    have h2p : (v₂ 1 : ℚ) ≠ 0 := by have := (hpos v₂ h2).2; positivity
    rw [div_eq_div_iff h1p h2p]
    constructor
    · intro h; exact_mod_cast h
    · intro h; exact_mod_cast h
  constructor
  · intro hslope L₁ hL₁ L₂ hL₂ u hu v hv
    rw [← vec2Collinear_iff_exists_rat_pos (hnz L₁ hL₁ u hu) (hnz L₂ hL₂ v hv)]
    -- First show every `u ∈ L.base :: L.periods` is collinear with `L.base` and all bases agree!
    have hbase_col : ∀ L ∈ S, ∀ w ∈ L.base :: L.periods, Vec2Collinear L.base w := by
      intro L hL w hw
      rcases List.mem_cons.mp hw with rfl | hper
      · simp [Vec2Collinear]
      · have hb_mem : L.base ∈ S.toSet := ⟨L, hL, L.base_mem⟩
        have hbp_mem : (fun j => L.base j + w j) ∈ S.toSet := ⟨L, hL, L.base_add_period_mem hper⟩
        have h := (hcol_div _ hb_mem _ hbp_mem).mp (hslope _ hb_mem _ hbp_mem)
        unfold Vec2Collinear at h ⊢
        linarith
    have hb12 : Vec2Collinear L₁.base L₂.base :=
      (hcol_div _ ⟨L₁, hL₁, L₁.base_mem⟩ _ ⟨L₂, hL₂, L₂.base_mem⟩).mp
        (hslope _ ⟨L₁, hL₁, L₁.base_mem⟩ _ ⟨L₂, hL₂, L₂.base_mem⟩)
    have h1 := hbase_col L₁ hL₁ u hu
    have h2 := hbase_col L₂ hL₂ v hv
    have hb1_pos := hpos L₁.base ⟨L₁, hL₁, L₁.base_mem⟩
    have hb2_pos := hpos L₂.base ⟨L₂, hL₂, L₂.base_mem⟩
    unfold Vec2Collinear at hb12 h1 h2 ⊢
    -- Multiply by `L₁.base 0 * L₂.base 0 > 0`!
    have hmul : (L₁.base 0 * L₂.base 0) * (u 0 * v 1) = (L₁.base 0 * L₂.base 0) * (v 0 * u 1) := by
      have h1' : (L₁.base 0 : ℤ) * u 1 = u 0 * L₁.base 1 := by exact_mod_cast h1
      have h2' : (L₂.base 0 : ℤ) * v 1 = v 0 * L₂.base 1 := by exact_mod_cast h2
      have h3' : (L₁.base 0 : ℤ) * L₂.base 1 = L₂.base 0 * L₁.base 1 := by exact_mod_cast hb12
      have hz : ((L₁.base 0 * L₂.base 0) * (u 0 * v 1) : ℤ) =
          (L₁.base 0 * L₂.base 0) * (v 0 * u 1) := by
        calc ((L₁.base 0 * L₂.base 0) * (u 0 * v 1) : ℤ)
            = L₁.base 0 * u 0 * (L₂.base 0 * v 1) := by ring
          _ = L₁.base 0 * u 0 * (v 0 * L₂.base 1) := by rw [h2']
          _ = u 0 * v 0 * (L₁.base 0 * L₂.base 1) := by ring
          _ = u 0 * v 0 * (L₂.base 0 * L₁.base 1) := by rw [h3']
          _ = L₂.base 0 * v 0 * (u 0 * L₁.base 1) := by ring
          _ = L₂.base 0 * v 0 * (L₁.base 0 * u 1) := by rw [← h1']
          _ = (L₁.base 0 * L₂.base 0) * (v 0 * u 1) := by ring
      exact_mod_cast hz
    exact Nat.mul_left_cancel (Nat.mul_pos hb1_pos.1 hb2_pos.1) hmul
  · intro hall v₁ hv₁ v₂ hv₂
    rw [hcol_div v₁ hv₁ v₂ hv₂]
    obtain ⟨L₁, hL₁, cs₁, hlen₁, rfl⟩ := hv₁
    obtain ⟨L₂, hL₂, cs₂, hlen₂, rfl⟩ := hv₂
    cases S with
    | nil => exact absurd rfl hne
    | cons L₀ rest =>
      have hL₀ : L₀ ∈ L₀ :: rest := List.mem_cons_self
      have hcol_L₀ : ∀ (L : LinearRep 2), L ∈ L₀ :: rest →
          ∀ cs, cs.length = L.periods.length →
          Vec2Collinear L₀.base (fun j => L.base j + linearComb L.periods cs j) := by
        intro L hL cs hlen
        have hb : Vec2Collinear L₀.base L.base :=
          (vec2Collinear_iff_exists_rat_pos (hnz L₀ hL₀ L₀.base List.mem_cons_self)
            (hnz L hL L.base List.mem_cons_self)).mpr
            (hall L₀ hL₀ L hL L₀.base List.mem_cons_self L.base List.mem_cons_self)
        have hlc : Vec2Collinear L₀.base (linearComb L.periods cs) := by
          have hps : ∀ p ∈ L.periods, Vec2Collinear L₀.base p := fun p hp =>
            (vec2Collinear_iff_exists_rat_pos (hnz L₀ hL₀ L₀.base List.mem_cons_self)
              (hnz L hL p (List.mem_cons_of_mem _ hp))).mpr
              (hall L₀ hL₀ L hL L₀.base List.mem_cons_self p (List.mem_cons_of_mem _ hp))
          rw [linearComb_eq_sum L.periods cs hlen]
          unfold Vec2Collinear
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hp := hps L.periods[i.val] (List.getElem_mem i.isLt)
          unfold Vec2Collinear at hp
          calc L₀.base 0 * (cs[i.val]'(by omega) * L.periods[i.val] 1)
              = cs[i.val]'(by omega) * (L₀.base 0 * L.periods[i.val] 1) := by ring
            _ = cs[i.val]'(by omega) * (L.periods[i.val] 0 * L₀.base 1) := by rw [hp]
            _ = cs[i.val]'(by omega) * L.periods[i.val] 0 * L₀.base 1 := by ring
        unfold Vec2Collinear at hb hlc ⊢
        linarith
      have h1 := hcol_L₀ L₁ hL₁ cs₁ hlen₁
      have h2 := hcol_L₀ L₂ hL₂ cs₂ hlen₂
      have hb0_pos := hpos L₀.base ⟨L₀, hL₀, L₀.base_mem⟩
      unfold Vec2Collinear at h1 h2 ⊢
      have hmul : L₀.base 0 * ((L₁.base 0 + linearComb L₁.periods cs₁ 0) *
          (L₂.base 1 + linearComb L₂.periods cs₂ 1)) =
          L₀.base 0 * ((L₂.base 0 + linearComb L₂.periods cs₂ 0) *
          (L₁.base 1 + linearComb L₁.periods cs₁ 1)) := by
        have h1' : (L₀.base 0 : ℤ) * (L₁.base 1 + linearComb L₁.periods cs₁ 1) =
            (L₁.base 0 + linearComb L₁.periods cs₁ 0) * L₀.base 1 := by exact_mod_cast h1
        have h2' : (L₀.base 0 : ℤ) * (L₂.base 1 + linearComb L₂.periods cs₂ 1) =
            (L₂.base 0 + linearComb L₂.periods cs₂ 0) * L₀.base 1 := by exact_mod_cast h2
        have hz : (L₀.base 0 : ℤ) * ((L₁.base 0 + linearComb L₁.periods cs₁ 0) *
            (L₂.base 1 + linearComb L₂.periods cs₂ 1)) =
            L₀.base 0 * ((L₂.base 0 + linearComb L₂.periods cs₂ 0) *
            (L₁.base 1 + linearComb L₁.periods cs₁ 1)) := by
          calc (L₀.base 0 : ℤ) * ((L₁.base 0 + linearComb L₁.periods cs₁ 0) *
                (L₂.base 1 + linearComb L₂.periods cs₂ 1))
              = (L₁.base 0 + linearComb L₁.periods cs₁ 0) *
                (L₀.base 0 * (L₂.base 1 + linearComb L₂.periods cs₂ 1)) := by ring
            _ = (L₁.base 0 + linearComb L₁.periods cs₁ 0) *
                ((L₂.base 0 + linearComb L₂.periods cs₂ 0) * L₀.base 1) := by rw [h2']
            _ = (L₂.base 0 + linearComb L₂.periods cs₂ 0) *
                ((L₁.base 0 + linearComb L₁.periods cs₁ 0) * L₀.base 1) := by ring
            _ = (L₂.base 0 + linearComb L₂.periods cs₂ 0) *
                (L₀.base 0 * (L₁.base 1 + linearComb L₁.periods cs₁ 1)) := by rw [← h1']
            _ = L₀.base 0 * ((L₂.base 0 + linearComb L₂.periods cs₂ 0) *
                (L₁.base 1 + linearComb L₁.periods cs₁ 1)) := by ring
        exact_mod_cast hz
      exact Nat.mul_left_cancel hb0_pos.1 hmul

/-- Effective collinearity check for a 2-dimensional semilinear presentation: returns `none` if
every pair of vectors in `S.toSet` is collinear, or `some (v₁, v₂)` with `v₁, v₂ ∈ S.toSet` and
`¬ Vec2Collinear v₁ v₂`. -/
def decideCollinear2 (S : SemilinearRep 2) : Option ((Fin 2 → ℕ) × (Fin 2 → ℕ)) :=
  match S with
  | [] => none
  | L₀ :: rest =>
    let b₀ := L₀.base
    -- First check all bases against `b₀`
    match rest.find? (fun L => !decide (Vec2Collinear b₀ L.base)) with
    | some L => some (b₀, L.base)
    | none =>
      -- All bases are collinear with `b₀`; check all periods against their own base
      (L₀ :: rest).findSome? fun L =>
        match L.periods.find? (fun p => !decide (Vec2Collinear L.base p)) with
        | some p => some (L.base, fun j => L.base j + p j)
        | none => none

/-- Soundness and completeness of `decideCollinear2` on semilinear presentations in
$\mathbb{N}_{>0}^2$. -/
theorem decideCollinear2_spec (S : SemilinearRep 2)
    (hpos : ∀ v ∈ S.toSet, 0 < v 0 ∧ 0 < v 1) :
    (∀ v₁ v₂, decideCollinear2 S = some (v₁, v₂) →
      v₁ ∈ S.toSet ∧ v₂ ∈ S.toSet ∧ ¬ Vec2Collinear v₁ v₂) ∧
    (decideCollinear2 S = none →
      ∀ v₁ ∈ S.toSet, ∀ v₂ ∈ S.toSet, Vec2Collinear v₁ v₂) := by
  cases S with
  | nil =>
    refine ⟨fun _ _ h => by simp [decideCollinear2] at h,
      fun _ v₁ h1 => by simp [mem_semilinearRep_toSet] at h1⟩
  | cons L₀ rest =>
    have hL₀ : L₀ ∈ L₀ :: rest := List.mem_cons_self
    have hnz_b₀ : 0 < L₀.base 0 := (hpos L₀.base ⟨L₀, hL₀, L₀.base_mem⟩).1
    constructor
    · intro v₁ v₂ hsome
      dsimp only [decideCollinear2] at hsome
      cases hf : rest.find? (fun L => !decide (Vec2Collinear L₀.base L.base)) with
      | some L =>
        rw [hf] at hsome
        injection hsome with hpair
        injection hpair with h1 h2
        subst h1; subst h2
        have hmem := List.mem_of_find?_eq_some hf
        have hpred := List.find?_some hf
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hpred
        exact ⟨⟨L₀, hL₀, L₀.base_mem⟩, ⟨L, List.mem_cons_of_mem _ hmem, L.base_mem⟩, hpred⟩
      | none =>
        rw [hf] at hsome
        obtain ⟨L, hL, hres⟩ := List.exists_of_findSome?_eq_some hsome
        cases hfp : L.periods.find? (fun p => !decide (Vec2Collinear L.base p)) with
        | none => rw [hfp] at hres; cases hres
        | some p =>
          rw [hfp] at hres
          injection hres with hpair
          injection hpair with h1 h2
          subst h1; subst h2
          have hp_mem := List.mem_of_find?_eq_some hfp
          have hpred := List.find?_some hfp
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hpred
          refine ⟨⟨L, hL, L.base_mem⟩, ⟨L, hL, L.base_add_period_mem hp_mem⟩, ?_⟩
          intro hcol
          apply hpred
          unfold Vec2Collinear at hcol ⊢
          linarith
    · intro hnone v₁ hv₁ v₂ hv₂
      dsimp only [decideCollinear2] at hnone
      cases hf : rest.find? (fun L => !decide (Vec2Collinear L₀.base L.base)) with
      | some L => rw [hf] at hnone; cases hnone
      | none =>
        rw [hf] at hnone
        have hall_base : ∀ L ∈ L₀ :: rest, Vec2Collinear L₀.base L.base := by
          intro L hL
          rcases List.mem_cons.mp hL with rfl | hmem
          · simp [Vec2Collinear]
          · have h := List.find?_eq_none.mp hf L hmem
            simpa using h
        have hall_per : ∀ L ∈ L₀ :: rest, ∀ p ∈ L.periods, Vec2Collinear L.base p := by
          intro L hL p hp
          have hL_none : (match L.periods.find? (fun p => !decide (Vec2Collinear L.base p)) with
              | some p => some (L.base, fun j => L.base j + p j)
              | none => none) = none := List.findSome?_eq_none_iff.mp hnone L hL
          cases hfp : L.periods.find? (fun p => !decide (Vec2Collinear L.base p)) with
          | some q => rw [hfp] at hL_none; cases hL_none
          | none =>
            have h := List.find?_eq_none.mp hfp p hp
            simpa using h
        have hcol_L₀ : ∀ v ∈ SemilinearRep.toSet (L₀ :: rest), Vec2Collinear L₀.base v := by
          rintro v ⟨L, hL, cs, hlen, rfl⟩
          have hb := hall_base L hL
          have hb_pos := hpos L.base ⟨L, hL, L.base_mem⟩
          have hper0 : ∀ p ∈ L.periods, Vec2Collinear L₀.base p := by
            intro p hp
            have hLp := hall_per L hL p hp
            unfold Vec2Collinear at hb hLp ⊢
            have hz : (L.base 0 : ℤ) * (L₀.base 0 * p 1) = L.base 0 * (p 0 * L₀.base 1) := by
              have h1 : (L₀.base 0 : ℤ) * L.base 1 = L.base 0 * L₀.base 1 := by exact_mod_cast hb
              have h2 : (L.base 0 : ℤ) * p 1 = p 0 * L.base 1 := by exact_mod_cast hLp
              calc (L.base 0 : ℤ) * (L₀.base 0 * p 1)
                  = L₀.base 0 * (L.base 0 * p 1) := by ring
                _ = L₀.base 0 * (p 0 * L.base 1) := by rw [h2]
                _ = p 0 * (L₀.base 0 * L.base 1) := by ring
                _ = p 0 * (L.base 0 * L₀.base 1) := by rw [h1]
                _ = L.base 0 * (p 0 * L₀.base 1) := by ring
            exact Nat.mul_left_cancel hb_pos.1 (by exact_mod_cast hz)
          have hlc : Vec2Collinear L₀.base (linearComb L.periods cs) := by
            rw [linearComb_eq_sum L.periods cs hlen]
            unfold Vec2Collinear
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hp := hper0 L.periods[i.val] (List.getElem_mem i.isLt)
            unfold Vec2Collinear at hp
            calc L₀.base 0 * (cs[i.val]'(by omega) * L.periods[i.val] 1)
                = cs[i.val]'(by omega) * (L₀.base 0 * L.periods[i.val] 1) := by ring
              _ = cs[i.val]'(by omega) * (L.periods[i.val] 0 * L₀.base 1) := by rw [hp]
              _ = cs[i.val]'(by omega) * L.periods[i.val] 0 * L₀.base 1 := by ring
          unfold Vec2Collinear at hb hlc ⊢
          linarith
        have h1 := hcol_L₀ v₁ hv₁
        have h2 := hcol_L₀ v₂ hv₂
        unfold Vec2Collinear at h1 h2 ⊢
        have hz : (L₀.base 0 : ℤ) * (v₁ 0 * v₂ 1) = L₀.base 0 * (v₂ 0 * v₁ 1) := by
          have h1' : (L₀.base 0 : ℤ) * v₁ 1 = v₁ 0 * L₀.base 1 := by exact_mod_cast h1
          have h2' : (L₀.base 0 : ℤ) * v₂ 1 = v₂ 0 * L₀.base 1 := by exact_mod_cast h2
          calc (L₀.base 0 : ℤ) * (v₁ 0 * v₂ 1)
              = v₁ 0 * (L₀.base 0 * v₂ 1) := by ring
            _ = v₁ 0 * (v₂ 0 * L₀.base 1) := by rw [h2']
            _ = v₂ 0 * (v₁ 0 * L₀.base 1) := by ring
            _ = v₂ 0 * (L₀.base 0 * v₁ 1) := by rw [← h1']
            _ = L₀.base 0 * (v₂ 0 * v₁ 1) := by ring
        exact Nat.mul_left_cancel hnz_b₀ (by exact_mod_cast hz)

/-! ### Effective check for $x_1 \neq x_2$ in a 2-dimensional semilinear set -/

/-- Decidable check for whether a 2-dimensional semilinear presentation `S` contains a pair
`(x₁, x₂)` with `x₁ ≠ x₂`. -/
def decideExistsNeq2 (S : SemilinearRep 2) : Bool :=
  S.any fun L => decide (L.base 0 ≠ L.base 1) || L.periods.any fun p => decide (p 0 ≠ p 1)

/-- Soundness and completeness of `decideExistsNeq2`. -/
theorem decideExistsNeq2_iff (S : SemilinearRep 2) :
    decideExistsNeq2 S = true ↔ ∃ v ∈ S.toSet, v 0 ≠ v 1 := by
  simp only [decideExistsNeq2, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨L, hL, hbase | ⟨p, hp, hper⟩⟩
    · exact ⟨L.base, ⟨L, hL, L.base_mem⟩, hbase⟩
    · by_cases hb : L.base 0 = L.base 1
      · refine ⟨fun j => L.base j + p j, ⟨L, hL, L.base_add_period_mem hp⟩, ?_⟩
        dsimp only; omega
      · exact ⟨L.base, ⟨L, hL, L.base_mem⟩, hb⟩
  · rintro ⟨v, ⟨L, hL, cs, hlen, rfl⟩, hne⟩
    refine ⟨L, hL, ?_⟩
    by_cases hb : L.base 0 ≠ L.base 1
    · exact Or.inl hb
    · push Not at hb
      right
      by_contra hall
      push Not at hall
      have hlc : linearComb L.periods cs 0 = linearComb L.periods cs 1 := by
        rw [linearComb_eq_sum L.periods cs hlen]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hall L.periods[i.val] (List.getElem_mem i.isLt)]
      dsimp only at hne
      exact hne (by omega)

/-! ### Effective Linear Diophantine Solvability over $\mathbb{N}$ -/

/-- Triangle inequality for `Int.natAbs` over finite sums. -/
private theorem finset_natAbs_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)

/-- Leibniz determinant bound: if every entry of an `r × r` integer matrix `B` has absolute value
at most `K`, then `|B.det| ≤ r! * K^r`. -/
private theorem abs_det_le_factorial_mul_pow {r : ℕ} (B : Matrix (Fin r) (Fin r) ℤ) (K : ℕ)
    (hB : ∀ i j, (B i j).natAbs ≤ K) :
    B.det.natAbs ≤ r.factorial * K ^ r := by
  rw [Matrix.det_apply]
  have hterm : ∀ σ : Equiv.Perm (Fin r),
      ((Equiv.Perm.sign σ : ℤ) * ∏ i : Fin r, B (σ i) i).natAbs ≤ K ^ r := by
    intro σ
    have hsign : ((Equiv.Perm.sign σ : ℤ)).natAbs = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [Int.natAbs_mul, hsign, one_mul]
    have hprod : (∏ i : Fin r, B (σ i) i).natAbs = ∏ i : Fin r, (B (σ i) i).natAbs := by
      rw [← Int.natAbs_prod]
    rw [hprod]
    calc ∏ i : Fin r, (B (σ i) i).natAbs
        ≤ ∏ _i : Fin r, K := Finset.prod_le_prod fun i _ => hB (σ i) i
      _ = K ^ r := by simp
  calc (∑ σ : Equiv.Perm (Fin r), (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin r, B (σ i) i).natAbs
      ≤ ∑ σ : Equiv.Perm (Fin r),
          ((Equiv.Perm.sign σ : ℤ) * ∏ i : Fin r, B (σ i) i).natAbs := by
        simpa [zsmul_eq_mul] using
          finset_natAbs_sum_le (Finset.univ : Finset (Equiv.Perm (Fin r)))
            (fun σ => (Equiv.Perm.sign σ : ℤ) * ∏ i : Fin r, B (σ i) i)
    _ ≤ ∑ _σ : Equiv.Perm (Fin r), K ^ r := Finset.sum_le_sum fun σ _ => hterm σ
    _ = r.factorial * K ^ r := by simp [Fintype.card_perm, Fintype.card_fin]

/-- Helper: given an `m × r` matrix `M` over `ℚ` with linearly independent columns, there exist `r`
rows (given by an injection `ρ : Fin r ↪ Fin m`) whose `r × r` submatrix has nonzero determinant. -/
private theorem exists_nonsingular_row_submatrix {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℚ)
    (hli : LinearIndependent ℚ (fun j : Fin r => fun i : Fin m => M i j)) :
    ∃ ρ : Fin r ↪ Fin m, (M.submatrix ρ id).det ≠ 0 := by
  have hrow : LinearIndependent ℚ Mᵀ.row := hli
  obtain ⟨ρ, hρ⟩ := Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mp hrow
  refine ⟨ρ, ?_⟩
  have heq : Mᵀ.submatrix id ρ = (M.submatrix ρ id)ᵀ := by ext a b; rfl
  rwa [heq, Matrix.det_transpose] at hρ

/-- Helper: given an integer matrix `A : Matrix (Fin m) (Fin n) ℤ` with entry bound `K`
(`|A i j| ≤ K`) and a subset `S : Finset (Fin n)` whose `ℚ`-columns are linearly dependent,
there exists a nonzero integer kernel vector `v : Fin n → ℤ` supported on `S` with
`|v j| ≤ m! * K^m` for all `j`. -/
private theorem exists_bounded_kernel_vec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (K : ℕ)
    (hK : 1 ≤ K) (hA : ∀ i j, (A i j).natAbs ≤ K) (S : Finset (Fin n))
    (hdep : ¬ LinearIndependent ℚ (fun j : S => fun i : Fin m => (A i j.1 : ℚ))) :
    ∃ v : Fin n → ℤ, v ≠ 0 ∧ (∀ j, j ∉ S → v j = 0) ∧ A *ᵥ v = 0 ∧
      ∀ j, (v j).natAbs ≤ m.factorial * K ^ m := by
  classical
  -- Choose a minimal dependent subset `T ⊆ S` by cardinality.
  let P : Finset (Fin n) → Prop := fun T =>
    T ⊆ S ∧ ¬ LinearIndependent ℚ (fun j : T => fun i : Fin m => (A i j.1 : ℚ))
  have hex_card : ∃ k : ℕ, ∃ T : Finset (Fin n), T.card = k ∧ P T :=
    ⟨S.card, S, rfl, Finset.Subset.refl S, hdep⟩
  let kmin := Nat.find hex_card
  obtain ⟨T, hTcard, hTsub, hTdep⟩ := Nat.find_spec hex_card
  have hTmin : ∀ T' : Finset (Fin n), T' ⊂ T →
      LinearIndependent ℚ (fun j : T' => fun i : Fin m => (A i j.1 : ℚ)) := by
    intro T' hss
    by_contra hdep'
    have hlt : T'.card < kmin := by dsimp only [kmin]; rw [← hTcard]; exact Finset.card_lt_card hss
    exact Nat.find_min hex_card hlt ⟨T', rfl, hss.subset.trans hTsub, hdep'⟩
  -- `T` must be nonempty (empty set is linearly independent).
  have hTne : T.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    exact hTdep (linearIndependent_empty_type)
  obtain ⟨j₀, hj₀⟩ := hTne
  let T' := T.erase j₀
  have hT'li : LinearIndependent ℚ (fun j : T' => fun i : Fin m => (A i j.1 : ℚ)) :=
    hTmin T' (Finset.erase_ssubset hj₀)
  let r := T'.card
  let eT : Fin r ≃ T' := (Fintype.equivFinOfCardEq (Fintype.card_coe T')).symm
  have hr_le : r ≤ m := by
    have h1 := hT'li.fintype_card_le_finrank
    rw [Fintype.card_coe, Module.finrank_fin_fun] at h1
    exact h1
  -- Express `col(j₀)` as a `ℚ`-linear combination of `cols on T'`.
  let M_q : Matrix (Fin m) (Fin r) ℚ := fun i k => (A i (eT k).1 : ℚ)
  have hMq_li : LinearIndependent ℚ (fun k : Fin r => fun i : Fin m => M_q i k) :=
    hT'li.comp eT eT.injective
  have hcol0_mem : (fun i : Fin m => (A i j₀ : ℚ)) ∈
      Submodule.span ℚ (Set.range (fun k : Fin r => fun i : Fin m => M_q i k)) := by
    by_contra hnot
    have hT_li : LinearIndependent ℚ (fun j : T => fun i : Fin m => (A i j.1 : ℚ)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      by_cases hc0 : c ⟨j₀, hj₀⟩ = 0
      · have hrest : ∑ k : Fin r, c ⟨(eT k).1, Finset.mem_of_mem_erase (eT k).2⟩ •
            (fun i : Fin m => M_q i k) = 0 := by
          rw [← hc]
          have hsplit := Finset.add_sum_erase (Finset.univ : Finset T)
            (fun j : T => c j • (fun i : Fin m => (A i j.1 : ℚ))) (Finset.mem_univ ⟨j₀, hj₀⟩)
          rw [← hsplit, hc0, zero_smul, zero_add]
          refine Finset.sum_bij (fun k _ => ⟨(eT k).1, Finset.mem_of_mem_erase (eT k).2⟩)
            (fun k _ => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp (eT k).2).1
              (congrArg Subtype.val h), Finset.mem_univ _⟩)
            (fun k₁ _ k₂ _ h => eT.injective (Subtype.ext (congrArg (fun z : T => z.1) h)))
            (fun j hj => ?_)
            (fun _ _ => rfl)
          have hj_ne : j.1 ≠ j₀ := fun h => (Finset.mem_erase.mp hj).1 (Subtype.ext h)
          refine ⟨eT.symm ⟨j.1, Finset.mem_erase.mpr ⟨hj_ne, j.2⟩⟩, Finset.mem_univ _, ?_⟩
          simp
        have hzero := (Fintype.linearIndependent_iff.mp hMq_li) _ hrest
        intro j
        by_cases hjj : j.1 = j₀
        · have : j = ⟨j₀, hj₀⟩ := Subtype.ext hjj; rw [this]; exact hc0
        · have := hzero (eT.symm ⟨j.1, Finset.mem_erase.mpr ⟨hjj, j.2⟩⟩)
          simpa using this
      · exfalso; apply hnot
        have hsum : (fun i : Fin m => (A i j₀ : ℚ)) =
            ∑ k : Fin r, (-(c ⟨j₀, hj₀⟩)⁻¹ * c ⟨(eT k).1, Finset.mem_of_mem_erase (eT k).2⟩) •
              (fun i : Fin m => M_q i k) := by
          have hsplit := Finset.add_sum_erase (Finset.univ : Finset T)
            (fun j : T => c j • (fun i : Fin m => (A i j.1 : ℚ))) (Finset.mem_univ ⟨j₀, hj₀⟩)
          rw [hc] at hsplit
          have hreind : ∑ j ∈ (Finset.univ : Finset T).erase ⟨j₀, hj₀⟩,
              c j • (fun i : Fin m => (A i j.1 : ℚ)) =
              ∑ k : Fin r, c ⟨(eT k).1, Finset.mem_of_mem_erase (eT k).2⟩ •
                (fun i : Fin m => M_q i k) := by
            symm
            refine Finset.sum_bij (fun k _ => ⟨(eT k).1, Finset.mem_of_mem_erase (eT k).2⟩)
              (fun k _ => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp (eT k).2).1
                (congrArg Subtype.val h), Finset.mem_univ _⟩)
              (fun k₁ _ k₂ _ h => eT.injective (Subtype.ext (congrArg (fun z : T => z.1) h)))
              (fun j hj => ?_) (fun _ _ => rfl)
            have hj_ne : j.1 ≠ j₀ := fun h => (Finset.mem_erase.mp hj).1 (Subtype.ext h)
            refine ⟨eT.symm ⟨j.1, Finset.mem_erase.mpr ⟨hj_ne, j.2⟩⟩, Finset.mem_univ _, ?_⟩
            simp
          rw [hreind] at hsplit
          ext i
          have hi := congrFun hsplit i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
            Pi.zero_apply] at hi ⊢
          have hmul : c ⟨j₀, hj₀⟩ * (A i j₀ : ℚ) =
              -(∑ k : Fin r, c ⟨(eT k).1, Finset.mem_of_mem_erase (eT k).2⟩ * M_q i k) := by
            linarith
          have := congrArg (fun z => (c ⟨j₀, hj₀⟩)⁻¹ * z) hmul
          rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul, mul_neg, Finset.mul_sum] at this
          rw [this, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hsum]
        exact Submodule.sum_mem _ fun k _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    exact hTdep hT_li
  -- Obtain `q : Fin r → ℚ` with `∀ i, A i j₀ = ∑ k, q k * M_q i k`.
  rw [Submodule.mem_span_range_iff_exists_fun] at hcol0_mem
  obtain ⟨q, hq⟩ := hcol0_mem
  -- Pick `r` rows forming a nonsingular `r × r` submatrix `B` of `A`!
  obtain ⟨ρ, hρ_det⟩ := exists_nonsingular_row_submatrix M_q hMq_li
  let B : Matrix (Fin r) (Fin r) ℤ := fun a k => A (ρ a) (eT k).1
  have hB_det_ne : B.det ≠ 0 := by
    intro h0
    apply hρ_det
    have hmap : (M_q.submatrix ρ id) = (Int.castRingHom ℚ).mapMatrix B := by ext a k; rfl
    rw [hmap, ← RingHom.map_det, h0, map_zero]
  let b_vec : Fin r → ℤ := fun a => A (ρ a) j₀
  let cr : Fin r → ℤ := Matrix.cramer B b_vec
  -- Prove `cr k = B.det * q k` in `ℚ`!
  have hcr_q : ∀ k : Fin r, (cr k : ℚ) = (B.det : ℚ) * q k := by
    have hBq : (Int.castRingHom ℚ).mapMatrix B *ᵥ q = fun a => (b_vec a : ℚ) := by
      ext a
      have ha := congrFun hq (ρ a)
      simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply,
        eq_intCast, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at ha ⊢
      simpa [B, M_q, b_vec, mul_comm] using ha
    have hadj := congrArg (fun z => ((Int.castRingHom ℚ).mapMatrix B).adjugate *ᵥ z) hBq
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hadj
    have hcr_eq : ∀ k : Fin r, (cr k : ℚ) =
        (((Int.castRingHom ℚ).mapMatrix B).adjugate *ᵥ fun a => (b_vec a : ℚ)) k := by
      intro k
      have hc := Matrix.cramer_eq_adjugate_mulVec B b_vec
      have h1 : cr k = (B.adjugate *ᵥ b_vec) k := congrFun hc k
      rw [h1, ← RingHom.map_adjugate]
      simp [Matrix.mulVec, dotProduct]
    intro k
    rw [hcr_eq k, ← hadj]
    simp only [Pi.smul_apply, smul_eq_mul, ← RingHom.map_det]
    rfl
  -- Define `v : Fin n → ℤ`: `v j₀ = -B.det`, `v j = cr (eT.symm j)` for `j ∈ T'`, else `0`!
  let v : Fin n → ℤ := fun j =>
    if j = j₀ then -B.det
    else if hj : j ∈ T' then cr (eT.symm ⟨j, hj⟩)
    else 0
  have hbound_fac : r.factorial * K ^ r ≤ m.factorial * K ^ m :=
    Nat.mul_le_mul (Nat.factorial_le hr_le) (Nat.pow_le_pow_right hK hr_le)
  refine ⟨v, ?_, ?_, ?_, ?_⟩
  · intro hv0
    have h0 := congrFun hv0 j₀
    simp only [v, ↓reduceIte, Pi.zero_apply, neg_eq_zero] at h0
    exact hB_det_ne h0
  · intro j hjS
    have hjT : j ∉ T := fun h => hjS (hTsub h)
    have hne : j ≠ j₀ := fun h => hjT (h ▸ hj₀)
    have hjT' : j ∉ T' := fun h => hjT (Finset.mem_of_mem_erase h)
    simp [v, hne, hjT']
  · ext i
    have hq_i : ((A *ᵥ v) i : ℚ) = 0 := by
      simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
      have hsplit : ∑ j : Fin n, (A i j : ℚ) * (v j : ℚ) =
          (A i j₀ : ℚ) * (-B.det : ℚ) +
            ∑ k : Fin r, (A i (eT k).1 : ℚ) * (cr k : ℚ) := by
        have hsupp : ∑ j : Fin n, (A i j : ℚ) * (v j : ℚ) =
            ∑ j ∈ T, (A i j : ℚ) * (v j : ℚ) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ T) fun j _ hjT => ?_
          have hne : j ≠ j₀ := fun h => hjT (h ▸ hj₀)
          have hjT' : j ∉ T' := fun h => hjT (Finset.mem_of_mem_erase h)
          simp [v, hne, hjT']
        rw [hsupp, ← Finset.add_sum_erase _ _ hj₀]
        congr 1
        · simp [v]
        · symm
          refine Finset.sum_bij (fun k _ => (eT k).1) (fun k _ => (eT k).2)
            (fun k₁ _ k₂ _ h => eT.injective (Subtype.ext h))
            (fun j hj => ⟨eT.symm ⟨j, hj⟩, Finset.mem_univ _, by simp⟩)
            (fun k _ => ?_)
          have hne : (eT k).1 ≠ j₀ := (Finset.mem_erase.mp (eT k).2).1
          simp [v, hne, (eT k).2]
      rw [hsplit]
      have hsum_q : ∑ k : Fin r, (A i (eT k).1 : ℚ) * (cr k : ℚ) =
          (B.det : ℚ) * ∑ k : Fin r, q k * M_q i k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hcr_q k]; dsimp only [M_q]; ring
      rw [hsum_q]
      have hi := congrFun hq i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
      rw [hi]; ring
    exact_mod_cast hq_i
  · intro j
    dsimp only [v]
    split_ifs with h1 h2
    · rw [Int.natAbs_neg]
      exact le_trans (abs_det_le_factorial_mul_pow B K fun a k => hA (ρ a) (eT k).1) hbound_fac
    · dsimp only [cr]
      rw [Matrix.cramer_apply]
      refine le_trans (abs_det_le_factorial_mul_pow (B.updateCol _ b_vec) K fun a k => ?_)
        hbound_fac
      simp only [Matrix.updateCol_apply]
      split_ifs
      · exact hA (ρ a) j₀
      · exact hA (ρ a) (eT k).1
    · simp

/-- Minimal-solution bound theorem for linear Diophantine systems over $\mathbb{N}$:
if `A *ᵥ x = c` has a solution `x : Fin n → ℕ`, then it has a solution bounded coordinatewise by
`diophantineBound A c`. -/
def diophantineBound {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (c : Fin m → ℤ) : ℕ :=
  let M : ℕ :=
    (Finset.univ.sup fun i : Fin m => Finset.univ.sup fun j : Fin n => (A i j).natAbs) + 1
  let C : ℕ := (Finset.univ.sup fun i : Fin m => (c i).natAbs) + 1
  let D : ℕ := m.factorial * M ^ m
  D + m * D * (C + n * M * D) + 1

theorem exists_bounded_natLinearSolution {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (c : Fin m → ℤ)
    (hex : ∃ x : Fin n → ℕ, A *ᵥ (fun j => (x j : ℤ)) = c) :
    ∃ x : Fin n → ℕ, A *ᵥ (fun j => (x j : ℤ)) = c ∧ ∀ j, x j < diophantineBound A c := by
  classical
  let M : ℕ :=
    (Finset.univ.sup fun i : Fin m => Finset.univ.sup fun j : Fin n => (A i j).natAbs) + 1
  let C : ℕ := (Finset.univ.sup fun i : Fin m => (c i).natAbs) + 1
  let D : ℕ := m.factorial * M ^ m
  have hM_pos : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le _)
  have hA_le : ∀ i j, (A i j).natAbs ≤ M := fun i j => by
    have h1 : (A i j).natAbs ≤ Finset.univ.sup (fun j' => (A i j').natAbs) :=
      Finset.le_sup (f := fun j' => (A i j').natAbs) (Finset.mem_univ j)
    have h2 : (Finset.univ.sup (fun j' => (A i j').natAbs)) ≤
        Finset.univ.sup (fun i' => Finset.univ.sup (fun j' => (A i' j').natAbs)) :=
      Finset.le_sup (f := fun i' => Finset.univ.sup (fun j' => (A i' j').natAbs))
        (Finset.mem_univ i)
    omega
  have hc_le : ∀ i, (c i).natAbs ≤ C := fun i => by
    have h1 : (c i).natAbs ≤ Finset.univ.sup (fun i' => (c i').natAbs) :=
      Finset.le_sup (f := fun i' => (c i').natAbs) (Finset.mem_univ i)
    omega
  -- Choose a lexicographically minimal solution `x : Fin n → ℕ` using `Pi.Lex.wellFounded`!
  let Sol : Set (Fin n → ℕ) :=
    { x | A *ᵥ (fun j => (x j : ℤ)) = c }
  have hSol_ne : Sol.Nonempty := hex
  have hwf : WellFounded (Pi.Lex (· < ·) (fun {_ : Fin n} => (· < · : ℕ → ℕ → Prop))) :=
    Pi.Lex.wellFounded (· < ·) (hs := fun _ => wellFounded_lt)
  let x : Fin n → ℕ := hwf.min Sol hSol_ne
  have hx_sol : A *ᵥ (fun j => (x j : ℤ)) = c := hwf.min_mem Sol hSol_ne
  have hxmin_min : ∀ y ∈ Sol, ¬ Pi.Lex (· < ·) (fun {_} => (· < ·)) y x := fun y hy =>
    hwf.not_lt_min Sol hy
  let S : Finset (Fin n) := Finset.univ.filter fun j => D < x j
  -- Columns on `S` MUST be `ℚ`-linearly independent by lexicographic minimality!
  have hS_li : LinearIndependent ℚ (fun j : S => fun i : Fin m => (A i j.1 : ℚ)) := by
    by_contra hdep
    obtain ⟨v0, hv0_ne, hv0_supp, hv0_ker, hv0_bd⟩ :=
      exists_bounded_kernel_vec A M hM_pos hA_le S hdep
    -- Find the smallest coordinate `j₁ : Fin n` with `v0 j₁ ≠ 0`.
    have hex_nz : ∃ j : Fin n, v0 j ≠ 0 := by
      by_contra hall; push Not at hall; exact hv0_ne (funext hall)
    let Nz : Finset (Fin n) := Finset.univ.filter fun j => v0 j ≠ 0
    have hNz_ne : Nz.Nonempty := by
      obtain ⟨j, hj⟩ := hex_nz; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    let j₁ := Nz.min' hNz_ne
    have hj₁_nz : v0 j₁ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem Nz hNz_ne)).2
    have hj₁_min : ∀ j < j₁, v0 j = 0 := by
      intro j hj
      by_contra hnz
      have hmem : j ∈ Nz := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnz⟩
      exact not_le_of_gt hj (Finset.min'_le Nz j hmem)
    -- Orient `v` so `v j₁ > 0`!
    let v : Fin n → ℤ := if 0 < v0 j₁ then v0 else -v0
    have hv_j₁_pos : 0 < v j₁ := by
      dsimp only [v]; split_ifs with h
      · exact h
      · simp only [Pi.neg_apply]; omega
    have hv_lt : ∀ j < j₁, v j = 0 := by
      intro j hj; dsimp only [v]; split_ifs <;> simp [hj₁_min j hj]
    have hv_supp : ∀ j, j ∉ S → v j = 0 := by
      intro j hj; dsimp only [v]; split_ifs <;> simp [hv0_supp j hj]
    have hv_ker : A *ᵥ v = 0 := by
      dsimp only [v]; split_ifs
      · exact hv0_ker
      · rw [Matrix.mulVec_neg, hv0_ker, neg_zero]
    have hv_bd : ∀ j, (v j).natAbs ≤ D := by
      intro j; dsimp only [v]; split_ifs
      · exact hv0_bd j
      · simpa using hv0_bd j
    -- Construct `x' = x - v` in `ℕ`!
    have hnonneg : ∀ j : Fin n, 0 ≤ (x j : ℤ) - v j := by
      intro j
      by_cases hjS : j ∈ S
      · have hxgt : D < x j := (Finset.mem_filter.mp hjS).2
        have hvj := hv_bd j
        omega
      · rw [hv_supp j hjS]; omega
    let x' : Fin n → ℕ := fun j => ((x j : ℤ) - v j).toNat
    have hx'_cast : ∀ j : Fin n, (x' j : ℤ) = (x j : ℤ) - v j := fun j =>
      Int.toNat_of_nonneg (hnonneg j)
    have hx'_sol : x' ∈ Sol := by
      change A *ᵥ (fun j => (x' j : ℤ)) = c
      have heq : (fun j => (x' j : ℤ)) = (fun j => (x j : ℤ)) - v := by
        ext j; exact hx'_cast j
      rw [heq, Matrix.mulVec_sub, hx_sol, hv_ker, sub_zero]
    have hx'_lt : Pi.Lex (· < ·) (fun {_} => (· < ·)) x' x := by
      refine ⟨j₁, fun j hj => ?_, ?_⟩
      · have h1 := hx'_cast j
        rw [hv_lt j hj, sub_zero] at h1
        exact_mod_cast h1
      · have h1 := hx'_cast j₁
        omega
    exact hxmin_min x' hx'_sol hx'_lt
  -- Now bound `x j` for every `j ∈ S` using the nonsingular `|S| × |S|` submatrix!
  refine ⟨x, hx_sol, fun j => ?_⟩
  by_cases hjS : j ∈ S
  · let r := S.card
    let eS : Fin r ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    have hr_le : r ≤ m := by
      have h1 := hS_li.fintype_card_le_finrank
      rw [Fintype.card_coe, Module.finrank_fin_fun] at h1
      exact h1
    let M_q : Matrix (Fin m) (Fin r) ℚ := fun i k => (A i (eS k).1 : ℚ)
    have hMq_li : LinearIndependent ℚ (fun k : Fin r => fun i : Fin m => M_q i k) :=
      hS_li.comp eS eS.injective
    obtain ⟨ρ, hρ_det⟩ := exists_nonsingular_row_submatrix M_q hMq_li
    let B : Matrix (Fin r) (Fin r) ℤ := fun a k => A (ρ a) (eS k).1
    have hB_det_ne : B.det ≠ 0 := by
      intro h0
      apply hρ_det
      have hmap : (M_q.submatrix ρ id) = (Int.castRingHom ℚ).mapMatrix B := by ext a k; rfl
      rw [hmap, ← RingHom.map_det, h0, map_zero]
    let xS : Fin r → ℤ := fun k => (x (eS k).1 : ℤ)
    let rhs : Fin r → ℤ := fun a =>
      c (ρ a) - ∑ l ∈ (Finset.univ : Finset (Fin n)).filter (· ∉ S), A (ρ a) l * (x l : ℤ)
    have hBx : B *ᵥ xS = rhs := by
      ext a
      have ha := congrFun hx_sol (ρ a)
      simp only [Matrix.mulVec, dotProduct] at ha ⊢
      have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
        (· ∈ S) (fun l => A (ρ a) l * (x l : ℤ))).symm
      rw [ha] at hpart
      have hS_sum : ∑ l ∈ Finset.univ.filter (· ∈ S), A (ρ a) l * (x l : ℤ) =
          ∑ k : Fin r, B a k * xS k := by
        symm
        refine Finset.sum_bij (fun k _ => (eS k).1)
          (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eS k).2⟩)
          (fun k₁ _ k₂ _ h => eS.injective (Subtype.ext h))
          (fun l hl => ⟨eS.symm ⟨l, (Finset.mem_filter.mp hl).2⟩, Finset.mem_univ _, by simp⟩)
          (fun _ _ => rfl)
      rw [hS_sum] at hpart
      dsimp only [rhs]; linarith
    have hadj_x := congrArg (fun z => B.adjugate *ᵥ z) hBx
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hadj_x
    let k₀ : Fin r := eS.symm ⟨j, hjS⟩
    have hk₀_eq : (eS k₀).1 = j := by simp [k₀]
    have hrow_k₀ := congrFun hadj_x k₀
    simp only [Pi.smul_apply, smul_eq_mul, xS, hk₀_eq] at hrow_k₀
    -- Bound `|rhs a| ≤ C + n * M * D` and `|B.adjugate k₀ a| ≤ D`!
    have hrhs_bd : ∀ a : Fin r, (rhs a).natAbs ≤ C + n * M * D := by
      intro a
      have hsum_bd : (∑ l ∈ (Finset.univ : Finset (Fin n)).filter (· ∉ S),
          A (ρ a) l * (x l : ℤ)).natAbs ≤ n * M * D := by
        calc (∑ l ∈ Finset.univ.filter (· ∉ S), A (ρ a) l * (x l : ℤ)).natAbs
            ≤ ∑ l ∈ Finset.univ.filter (· ∉ S), (A (ρ a) l * (x l : ℤ)).natAbs :=
              finset_natAbs_sum_le _ _
          _ ≤ ∑ _l ∈ Finset.univ.filter (· ∉ S), M * D := by
              refine Finset.sum_le_sum fun l hl => ?_
              have hnotS : l ∉ S := (Finset.mem_filter.mp hl).2
              have hxl : x l ≤ D := by
                by_contra hgt
                exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ l, not_le.mp hgt⟩)
              rw [Int.natAbs_mul, Int.natAbs_natCast]
              exact Nat.mul_le_mul (hA_le (ρ a) l) hxl
          _ ≤ n * (M * D) := by
              rw [Finset.sum_const, smul_eq_mul]
              exact Nat.mul_le_mul_right _
                (le_trans (Finset.card_filter_le _ _) (by simp))
          _ = n * M * D := by ring
      have hc_a := hc_le (ρ a)
      dsimp only [rhs]
      have htri := Int.natAbs_sub_le (c (ρ a))
        (∑ l ∈ Finset.univ.filter (· ∉ S), A (ρ a) l * (x l : ℤ))
      omega
    have hadj_bd : ∀ a : Fin r, (B.adjugate k₀ a).natAbs ≤ D := by
      intro a
      rw [Matrix.adjugate_apply]
      have hfac : r.factorial * M ^ r ≤ D :=
        Nat.mul_le_mul (Nat.factorial_le hr_le) (Nat.pow_le_pow_right hM_pos hr_le)
      refine le_trans (abs_det_le_factorial_mul_pow _ M fun i' j' => ?_) hfac
      simp only [Matrix.updateRow_apply]
      split_ifs
      · by_cases hjk : j' = k₀
        · simpa [hjk] using hM_pos
        · simp [hjk]
      · exact hA_le (ρ i') (eS j').1
    have hdet_pos : 1 ≤ B.det.natAbs := Int.natAbs_pos.mpr hB_det_ne
    have hxj_le : x j ≤ r * D * (C + n * M * D) := by
      calc x j ≤ B.det.natAbs * x j := Nat.le_mul_of_pos_left _ hdet_pos
        _ = (B.det * (x j : ℤ)).natAbs := by rw [Int.natAbs_mul, Int.natAbs_natCast]
        _ = ((B.adjugate *ᵥ rhs) k₀).natAbs := by rw [hrow_k₀]
        _ ≤ ∑ a : Fin r, (B.adjugate k₀ a * rhs a).natAbs := by
              simpa [Matrix.mulVec, dotProduct] using
                finset_natAbs_sum_le Finset.univ (fun a : Fin r => B.adjugate k₀ a * rhs a)
        _ ≤ ∑ _a : Fin r, D * (C + n * M * D) := Finset.sum_le_sum fun a _ => by
              rw [Int.natAbs_mul]
              exact Nat.mul_le_mul (hadj_bd a) (hrhs_bd a)
        _ = r * D * (C + n * M * D) := by simp [Finset.sum_const, mul_assoc]
    have hrm : r * D * (C + n * M * D) ≤ m * D * (C + n * M * D) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hr_le)
    change x j < D + m * D * (C + n * M * D) + 1
    omega
  · have hxl : x j ≤ D := by
      by_contra hgt; exact hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, not_le.mp hgt⟩)
    change x j < D + m * D * (C + n * M * D) + 1
    omega

/-- Computably enumerate all vectors `x : Fin n → ℕ` with `∀ j, x j < B`. -/
private def allBoundedVecs : (n : ℕ) → (B : ℕ) → List (Fin n → ℕ)
  | 0, _ => [Fin.elim0]
  | n + 1, B =>
    (List.range B).flatMap fun a =>
      (allBoundedVecs n B).map fun rest => Fin.cons a rest

private theorem mem_allBoundedVecs :
    ∀ {n B : ℕ} {x : Fin n → ℕ}, x ∈ allBoundedVecs n B ↔ ∀ j : Fin n, x j < B
  | 0, B, x => by
    simp only [allBoundedVecs, List.mem_singleton]
    constructor
    · intro _ j; exact Fin.elim0 j
    · intro _; ext j; exact Fin.elim0 j
  | n + 1, B, x => by
    simp only [allBoundedVecs, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨a, ha, rest, hrest, rfl⟩ j
      cases j using Fin.cases with
      | zero => simpa using ha
      | succ j => simpa using (mem_allBoundedVecs.mp hrest) j
    · intro hx
      refine ⟨x 0, hx 0, fun j => x j.succ, mem_allBoundedVecs.mpr (fun j => hx j.succ), ?_⟩
      ext j
      cases j using Fin.cases <;> rfl

/-- Computable decision procedure (with witness) for linear Diophantine systems $A x = c$ over
$\mathbb{N}$. -/
def decideNatLinearSystem {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (c : Fin m → ℤ) :
    Option (Fin n → ℕ) :=
  (allBoundedVecs n (diophantineBound A c)).find?
    (fun x => decide (A *ᵥ (fun j => (x j : ℤ)) = c))

/-- Soundness and completeness of `decideNatLinearSystem`. -/
theorem decideNatLinearSystem_spec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (c : Fin m → ℤ) :
    (∀ x, decideNatLinearSystem A c = some x → A *ᵥ (fun j => (x j : ℤ)) = c) ∧
    ((∃ x : Fin n → ℕ, A *ᵥ (fun j => (x j : ℤ)) = c) →
      ∃ x, decideNatLinearSystem A c = some x) := by
  constructor
  · intro x hsome
    unfold decideNatLinearSystem at hsome
    have hdec := List.find?_some hsome
    exact of_decide_eq_true hdec
  · intro hex
    obtain ⟨x, hx_sol, hx_lt⟩ := exists_bounded_natLinearSolution A c hex
    cases hf : decideNatLinearSystem A c with
    | some y => exact ⟨y, rfl⟩
    | none =>
      exfalso
      have hmem : x ∈ allBoundedVecs n (diophantineBound A c) := mem_allBoundedVecs.mpr hx_lt
      have hfalse := List.find?_eq_none.mp hf x hmem
      exact hfalse (decide_eq_true hx_sol)

/-! ### Effective finite intersection witness for semilinear presentations -/

/-- Check whether the intersection of a non-empty list of linear sets `L₀ :: Ls` is non-empty,
returning an explicit common vector `v ∈ L₀.toSet ∩ ⋂_{L ∈ Ls} L.toSet`. -/
def decideLinearListInterWitness {d : ℕ} (L₀ : LinearRep d) (Ls : List (LinearRep d)) :
    Option (Fin d → ℕ) :=
  let allL : List (LinearRep d) := L₀ :: Ls
  -- Total number of scalar unknowns `x` across all linear sets `L_0, ..., L_t`.
  let offs : Fin allL.length → ℕ := fun idx =>
    ((allL.take idx.val).map fun L => L.periods.length).sum
  let totalVars : ℕ := (allL.map fun L => L.periods.length).sum
  -- Equations indexed by `(k : Fin Ls.length) × Fin d`:
  -- `∑_r (L₀.periods[r] j) x_{0,r} - ∑_r (Ls[k].periods[r] j) x_{k+1,r} = Ls[k].base j - L₀.base j`
  let eqCount : ℕ := Ls.length * d
  let A : Matrix (Fin eqCount) (Fin totalVars) ℤ := fun eq var =>
    if hd : d = 0 then 0
    else
      let k : ℕ := eq.val / d
      let j : Fin d := ⟨eq.val % d, Nat.mod_lt _ (Nat.pos_of_ne_zero hd)⟩
      if hk : k < Ls.length then
        let pos0 := var.val
        let offK := offs ⟨k + 1, Nat.succ_lt_succ hk⟩
        if hp0 : pos0 < L₀.periods.length then
          (L₀.periods[pos0] j : ℤ)
        else if hpK : offK ≤ var.val ∧ var.val - offK < Ls[k].periods.length then
          -((Ls[k].periods[var.val - offK]'hpK.2) j : ℤ)
        else 0
      else 0
  let c : Fin eqCount → ℤ := fun eq =>
    if hd : d = 0 then 0
    else
      let k : ℕ := eq.val / d
      let j : Fin d := ⟨eq.val % d, Nat.mod_lt _ (Nat.pos_of_ne_zero hd)⟩
      if hk : k < Ls.length then (Ls[k].base j : ℤ) - (L₀.base j : ℤ) else 0
  match decideNatLinearSystem A c with
  | none => none
  | some x =>
    let cs₀ : List ℕ := List.ofFn fun r : Fin L₀.periods.length =>
      x ⟨r.val, lt_of_lt_of_le r.isLt (by
        change L₀.periods.length ≤ L₀.periods.length + (Ls.map fun L => L.periods.length).sum
        omega)⟩
    some (fun j => L₀.base j + linearComb L₀.periods cs₀ j)

/-- Helper: sum of prefix lengths is strictly bounded and disjoint between distinct blocks. -/
private theorem take_map_length_le {d : ℕ} (Ls : List (LinearRep d)) (i : ℕ) (hi : i < Ls.length) :
    ((Ls.take i).map fun L => L.periods.length).sum + Ls[i].periods.length ≤
      (Ls.map fun L => L.periods.length).sum := by
  induction Ls generalizing i with
  | nil => simp at hi
  | cons L rest ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ]
      have := ih i (by simpa using hi)
      omega

/-- Helper: block offsets are monotone with block gaps. -/
private theorem take_map_length_mono {d : ℕ} (Ls : List (LinearRep d)) {a b : ℕ}
    (hab : a < b) (hb : b ≤ Ls.length) :
    ((Ls.take a).map fun L => L.periods.length).sum +
        (Ls[a]'(lt_of_lt_of_le hab hb)).periods.length ≤
      ((Ls.take b).map fun L => L.periods.length).sum := by
  have h1 := take_map_length_le (Ls.take b) a (by simp; omega)
  rw [List.take_take, Nat.min_eq_left (le_of_lt hab), List.getElem_take] at h1
  exact h1

/-- Soundness and completeness of `decideLinearListInterWitness`. -/
theorem decideLinearListInterWitness_spec {d : ℕ} (L₀ : LinearRep d) (Ls : List (LinearRep d)) :
    (∀ v, decideLinearListInterWitness L₀ Ls = some v →
      v ∈ L₀.toSet ∧ ∀ L ∈ Ls, v ∈ L.toSet) ∧
    ((∃ v, v ∈ L₀.toSet ∧ ∀ L ∈ Ls, v ∈ L.toSet) →
      ∃ v, decideLinearListInterWitness L₀ Ls = some v) := by
  let allL : List (LinearRep d) := L₀ :: Ls
  let offs : Fin allL.length → ℕ := fun idx =>
    ((allL.take idx.val).map fun L => L.periods.length).sum
  let totalVars : ℕ := (allL.map fun L => L.periods.length).sum
  let eqCount : ℕ := Ls.length * d
  let A : Matrix (Fin eqCount) (Fin totalVars) ℤ := fun eq var =>
    if hd : d = 0 then 0
    else
      let k : ℕ := eq.val / d
      let j : Fin d := ⟨eq.val % d, Nat.mod_lt _ (Nat.pos_of_ne_zero hd)⟩
      if hk : k < Ls.length then
        let pos0 := var.val
        let offK := offs ⟨k + 1, Nat.succ_lt_succ hk⟩
        if hp0 : pos0 < L₀.periods.length then
          (L₀.periods[pos0] j : ℤ)
        else if hpK : offK ≤ var.val ∧ var.val - offK < Ls[k].periods.length then
          -((Ls[k].periods[var.val - offK]'hpK.2) j : ℤ)
        else 0
      else 0
  let c : Fin eqCount → ℤ := fun eq =>
    if hd : d = 0 then 0
    else
      let k : ℕ := eq.val / d
      let j : Fin d := ⟨eq.val % d, Nat.mod_lt _ (Nat.pos_of_ne_zero hd)⟩
      if hk : k < Ls.length then (Ls[k].base j : ℤ) - (L₀.base j : ℤ) else 0
  have hL0_le : L₀.periods.length ≤ totalVars := by
    change L₀.periods.length ≤ L₀.periods.length + (Ls.map fun L => L.periods.length).sum; omega
  have hoff_ge : ∀ k (hk : k < Ls.length),
      L₀.periods.length ≤ offs ⟨k + 1, Nat.succ_lt_succ hk⟩ := fun k hk => by
    simp [offs, allL]
  have hoff_end : ∀ k (hk : k < Ls.length),
      offs ⟨k + 1, Nat.succ_lt_succ hk⟩ + Ls[k].periods.length ≤ totalVars := fun k hk => by
    simpa [offs, allL, totalVars] using take_map_length_le allL (k + 1) (Nat.succ_lt_succ hk)
  -- Helper evaluating `(A *ᵥ x)` at row `k * d + j`.
  have hrow_eval : ∀ (x : Fin totalVars → ℕ) (k : ℕ) (hk : k < Ls.length) (j : Fin d),
      (A *ᵥ fun var => (x var : ℤ)) ⟨k * d + j.val, by
        have h1 : k * d + j.val < (k + 1) * d := by rw [Nat.add_mul, one_mul]; omega
        have h2 : (k + 1) * d ≤ Ls.length * d := Nat.mul_le_mul_right d hk
        omega⟩ =
      (∑ r : Fin L₀.periods.length,
          (x ⟨r.val, lt_of_lt_of_le r.isLt hL0_le⟩ : ℤ) * (L₀.periods[r.val] j : ℤ)) -
      (∑ r : Fin Ls[k].periods.length,
          (x ⟨offs ⟨k + 1, Nat.succ_lt_succ hk⟩ + r.val,
            lt_of_lt_of_le (Nat.add_lt_add_left r.isLt _) (hoff_end k hk)⟩ : ℤ) *
          (Ls[k].periods[r.val] j : ℤ)) := by
    intro x k hk j
    have hd : d ≠ 0 := fun h0 => Nat.not_lt_zero j.val (h0 ▸ j.isLt)
    have hdiv : (k * d + j.val) / d = k := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pos_of_ne_zero hd),
        Nat.div_eq_of_lt j.isLt, Nat.zero_add]
    have hmod : (k * d + j.val) % d = j.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
    let offK := offs ⟨k + 1, Nat.succ_lt_succ hk⟩
    have hoffK_ge : L₀.periods.length ≤ offK := hoff_ge k hk
    -- Split `Fin totalVars` into block 0, block `k+1`, and everything else (where `A` is `0`)!
    let S0 : Finset (Fin totalVars) := Finset.univ.filter fun var => var.val < L₀.periods.length
    let SK : Finset (Fin totalVars) :=
      Finset.univ.filter fun var => offK ≤ var.val ∧ var.val - offK < Ls[k].periods.length
    have hdisj : Disjoint S0 SK := by
      rw [Finset.disjoint_left]
      intro var h0 hK
      simp only [S0, SK, Finset.mem_filter, Finset.mem_univ, true_and] at h0 hK
      omega
    have hkd_lt : k * d + j.val < eqCount := by
      have h1 : k * d + j.val < (k + 1) * d := by rw [Nat.add_mul, one_mul]; omega
      have h2 : (k + 1) * d ≤ Ls.length * d := Nat.mul_le_mul_right d hk
      omega
    have hsum_all : (A *ᵥ fun var => (x var : ℤ)) ⟨k * d + j.val, hkd_lt⟩ =
        ∑ var ∈ S0 ∪ SK, A ⟨k * d + j.val, hkd_lt⟩ var * (x var : ℤ) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun var _ hnot => ?_
      simp only [Finset.mem_union, S0, SK, Finset.mem_filter, Finset.mem_univ, true_and,
        not_or] at hnot
      have hA0 : A ⟨k * d + j.val, hkd_lt⟩ var = 0 := by
        dsimp only [A]
        simp only [hd, ↓reduceDIte, hdiv, hk, hnot.1]
        have hn2 : ¬ (offs ⟨k + 1, Nat.succ_lt_succ hk⟩ ≤ var.val ∧
            var.val - offs ⟨k + 1, Nat.succ_lt_succ hk⟩ < Ls[k].periods.length) := hnot.2
        simp only [hn2, ↓reduceDIte]
      rw [hA0, zero_mul]
    rw [hsum_all, Finset.sum_union hdisj, sub_eq_add_neg]
    congr 1
    · symm
      refine Finset.sum_bij (fun r _ => ⟨r.val, lt_of_lt_of_le r.isLt hL0_le⟩)
        (fun r _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩)
        (fun r₁ _ r₂ _ h => Fin.ext (congrArg (fun z : Fin totalVars => z.val) h))
        (fun var hvar => ⟨⟨var.val, (Finset.mem_filter.mp hvar).2⟩, Finset.mem_univ _, rfl⟩)
        (fun r _ => ?_)
      dsimp only [A]
      have hj_eq : (⟨(k * d + j.val) % d, Nat.mod_lt _ (Nat.pos_of_ne_zero hd)⟩ : Fin d) = j :=
        Fin.ext hmod
      simp only [hd, ↓reduceDIte, hdiv, hk, r.isLt, hj_eq]
      rw [mul_comm]
    · rw [← Finset.sum_neg_distrib]
      symm
      refine Finset.sum_bij
        (fun r _ => ⟨offK + r.val, lt_of_lt_of_le (Nat.add_lt_add_left r.isLt _) (hoff_end k hk)⟩)
        (fun r _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _, by
          rw [Nat.add_sub_cancel_left]; exact r.isLt⟩)
        (fun r₁ _ r₂ _ h => Fin.ext (by
          have := congrArg (fun z : Fin totalVars => z.val) h; dsimp at this; omega))
        (fun var hvar => ?_)
        (fun r _ => ?_)
      · have hv := (Finset.mem_filter.mp hvar).2
        refine ⟨⟨var.val - offK, hv.2⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
      · have hA_val : A ⟨k * d + j.val, hkd_lt⟩
            ⟨offK + r.val, lt_of_lt_of_le (Nat.add_lt_add_left r.isLt _) (hoff_end k hk)⟩ =
            -(Ls[k].periods[r.val] j : ℤ) := by
          dsimp only [A]
          have hj_eq : (⟨(k * d + j.val) % d, Nat.mod_lt _ (Nat.pos_of_ne_zero hd)⟩ : Fin d) = j :=
            Fin.ext hmod
          have hnot0 : ¬ (offK + r.val < L₀.periods.length) := by omega
          simp only [hd, ↓reduceDIte, hj_eq, hnot0]
          generalize (k * d + j.val) / d = k' at hdiv ⊢
          subst hdiv
          have hcond : offs ⟨k' + 1, Nat.succ_lt_succ hk⟩ ≤ offK + r.val ∧
              offK + r.val - offs ⟨k' + 1, Nat.succ_lt_succ hk⟩ < Ls[k'].periods.length :=
            ⟨Nat.le_add_right _ _, by rw [Nat.add_sub_cancel_left]; exact r.isLt⟩
          simp only [hk, ↓reduceDIte, hcond, and_self]
          have hfin : (⟨offK + r.val - offs ⟨k' + 1, Nat.succ_lt_succ hk⟩, hcond.2⟩ :
              Fin Ls[k'].periods.length) = r :=
            Fin.ext (Nat.add_sub_cancel_left _ _)
          congr 2
          exact congrFun (congrArg (fun idx : Fin Ls[k'].periods.length => Ls[k'].periods[idx.val])
            hfin) j
        rw [hA_val]; ring
  constructor
  · intro v hsome
    dsimp only [decideLinearListInterWitness] at hsome
    cases hsol : decideNatLinearSystem A c with
    | none => rw [hsol] at hsome; cases hsome
    | some x =>
      rw [hsol] at hsome
      injection hsome with hv_eq
      subst hv_eq
      have hAx : A *ᵥ (fun var => (x var : ℤ)) = c :=
        (decideNatLinearSystem_spec A c).1 x hsol
      let cs₀ : List ℕ := List.ofFn fun r : Fin L₀.periods.length =>
        x ⟨r.val, lt_of_lt_of_le r.isLt hL0_le⟩
      refine ⟨⟨cs₀, by simp [cs₀], rfl⟩, fun L hL => ?_⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hL
      let csK : List ℕ := List.ofFn fun r : Fin Ls[k].periods.length =>
        x ⟨offs ⟨k + 1, Nat.succ_lt_succ hk⟩ + r.val,
          lt_of_lt_of_le (Nat.add_lt_add_left r.isLt _) (hoff_end k hk)⟩
      refine ⟨csK, by simp [csK], ?_⟩
      ext j
      have hd : d ≠ 0 := fun h0 => Nat.not_lt_zero j.val (h0 ▸ j.isLt)
      have hdiv : (k * d + j.val) / d = k := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pos_of_ne_zero hd),
          Nat.div_eq_of_lt j.isLt, Nat.zero_add]
      have hmod : (k * d + j.val) % d = j.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
      have hrow := hrow_eval x k hk j
      have hc_row : c ⟨k * d + j.val, by
          have h1 : k * d + j.val < (k + 1) * d := by rw [Nat.add_mul, one_mul]; omega
          have h2 : (k + 1) * d ≤ Ls.length * d := Nat.mul_le_mul_right d hk
          omega⟩ = (Ls[k].base j : ℤ) - (L₀.base j : ℤ) := by
        dsimp only [c]
        have hj_eq : (⟨(k * d + j.val) % d, Nat.mod_lt _ (Nat.pos_of_ne_zero hd)⟩ : Fin d) = j :=
          Fin.ext hmod
        simp only [hd, ↓reduceDIte, hdiv, hk, hj_eq]
      have hEq := (congrFun hAx ⟨k * d + j.val, by
          have h1 : k * d + j.val < (k + 1) * d := by rw [Nat.add_mul, one_mul]; omega
          have h2 : (k + 1) * d ≤ Ls.length * d := Nat.mul_le_mul_right d hk
          omega⟩).symm.trans hrow
      rw [hc_row] at hEq
      rw [linearComb_eq_sum L₀.periods cs₀ (by simp [cs₀]),
        linearComb_eq_sum Ls[k].periods csK (by simp [csK])]
      have hz : ((L₀.base j + ∑ r : Fin L₀.periods.length,
          cs₀[r.val]'(by simp [cs₀]) * L₀.periods[r.val] j : ℕ) : ℤ) =
          ((Ls[k].base j + ∑ r : Fin Ls[k].periods.length,
          csK[r.val]'(by simp [csK]) * Ls[k].periods[r.val] j : ℕ) : ℤ) := by
        simp only [cs₀, csK, List.getElem_ofFn, Nat.cast_add, Nat.cast_sum, Nat.cast_mul]
        linarith
      exact_mod_cast hz
  · rintro ⟨v, ⟨cs₀, hlen₀, hv₀⟩, hLs⟩
    have hex_cs : ∀ k : Fin Ls.length, ∃ cs : List ℕ, cs.length = Ls[k.val].periods.length ∧
        v = fun j => Ls[k.val].base j + linearComb Ls[k.val].periods cs j :=
      fun k => hLs Ls[k.val] (List.getElem_mem k.isLt)
    choose csK hlenK hvK using hex_cs
    -- Assemble flat coefficient vector `x : Fin totalVars → ℕ` by concatenating `cs₀ :: csK`!
    let flatList : List ℕ := cs₀ ++ (List.ofFn csK).flatten
    have hflat_len : flatList.length = totalVars := by
      have hlen_fn : ∀ (M : List (LinearRep d)) (f : Fin M.length → List ℕ),
          (∀ k, (f k).length = M[k.val].periods.length) →
          (List.ofFn f).flatten.length = (M.map fun L => L.periods.length).sum := by
        intro M
        induction M with
        | nil => intro f _; simp
        | cons L rest ih =>
          intro f hf
          simp only [List.ofFn_succ, List.flatten_cons, List.length_append, List.map_cons,
            List.sum_cons]
          have h0 : (f 0).length = L.periods.length := by simpa using hf 0
          rw [h0, ih (fun k => f k.succ) (fun k => hf k.succ)]
      simp only [flatList, List.length_append, hlen₀, totalVars, allL, List.map_cons, List.sum_cons]
      rw [hlen_fn Ls csK hlenK]
    -- Helper: indexing into `flatList` at block `k + 1` recovers `csK k`!
    have hflat_get_0 : ∀ r : Fin L₀.periods.length,
        flatList[r.val]'(by omega) = cs₀[r.val]'(by omega) := fun r => by
      simp only [flatList, List.getElem_append_left (by omega : r.val < cs₀.length)]
    have hflat_get_K : ∀ (k : Fin Ls.length) (r : Fin Ls[k.val].periods.length),
        flatList[offs ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ + r.val]'(by
          have := hoff_end k.val k.isLt; omega) =
        (csK k)[r.val]'(by rw [hlenK k]; exact r.isLt) := by
      intro k r
      have hgen : ∀ (M : List (LinearRep d)) (f : Fin M.length → List ℕ)
          (hf : ∀ i, (f i).length = M[i.val].periods.length)
          (i : Fin M.length) (r' : Fin M[i.val].periods.length),
          ((List.ofFn f).flatten)[((M.take i.val).map fun L => L.periods.length).sum + r'.val]'(by
            have h1 := take_map_length_le M i.val i.isLt
            have h2 : (List.ofFn f).flatten.length = (M.map fun L => L.periods.length).sum := by
              clear h1 i r'
              induction M with
              | nil => simp
              | cons L rest ih =>
                have h0 : (f 0).length = L.periods.length := by simpa using hf 0
                simp only [List.ofFn_succ, List.flatten_cons, List.length_append, List.map_cons,
                  List.sum_cons, h0]
                rw [ih (fun j => f j.succ) (fun j => hf j.succ)]
            omega) = (f i)[r'.val]'(by rw [hf i]; exact r'.isLt) := by
        intro M
        induction M with
        | nil => intro _ _ i; exact Fin.elim0 i
        | cons L rest ih =>
          intro f hf i r'
          have h0 : (f 0).length = L.periods.length := by simpa using hf 0
          cases i using Fin.cases with
          | zero =>
            simp only [Fin.val_zero, List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add,
              List.ofFn_succ, List.flatten_cons]
            rw [List.getElem_append_left (by rw [h0]; exact r'.isLt)]
          | succ i =>
            simp only [Fin.val_succ, List.take_succ_cons, List.map_cons, List.sum_cons,
              List.ofFn_succ, List.flatten_cons]
            have hge : (f 0).length ≤ L.periods.length +
                ((rest.take i.val).map fun L => L.periods.length).sum + r'.val := by
              rw [h0]; omega
            rw [List.getElem_append_right hge]
            have hsub : L.periods.length +
                ((rest.take i.val).map fun L => L.periods.length).sum + r'.val - (f 0).length =
                ((rest.take i.val).map fun L => L.periods.length).sum + r'.val := by
              rw [h0]; omega
            simp only [hsub]
            exact ih (fun j => f j.succ) (fun j => hf j.succ) i r'
      have hge : cs₀.length ≤ offs ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ + r.val := by
        have := hoff_ge k.val k.isLt; omega
      simp only [flatList, List.getElem_append_right hge]
      have hsub : offs ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ + r.val - cs₀.length =
          ((Ls.take k.val).map fun L => L.periods.length).sum + r.val := by
        simp only [offs, allL, List.take_succ_cons, List.map_cons, List.sum_cons, hlen₀]; omega
      simp only [hsub]
      exact hgen Ls csK hlenK k r
    let x : Fin totalVars → ℕ := fun var => flatList[var.val]'(by omega)
    have hAx : A *ᵥ (fun var => (x var : ℤ)) = c := by
      ext eq
      by_cases hd : d = 0
      · simp only [A, c, hd, ↓reduceDIte, Matrix.mulVec, dotProduct, zero_mul,
          Finset.sum_const_zero]
      · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
        let k : ℕ := eq.val / d
        let j : Fin d := ⟨eq.val % d, Nat.mod_lt _ hd_pos⟩
        have hk : k < Ls.length := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact eq.isLt)
        have hkd_lt : k * d + j.val < eqCount := by
          have h1 : k * d + j.val < (k + 1) * d := by rw [Nat.add_mul, one_mul]; omega
          have h2 : (k + 1) * d ≤ Ls.length * d := Nat.mul_le_mul_right d hk
          omega
        have heq_eq : eq = ⟨k * d + j.val, hkd_lt⟩ := Fin.ext (by
          dsimp only [k, j]; rw [mul_comm, Nat.div_add_mod])
        rw [heq_eq, hrow_eval x k hk j]
        have hc_row : c ⟨k * d + j.val, hkd_lt⟩ = (Ls[k].base j : ℤ) - (L₀.base j : ℤ) := by
          dsimp only [c]
          have hdiv : (k * d + j.val) / d = k := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd_pos,
              Nat.div_eq_of_lt j.isLt, Nat.zero_add]
          have hmod : (k * d + j.val) % d = j.val := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
          have hj_eq : (⟨(k * d + j.val) % d, Nat.mod_lt _ hd_pos⟩ : Fin d) = j := Fin.ext hmod
          simp only [hd, ↓reduceDIte, hdiv, hk, hj_eq]
        rw [hc_row]
        have hv_eq := congrFun (hv₀.symm.trans (hvK ⟨k, hk⟩)) j
        rw [linearComb_eq_sum L₀.periods cs₀ hlen₀,
          linearComb_eq_sum Ls[k].periods (csK ⟨k, hk⟩) (hlenK ⟨k, hk⟩)] at hv_eq
        have hz : ((L₀.base j + ∑ r : Fin L₀.periods.length,
            cs₀[r.val]'(by omega) * L₀.periods[r.val] j : ℕ) : ℤ) =
            ((Ls[k].base j + ∑ r : Fin Ls[k].periods.length,
            (csK ⟨k, hk⟩)[r.val]'(by rw [hlenK ⟨k, hk⟩]; exact r.isLt) *
              Ls[k].periods[r.val] j : ℕ) : ℤ) := by exact_mod_cast hv_eq
        push_cast at hz
        have hs0 : ∑ r : Fin L₀.periods.length,
            (x ⟨r.val, lt_of_lt_of_le r.isLt hL0_le⟩ : ℤ) * (L₀.periods[r.val] j : ℤ) =
            ∑ r : Fin L₀.periods.length,
            (cs₀[r.val]'(by omega) : ℤ) * (L₀.periods[r.val] j : ℤ) :=
          Finset.sum_congr rfl fun r _ => by simp only [x, hflat_get_0 r]
        have hsK : ∑ r : Fin Ls[k].periods.length,
            (x ⟨offs ⟨k + 1, Nat.succ_lt_succ hk⟩ + r.val,
              lt_of_lt_of_le (Nat.add_lt_add_left r.isLt _) (hoff_end k hk)⟩ : ℤ) *
            (Ls[k].periods[r.val] j : ℤ) =
            ∑ r : Fin Ls[k].periods.length,
            ((csK ⟨k, hk⟩)[r.val]'(by rw [hlenK ⟨k, hk⟩]; exact r.isLt) : ℤ) *
            (Ls[k].periods[r.val] j : ℤ) :=
          Finset.sum_congr rfl fun r _ => by simp only [x, hflat_get_K ⟨k, hk⟩ r]
        rw [hs0, hsK]; linarith
    obtain ⟨x_found, hx_found⟩ := (decideNatLinearSystem_spec A c).2 ⟨x, hAx⟩
    dsimp only [decideLinearListInterWitness]
    rw [hx_found]
    exact ⟨_, rfl⟩

/-- Finite Cartesian product of a list of lists. -/
private def listProduct {α : Type*} : List (List α) → List (List α)
  | [] => [[]]
  | xs :: xss => xs.flatMap fun x => (listProduct xss).map fun rest => x :: rest

private theorem mem_listProduct {α : Type*} :
    ∀ {xss : List (List α)} {ys : List α},
      ys ∈ listProduct xss ↔ ∃ hlen : ys.length = xss.length,
        ∀ (i : ℕ) (h : i < xss.length), ys[i]'(hlen ▸ h) ∈ xss[i]
  | [], ys => by
    cases ys <;> simp [listProduct]
  | xs :: xss, ys => by
    simp only [listProduct, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨x, hx, rest, hrest, rfl⟩
      obtain ⟨hlen, hall⟩ := (mem_listProduct (xss := xss)).mp hrest
      refine ⟨by simp [hlen], fun i hi => ?_⟩
      cases i with
      | zero => simpa using hx
      | succ i => simpa using hall i (by simpa using hi)
    · rintro ⟨hlen, hall⟩
      cases ys with
      | nil => simp at hlen
      | cons y rest =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        refine ⟨y, by simpa using hall 0 (Nat.succ_pos _), rest,
          (mem_listProduct (xss := xss)).mpr ⟨hlen, fun i hi => by
            simpa using hall (i + 1) (Nat.succ_lt_succ hi)⟩, rfl⟩

/-- Effective witness / emptiness test for the intersection of a non-empty list of semilinear
presentations `S₀ :: Ss`. -/
def decideSemilinearInterWitness {d : ℕ} (S₀ : SemilinearRep d) (Ss : List (SemilinearRep d)) :
    Option (Fin d → ℕ) :=
  S₀.findSome? fun L₀ =>
    (listProduct Ss).findSome? fun Ls => decideLinearListInterWitness L₀ Ls

/-- Soundness and completeness of `decideSemilinearInterWitness`. -/
theorem decideSemilinearInterWitness_spec {d : ℕ}
    (S₀ : SemilinearRep d) (Ss : List (SemilinearRep d)) :
    (∀ v, decideSemilinearInterWitness S₀ Ss = some v →
      v ∈ S₀.toSet ∧ ∀ S ∈ Ss, v ∈ S.toSet) ∧
    ((∃ v, v ∈ S₀.toSet ∧ ∀ S ∈ Ss, v ∈ S.toSet) →
      ∃ v, decideSemilinearInterWitness S₀ Ss = some v) := by
  constructor
  · intro v hsome
    obtain ⟨L₀, hL₀, hres1⟩ := List.exists_of_findSome?_eq_some hsome
    obtain ⟨Ls, hLs, hres2⟩ := List.exists_of_findSome?_eq_some hres1
    obtain ⟨hv0, hvLs⟩ := (decideLinearListInterWitness_spec L₀ Ls).1 v hres2
    obtain ⟨hlen, hall⟩ := mem_listProduct.mp hLs
    refine ⟨⟨L₀, hL₀, hv0⟩, fun S hS => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hS
    exact ⟨Ls[i]'(by omega), hall i hi, hvLs _ (List.getElem_mem _)⟩
  · rintro ⟨v, ⟨L₀, hL₀, hv0⟩, hvSs⟩
    have hex_L : ∀ i : Fin Ss.length, ∃ L ∈ Ss[i.val], v ∈ L.toSet :=
      fun i => hvSs Ss[i.val] (List.getElem_mem i.isLt)
    choose Lf hLf_mem hvLf using hex_L
    let Ls : List (LinearRep d) := List.ofFn Lf
    have hLs_mem : Ls ∈ listProduct Ss :=
      mem_listProduct.mpr ⟨by simp [Ls], fun i hi => by
        simp only [Ls, List.getElem_ofFn]; exact hLf_mem ⟨i, hi⟩⟩
    have hvLs : ∀ L ∈ Ls, v ∈ L.toSet := by
      intro L hL
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hL
      simp only [Ls, List.getElem_ofFn]
      exact hvLf ⟨i, by simpa [Ls] using hi⟩
    obtain ⟨w, hw⟩ := (decideLinearListInterWitness_spec L₀ Ls).2 ⟨v, hv0, hvLs⟩
    cases hres : decideSemilinearInterWitness S₀ Ss with
    | some u => exact ⟨u, rfl⟩
    | none =>
      exfalso
      have h1 := List.findSome?_eq_none_iff.mp hres L₀ hL₀
      have h2 := List.findSome?_eq_none_iff.mp h1 Ls hLs_mem
      rw [hw] at h2; cases h2

end Papers.arxiv_2302_13116
