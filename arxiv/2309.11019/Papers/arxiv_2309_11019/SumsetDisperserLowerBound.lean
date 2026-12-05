module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eshan Chattopadhyay, Jesse Goodman, Mohit
   Gurumukhani, "Extractors for Polynomial Sources over $\mathbb{F}_2$", arXiv:2309.11019,
   https://arxiv.org/abs/2309.11019. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Papers.arxiv_2309_11019.Defs
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Dimension
import CslibFrontier.Foundations.Data.BitString.AffineSubspace
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.BitString.LinearEquiv
import CslibFrontier.Foundations.Data.BitString.ZModSpace
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2309_11019.AffineLowerBound

/-!
# Section 5.3: Sumset Disperser Lower Bounds for Quadratic NOBF Sources

This module formalizes Section 5.3 of arXiv:2309.11019 (`sections/impossibility.tex:149-308`):

## Main results

* `prop_poly_map_sumset_is_affine` (`prop:poly-map-sumset-is-affine`,
  `sections/impossibility.tex:181`): if a quadratic map `P : 𝔽₂ⁿ → 𝔽₂ᵗ` satisfies
  `P(a) + P(b) = P(a + b) + y` on `A × B`, then it does so on affine subspaces `U ⊇ A`, `V ⊇ B`.
* `prop_random_poly_map_no_affine_sumset` (`prop:random-poly-map-no-affine-sumset`,
  `sections/impossibility.tex:176`): there exists a quadratic map `P : 𝔽₂ⁿ → 𝔽₂ᵗ` avoiding
  `P(u) + P(v) = P(u + v) + y` on all pairs of affine subspaces of dimension `≥ 8 n / t`.
* `prop_quadratic_nobf_no_sumset_general` (`prop:quadratic-nobf-no-sumset-general`,
  `sections/impossibility.tex:163`) and `thm_quadratic_nobf_sumset_disperser_lower_bound`
  (`thm:quadratic-nobf-sumset-disperser-lower-bound`, `sections/impossibility.tex:155`):
  quadratic polynomial NOBF sources of min-entropy `n - c₂ n / log n` containing no sumset
  `A + B` with `|A|, |B| ≥ n ^ c₁`.
-/

public section

namespace Papers.arxiv_2309_11019

open Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF Finset Module
open scoped BigOperators ENNReal NNReal

/-- The symmetric bilinear form `B_p(a, b) = p(0) + p(a) + p(b) + p(a + b)` associated with a
Boolean function `p : BitString n → ZMod 2`. -/
private def quadBilin {n : ℕ} (p : BitString n → ZMod 2) (a b : BitString n) : ZMod 2 :=
  p 0 + p a + p b + p (a + b)

/-- Over `ZMod 2`, `bitVal` is additive. -/
private theorem bitVal_add_zmod2 (a b : Bool) :
    bitVal (ZMod 2) (a + b) = bitVal (ZMod 2) a + bitVal (ZMod 2) b := by
  simp only [← bitEquiv_symm_apply, map_add]

/-- Over `ZMod 2`, `x + x = 0`. -/
private theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

/-- For any quadratic Boolean function `p ∈ lowDegree (ZMod 2) (Fin n) 2` and any `x, a, b`,
the second-order finite difference `p(x) + p(x + a) + p(x + b) + p(x + a + b)` is constant in `x`
and equals `quadBilin p a b`. -/
private theorem quad_second_diff_eq {n : ℕ} {p : BitString n → ZMod 2}
    (hp : p ∈ lowDegree (ZMod 2) (Fin n) 2) (x a b : BitString n) :
    p x + p (x + a) + p (x + b) + p (x + a + b) = quadBilin p a b := by
  induction hp using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨S, hS, rfl⟩ := hg
    have hSle : #S ≤ 2 := hS
    have hcard : #S = 0 ∨ #S = 1 ∨ #S = 2 := by omega
    rcases hcard with h0 | h1 | h2
    · rw [Finset.card_eq_zero.mp h0]
      simp only [quadBilin, monomial_empty, Pi.one_apply]
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
      simp only [quadBilin, monomial_singleton, Pi.add_apply, Pi.zero_apply, Bool.zero_eq_false,
        bitVal_add_zmod2, bitVal_false]
      have h2x := zmod2_add_self (bitVal (ZMod 2) (x i))
      linear_combination 2 * h2x
    · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp h2
      have hmon (u : BitString n) :
          monomial (ZMod 2) {i, j} u = bitVal (ZMod 2) (u i) * bitVal (ZMod 2) (u j) := by
        simp [monomial, Finset.prod_pair hij]
      simp only [quadBilin, hmon, Pi.add_apply, Pi.zero_apply, Bool.zero_eq_false,
        bitVal_add_zmod2, bitVal_false, mul_zero]
      set xi := bitVal (ZMod 2) (x i)
      set xj := bitVal (ZMod 2) (x j)
      set ai := bitVal (ZMod 2) (a i)
      set aj := bitVal (ZMod 2) (a j)
      set bi := bitVal (ZMod 2) (b i)
      set bj := bitVal (ZMod 2) (b j)
      have h2_1 := zmod2_add_self (xi * xj)
      have h2_2 := zmod2_add_self (xi * aj)
      have h2_3 := zmod2_add_self (xi * bj)
      have h2_4 := zmod2_add_self (ai * xj)
      have h2_5 := zmod2_add_self (bi * xj)
      linear_combination 2 * h2_1 + h2_2 + h2_3 + h2_4 + h2_5
  | zero => simp [quadBilin]
  | add g₁ g₂ _ _ ih₁ ih₂ =>
    simp only [quadBilin, Pi.add_apply] at ih₁ ih₂ ⊢
    linear_combination ih₁ + ih₂
  | smul c g _ ih =>
    simp only [quadBilin, Pi.smul_apply, smul_eq_mul] at ih ⊢
    linear_combination c * ih

/-- Directional derivative of a quadratic function `p ∈ lowDegree (ZMod 2) (Fin n) 2` is affine:
`D_a p (x + y + z) = D_a p x + D_a p y + D_a p z`. -/
private theorem quad_directionalDerivative_affine {n : ℕ} {p : BitString n → ZMod 2}
    (hp : p ∈ lowDegree (ZMod 2) (Fin n) 2) (a x y z : BitString n) :
    (p (x + y + z) + p (x + y + z + a)) =
      (p x + p (x + a)) + (p y + p (y + a)) + (p z + p (z + a)) := by
  have h1 := quad_second_diff_eq hp x (y + z) a
  have h2 := quad_second_diff_eq hp y z a
  have h3 := quad_second_diff_eq hp 0 y a
  have h4 := quad_second_diff_eq hp 0 z a
  have h5 := quad_second_diff_eq hp 0 (y + z) a
  -- Actually `quadBilin p (y + z) a = quadBilin p y a + quadBilin p z a`:
  have hadd_bilin : quadBilin p (y + z) a = quadBilin p y a + quadBilin p z a := by
    have ha1 := quad_second_diff_eq hp y z a
    simp only [quadBilin] at ha1 ⊢
    have h2py := zmod2_add_self (p y)
    have h2pya := zmod2_add_self (p (y + a))
    linear_combination ha1 - h2py - h2pya
  have hxz : x + (y + z) = x + y + z := by abel
  rw [hxz] at h1
  have h2px := zmod2_add_self (p x)
  have h2pxa := zmod2_add_self (p (x + a))
  have h2p0 := zmod2_add_self (p 0)
  have h2pa := zmod2_add_self (p a)
  simp only [quadBilin] at h1 hadd_bilin
  linear_combination h1 + hadd_bilin - h2px - h2pxa + h2p0 + h2pa

/-- Shift identity for quadratic functions: for `p ∈ lowDegree (ZMod 2) (Fin n) 2` and any
`g, u, v : BitString n`,
`p (g + u) + p (g + v) + p (g + u + v) = p u + p v + p (u + v) + (p g + p 0)`. -/
private theorem quad_shift_sum_identity {n : ℕ} {p : BitString n → ZMod 2}
    (hp : p ∈ lowDegree (ZMod 2) (Fin n) 2) (g u v : BitString n) :
    p (g + u) + p (g + v) + p (g + u + v) = p u + p v + p (u + v) + (p g + p 0) := by
  have h := quad_directionalDerivative_affine hp g u v 0
  have h1 : u + v + 0 = u + v := add_zero _
  have h2 : u + v + g = g + u + v := by abel
  have h3 : u + g = g + u := add_comm _ _
  have h4 : v + g = g + v := add_comm _ _
  have h5 : (0 : BitString n) + g = g := zero_add _
  rw [h1, h2, h3, h4, h5] at h
  have h2gu := zmod2_add_self (p (g + u))
  have h2gv := zmod2_add_self (p (g + v))
  have h2uv := zmod2_add_self (p (u + v))
  linear_combination h + h2gu + h2gv - h2uv

/-- Any subset of `BitString n` closed under triple sums `x + y + z` is the carrier of an affine
subspace over `Bool`. -/
private theorem exists_affineSubspace_of_closed_triple_add {n : ℕ} (S : Set (BitString n))
    (hclosed : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + y + z ∈ S) :
    ∃ U : AffineSubspace Bool (BitString n), (U : Set (BitString n)) = S := by
  by_cases hne : S.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    let W : Submodule Bool (BitString n) :=
      { carrier := {v | x₀ + v ∈ S}
        zero_mem' := by simpa only [Set.mem_ofPred_eq, add_zero] using hx₀
        add_mem' := fun {u v} hu hv ↦ by
          simp only [Set.mem_ofPred_eq] at hu hv ⊢
          have h := hclosed (x₀ + u) hu x₀ hx₀ (x₀ + v) hv
          have heq : (x₀ + u) + x₀ + (x₀ + v) = x₀ + (u + v) := by
            calc (x₀ + u) + x₀ + (x₀ + v) = (x₀ + x₀) + x₀ + (u + v) := by abel
              _ = x₀ + (u + v) := by rw [BitString.add_self, zero_add]
          rwa [heq] at h
        smul_mem' := fun c {v} hv ↦ by
          cases c
          · change x₀ + false • v ∈ S
            rw [← Bool.zero_eq_false, zero_smul, add_zero]
            exact hx₀
          · have hone : (true : Bool) • v = v :=
              funext fun i ↦ by simp [Pi.smul_apply, smul_eq_mul, Bool.mul_eq_and]
            change x₀ + true • v ∈ S
            rw [hone]
            exact hv }
    refine ⟨AffineSubspace.mk' x₀ W, ?_⟩
    ext x
    have hneg : -x₀ = x₀ := funext fun j ↦ by simp only [Pi.neg_apply]; cases x₀ j <;> rfl
    simp only [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, sub_eq_add_neg, hneg]
    change x₀ + (x + x₀) ∈ S ↔ x ∈ S
    have heq : x₀ + (x + x₀) = x := by
      calc x₀ + (x + x₀) = (x₀ + x₀) + x := by abel
        _ = x := by rw [BitString.add_self, zero_add]
    rw [heq]
  · refine ⟨⊥, ?_⟩
    ext x
    simp [Set.not_nonempty_iff_eq_empty.mp hne]

/-- **Claim 5.13** (`prop:poly-map-sumset-is-affine`, `sections/impossibility.tex:181-183`):
if a degree-`≤ 2` map `P = (p₁, …, p_t) : 𝔽₂ⁿ → 𝔽₂ᵗ` satisfies `P(a) + P(b) = P(a + b) + y` for
all `a ∈ A, b ∈ B`, then there exist affine subspaces `U, V ⊆ 𝔽₂ⁿ` containing `A, B` respectively
(in particular `|U| ≥ |A|` and `|V| ≥ |B|`) such that `P(u) + P(v) = P(u + v) + y` for all
`u ∈ U, v ∈ V`. -/
theorem prop_poly_map_sumset_is_affine {n t : ℕ}
    (P : Fin t → BitString n → ZMod 2)
    (hP : ∀ i : Fin t, P i ∈ lowDegree (ZMod 2) (Fin n) 2)
    (y : Fin t → ZMod 2) (A B : Finset (BitString n))
    (hAB : ∀ a ∈ A, ∀ b ∈ B, ∀ i : Fin t, P i a + P i b = P i (a + b) + y i) :
    ∃ U V : AffineSubspace Bool (BitString n),
      (A : Set (BitString n)) ⊆ (U : Set (BitString n)) ∧
      (B : Set (BitString n)) ⊆ (V : Set (BitString n)) ∧
      (∀ u ∈ U, ∀ v ∈ V, ∀ i : Fin t, P i u + P i v = P i (u + v) + y i) := by
  let Vset : Set (BitString n) :=
    {v | ∀ a ∈ A, ∀ i : Fin t, P i a + P i v = P i (a + v) + y i}
  let Uset : Set (BitString n) :=
    {u | ∀ v ∈ Vset, ∀ i : Fin t, P i u + P i v = P i (u + v) + y i}
  have hclosed_ann (T : Set (BitString n)) :
      ∀ x ∈ {z | ∀ w ∈ T, ∀ i : Fin t, P i w + P i z = P i (w + z) + y i},
      ∀ z₁ ∈ {z | ∀ w ∈ T, ∀ i : Fin t, P i w + P i z = P i (w + z) + y i},
      ∀ z₂ ∈ {z | ∀ w ∈ T, ∀ i : Fin t, P i w + P i z = P i (w + z) + y i},
      x + z₁ + z₂ ∈ {z | ∀ w ∈ T, ∀ i : Fin t, P i w + P i z = P i (w + z) + y i} := by
    intro x hx z₁ hz₁ z₂ hz₂ w hw i
    have haff := quad_directionalDerivative_affine (hP i) w x z₁ z₂
    have hcomm (u : BitString n) : u + w = w + u := add_comm u w
    rw [hcomm, hcomm x, hcomm z₁, hcomm z₂] at haff
    have hx' := hx w hw i
    have hz₁' := hz₁ w hw i
    have hz₂' := hz₂ w hw i
    have h2pw := zmod2_add_self (P i w)
    have h2yi := zmod2_add_self (y i)
    have h2pwx := zmod2_add_self (P i (w + x))
    have h2pwz1 := zmod2_add_self (P i (w + z₁))
    have h2pwz2 := zmod2_add_self (P i (w + z₂))
    have h2pwxyz := zmod2_add_self (P i (w + (x + z₁ + z₂)))
    linear_combination haff + hx' + hz₁' + hz₂' - h2pwxyz - h2pw + h2yi + h2pwx + h2pwz1 + h2pwz2
  have hV_closed : ∀ x ∈ Vset, ∀ z₁ ∈ Vset, ∀ z₂ ∈ Vset, x + z₁ + z₂ ∈ Vset :=
    hclosed_ann (A : Set (BitString n))
  have hU_closed : ∀ x ∈ Uset, ∀ z₁ ∈ Uset, ∀ z₂ ∈ Uset, x + z₁ + z₂ ∈ Uset := by
    intro x hx z₁ hz₁ z₂ hz₂ v hv i
    have h1 := hclosed_ann Vset x (fun w hw j ↦ by simpa [add_comm] using hx w hw j)
      z₁ (fun w hw j ↦ by simpa [add_comm] using hz₁ w hw j)
      z₂ (fun w hw j ↦ by simpa [add_comm] using hz₂ w hw j) v hv i
    simpa [add_comm] using h1
  obtain ⟨U, hU⟩ := exists_affineSubspace_of_closed_triple_add Uset hU_closed
  obtain ⟨V, hV⟩ := exists_affineSubspace_of_closed_triple_add Vset hV_closed
  refine ⟨U, V, ?_, ?_, ?_⟩
  · rw [hU]
    intro a ha v hv i
    exact hv a ha i
  · rw [hV]
    intro b hb a ha i
    exact hAB a ha b hb i
  · intro u hu v hv i
    have hu' : u ∈ Uset := hU ▸ hu
    have hv' : v ∈ Vset := hV ▸ hv
    exact hu' v hv' i

/-- If `P` satisfies `P(u) + P(v) = P(u + v) + y` on nonempty affine subspaces `U, V`, then the
bilinear form `quadBilin (P i)` vanishes identically on `U.direction × V.direction`. -/
private theorem quadBilin_eq_zero_of_affine_sumset {n t : ℕ}
    {P : Fin t → BitString n → ZMod 2}
    (hP : ∀ i : Fin t, P i ∈ lowDegree (ZMod 2) (Fin n) 2)
    {U V : AffineSubspace Bool (BitString n)}
    (hUne : (U : Set (BitString n)).Nonempty) (hVne : (V : Set (BitString n)).Nonempty)
    {y : Fin t → ZMod 2}
    (hUV : ∀ u ∈ U, ∀ v ∈ V, ∀ i : Fin t, P i u + P i v = P i (u + v) + y i)
    (i : Fin t) {a b : BitString n} (ha : a ∈ U.direction) (hb : b ∈ V.direction) :
    quadBilin (P i) a b = 0 := by
  obtain ⟨u₀, hu₀⟩ := hUne
  obtain ⟨v₀, hv₀⟩ := hVne
  have hu₁ : u₀ + a ∈ U := by
    simpa only [vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction ha hu₀
  have hv₁ : v₀ + b ∈ V := by
    simpa only [vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction hb hv₀
  have e00 := hUV u₀ hu₀ v₀ hv₀ i
  have e10 := hUV (u₀ + a) hu₁ v₀ hv₀ i
  have e01 := hUV u₀ hu₀ (v₀ + b) hv₁ i
  have e11 := hUV (u₀ + a) hu₁ (v₀ + b) hv₁ i
  have h2d := quad_second_diff_eq (hP i) (u₀ + v₀) a b
  have ha1 : u₀ + a + v₀ = u₀ + v₀ + a := by abel
  have ha2 : u₀ + (v₀ + b) = u₀ + v₀ + b := by abel
  have ha3 : u₀ + a + (v₀ + b) = u₀ + v₀ + a + b := by abel
  rw [ha1] at e10
  rw [ha2] at e01
  rw [ha3] at e11
  have h2y := zmod2_add_self (y i)
  have h2u0 := zmod2_add_self (P i u₀)
  have h2u1 := zmod2_add_self (P i (u₀ + a))
  have h2v0 := zmod2_add_self (P i v₀)
  have h2v1 := zmod2_add_self (P i (v₀ + b))
  linear_combination -h2d - e00 - e10 - e01 - e11 - h2y - h2y + h2u0 + h2u1 + h2v0 + h2v1

/-- Given a `Bool`-linear isomorphism `eV : BitString m ≃ₗ[Bool] V` onto a submodule
`V ≤ BitString n`, there is a `Bool`-linear projection `L : BitString n →ₗ[Bool] BitString m`
sending `(eV (Pi.single r true)).1 ↦ Pi.single r true`. -/
private theorem exists_linear_coord_map_of_equiv {n m : ℕ} {V : Submodule Bool (BitString n)}
    (eV : BitString m ≃ₗ[Bool] V) :
    ∃ L : BitString n →ₗ[Bool] BitString m,
      ∀ r : Fin m, L (eV (Pi.single r true)).1 = Pi.single r true := by
  obtain ⟨C, hVC⟩ := exists_isCompl_bool V
  let L : BitString n →ₗ[Bool] BitString m :=
    eV.symm.toLinearMap.comp (Submodule.projectionOnto V C hVC)
  refine ⟨L, fun r ↦ ?_⟩
  simp only [L, LinearMap.comp_apply]
  have hproj : Submodule.projectionOnto V C hVC (eV (Pi.single r true)).1 =
      eV (Pi.single r true) :=
    Submodule.projectionOnto_apply_left hVC (eV (Pi.single r true))
  rw [hproj, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

/-- For a subspace `W ≤ BitString n` of dimension `k`, the number of degree-`≤ 2` polynomials
`p ∈ lowDegree (ZMod 2) (Fin n) 2` whose bilinear form vanishes on `W × W` satisfies
`#{p | ∀ a ∈ W, ∀ b ∈ W, quadBilin p a b = 0} * 2 ^ k.choose 2 ≤ #(lowDegree 2)`. -/
private theorem card_quadBilin_vanish_diag {n k : ℕ}
    (W : Submodule Bool (BitString n)) (hW : finrank Bool W = k) :
    Nat.card {p : lowDegree (ZMod 2) (Fin n) 2 //
        ∀ a ∈ W, ∀ b ∈ W, quadBilin p.1 a b = 0} * 2 ^ k.choose 2 ≤
      Nat.card (lowDegree (ZMod 2) (Fin n) 2) := by
  classical
  let eW : BitString k ≃ₗ[Bool] W := linearEquivSubmoduleBool W hW
  let w : Fin k → BitString n := fun r ↦ (eW (Pi.single r true)).1
  obtain ⟨L, hL⟩ := exists_linear_coord_map_of_equiv eW
  let I := {e : Fin k × Fin k // e.1 < e.2}
  let Φ : lowDegree (ZMod 2) (Fin n) 2 →ₗ[ZMod 2] (I → ZMod 2) :=
    { toFun := fun p e ↦ quadBilin p.1 (w e.1.1) (w e.1.2)
      map_add' := fun p q ↦ by
        funext e; simp only [Submodule.coe_add, Pi.add_apply, quadBilin]; ring
      map_smul' := fun c p ↦ by
        funext e; simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, quadBilin,
          RingHom.id_apply]; ring }
  have hΦ_surj : Function.Surjective Φ := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    intro f _
    have hbasis (e₀ : I) : Pi.single e₀ (1 : ZMod 2) ∈ LinearMap.range Φ := by
      have hL_aff : IsAffine L := fun x y z ↦ by rw [map_add, map_add]
      have h1 : (fun x : BitString n ↦ bitVal (ZMod 2) (L x e₀.1.1)) ∈
          lowDegree (ZMod 2) (Fin n) 1 :=
        comp_affine_mem_lowDegree hL_aff (bitVal_mem_lowDegree e₀.1.1)
      have h2 : (fun x : BitString n ↦ bitVal (ZMod 2) (L x e₀.1.2)) ∈
          lowDegree (ZMod 2) (Fin n) 1 :=
        comp_affine_mem_lowDegree hL_aff (bitVal_mem_lowDegree e₀.1.2)
      let q : BitString n → ZMod 2 :=
        fun x ↦ bitVal (ZMod 2) (L x e₀.1.1) * bitVal (ZMod 2) (L x e₀.1.2)
      have hq : q ∈ lowDegree (ZMod 2) (Fin n) 2 := by
        change (fun x : BitString n ↦ bitVal (ZMod 2) (L x e₀.1.1)) *
            (fun x : BitString n ↦ bitVal (ZMod 2) (L x e₀.1.2)) ∈
          lowDegree (ZMod 2) (Fin n) (1 + 1)
        exact mul_mem_lowDegree h1 h2
      refine ⟨⟨q, hq⟩, ?_⟩
      funext e
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, quadBilin, q, w, map_zero, map_add,
        Pi.zero_apply, Bool.zero_eq_false, bitVal_false, mul_zero, zero_add, Pi.add_apply,
        bitVal_add_zmod2, hL]
      have hsingle (r j : Fin k) :
          bitVal (ZMod 2) ((Pi.single r true : BitString k) j) = if j = r then 1 else 0 := by
        by_cases hjr : j = r
        · subst hjr; simp
        · simp [Bool.zero_eq_false, hjr]
      simp only [hsingle]
      by_cases he : e = e₀
      · subst he
        have hne : e.1.2 ≠ e.1.1 := ne_of_gt e.2
        simp [hne, hne.symm]
      · rw [Pi.single_eq_of_ne he]
        have h1ne : ¬ (e₀.1.1 = e.1.1 ∧ e₀.1.2 = e.1.2) := fun ⟨h1, h2⟩ ↦
          he (Subtype.ext (Prod.ext h1.symm h2.symm))
        have h2ne : ¬ (e₀.1.1 = e.1.2 ∧ e₀.1.2 = e.1.1) := fun ⟨h1, h2⟩ ↦ by
          have := e.2; have := e₀.2; omega
        by_cases ha : e₀.1.1 = e.1.1 <;> by_cases hb : e₀.1.2 = e.1.2 <;>
          by_cases hc : e₀.1.1 = e.1.2 <;> by_cases hd : e₀.1.2 = e.1.1 <;>
          simp_all [zmod2_add_self]
    have hf : f = ∑ e : I, f e • Pi.single e (1 : ZMod 2) := by
      funext e
      rw [Finset.sum_apply, Finset.sum_eq_single e]
      · simp
      · intro e' _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
      · intro h; exact absurd (Finset.mem_univ e) h
    rw [hf]
    exact Submodule.sum_mem _ fun e _ ↦ Submodule.smul_mem _ _ (hbasis e)
  have hcard_I : Fintype.card I = k.choose 2 := by
    have hpair_min {a b : Fin k} (hab : a < b) (hne : ({a, b} : Finset (Fin k)).Nonempty) :
        ({a, b} : Finset (Fin k)).min' hne = a :=
      le_antisymm (Finset.min'_le ({a, b} : Finset (Fin k)) a (by simp))
        (Finset.le_min' ({a, b} : Finset (Fin k)) hne a fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact le_rfl
          · exact hab.le)
    have hpair_max {a b : Fin k} (hab : a < b) (hne : ({a, b} : Finset (Fin k)).Nonempty) :
        ({a, b} : Finset (Fin k)).max' hne = b :=
      le_antisymm
        (Finset.max'_le ({a, b} : Finset (Fin k)) hne b fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hab.le
          · exact le_rfl)
        (Finset.le_max' ({a, b} : Finset (Fin k)) b (by simp))
    let g : I ≃ {S : Finset (Fin k) // #S = 2} :=
      { toFun := fun e ↦ ⟨{e.1.1, e.1.2}, Finset.card_pair (ne_of_lt e.2)⟩
        invFun := fun S ↦
          let hne : S.1.Nonempty := Finset.card_pos.mp (by omega)
          let m₁ := S.1.min' hne
          let m₂ := S.1.max' hne
          ⟨(m₁, m₂), lt_of_le_of_ne (Finset.min'_le S.1 m₂ (Finset.max'_mem S.1 hne)) (by
            intro heq
            have hle : #S.1 ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
              have ha1 := Finset.min'_le S.1 a ha
              have ha2 := Finset.le_max' S.1 a ha
              have hb1 := Finset.min'_le S.1 b hb
              have hb2 := Finset.le_max' S.1 b hb
              exact le_antisymm (ha2.trans (heq.symm.le.trans hb1))
                (hb2.trans (heq.symm.le.trans ha1))
            omega)⟩
        left_inv := fun ⟨⟨a, b⟩, hab⟩ ↦ by
          apply Subtype.ext; apply Prod.ext
          · exact hpair_min hab (Finset.insert_nonempty _ _)
          · exact hpair_max hab (Finset.insert_nonempty _ _)
        right_inv := fun ⟨S, hS⟩ ↦ by
          apply Subtype.ext
          obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS
          rcases lt_or_gt_of_ne hab with hlt | hgt
          · change ({({a, b} : Finset (Fin k)).min' (Finset.insert_nonempty a {b}),
              ({a, b} : Finset (Fin k)).max' (Finset.insert_nonempty a {b})} :
              Finset (Fin k)) = {a, b}
            rw [hpair_min hlt, hpair_max hlt]
          · change ({({a, b} : Finset (Fin k)).min' (Finset.insert_nonempty a {b}),
              ({a, b} : Finset (Fin k)).max' (Finset.insert_nonempty a {b})} :
              Finset (Fin k)) = {a, b}
            have hcomm : ({a, b} : Finset (Fin k)) = {b, a} := Finset.pair_comm a b
            simp_rw [hcomm]
            rw [hpair_min hgt, hpair_max hgt] }
    rw [Fintype.card_congr g, Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun S : Finset (Fin k) ↦ #S = 2) =
        Finset.powersetCard 2 (Finset.univ : Finset (Fin k)) := by
      ext S; simp [Finset.mem_powersetCard]
    rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hrank := LinearMap.finrank_range_add_finrank_ker Φ
  rw [LinearMap.range_eq_top.mpr hΦ_surj, finrank_top, Module.finrank_pi, hcard_I] at hrank
  have hcard_ker : Fintype.card (LinearMap.ker Φ) * 2 ^ k.choose 2 =
      Fintype.card (lowDegree (ZMod 2) (Fin n) 2) := by
    have hc1 : Fintype.card (LinearMap.ker Φ) = 2 ^ finrank (ZMod 2) (LinearMap.ker Φ) := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card 2]
    have hc2 : Fintype.card (lowDegree (ZMod 2) (Fin n) 2) =
        2 ^ finrank (ZMod 2) (lowDegree (ZMod 2) (Fin n) 2) := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card 2]
    rw [hc1, hc2, ← pow_add, add_comm, hrank]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← hcard_ker]
  refine Nat.mul_le_mul_right _ ?_
  rw [Fintype.card_subtype]
  have hsub : (Finset.univ.filter fun p : lowDegree (ZMod 2) (Fin n) 2 ↦
      ∀ a ∈ W, ∀ b ∈ W, quadBilin p.1 a b = 0) ⊆
      Finset.univ.filter (fun p : lowDegree (ZMod 2) (Fin n) 2 ↦ p ∈ LinearMap.ker Φ) := by
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [LinearMap.mem_ker]
    funext e
    exact hp.2 (w e.1.1) (eW (Pi.single e.1.1 true)).2 (w e.1.2) (eW (Pi.single e.1.2 true)).2
  calc #(Finset.univ.filter fun p : lowDegree (ZMod 2) (Fin n) 2 ↦
          ∀ a ∈ W, ∀ b ∈ W, quadBilin p.1 a b = 0)
      ≤ #(Finset.univ.filter fun p : lowDegree (ZMod 2) (Fin n) 2 ↦ p ∈ LinearMap.ker Φ) :=
        Finset.card_le_card hsub
    _ = Fintype.card (LinearMap.ker Φ) := by
        rw [Fintype.card_subtype]

/-- For disjoint `k`-dimensional subspaces `S, T ≤ BitString n`, the number of degree-`≤ 2`
polynomials whose bilinear form vanishes on `S × T` satisfies
`#{p | ∀ a ∈ S, ∀ b ∈ T, quadBilin p a b = 0} * 2 ^ (k * k) ≤ #(lowDegree 2)`. -/
private theorem card_quadBilin_vanish_cross {n k : ℕ}
    (S T : Submodule Bool (BitString n)) (hS : finrank Bool S = k) (hT : finrank Bool T = k)
    (hdisj : Disjoint S T) :
    Nat.card {p : lowDegree (ZMod 2) (Fin n) 2 //
        ∀ a ∈ S, ∀ b ∈ T, quadBilin p.1 a b = 0} * 2 ^ (k * k) ≤
      Nat.card (lowDegree (ZMod 2) (Fin n) 2) := by
  classical
  let eS : BitString k ≃ₗ[Bool] S := linearEquivSubmoduleBool S hS
  let eT : BitString k ≃ₗ[Bool] T := linearEquivSubmoduleBool T hT
  let bS : Fin k → S := fun r ↦ eS (Pi.single r true)
  let bT : Fin k → T := fun c ↦ eT (Pi.single c true)
  have huniq : ∀ x : ↥(S ⊔ T), ∃! p : ↥S × ↥T, p.1.1 + p.2.1 = x.1 := by
    intro ⟨x, hx⟩
    obtain ⟨s, hs, t, ht, hst⟩ := Submodule.mem_sup.mp hx
    refine ⟨(⟨s, hs⟩, ⟨t, ht⟩), hst, ?_⟩
    rintro ⟨⟨s', hs'⟩, ⟨t', ht'⟩⟩ hst'
    have hdiff : s' + s = t' + t := by
      have h1 : s' + t' = s + t := hst'.trans hst.symm
      calc s' + s = (s' + t') + (s + t') := by
              rw [show (s' + t') + (s + t') = (s' + s) + (t' + t') by abel,
                BitString.add_self, add_zero]
        _ = (s + t) + (s + t') := by rw [h1]
        _ = t' + t := by
              rw [show (s + t) + (s + t') = (s + s) + (t' + t) by abel,
                BitString.add_self, zero_add]
    have hmemS : s' + s ∈ S := S.add_mem hs' hs
    have hmemT : s' + s ∈ T := hdiff ▸ T.add_mem ht' ht
    have h0 : s' + s = 0 := Submodule.disjoint_def.mp hdisj _ hmemS hmemT
    have hs_eq : s' = s := by
      calc s' = (s' + s) + s := by rw [add_assoc, BitString.add_self, add_zero]
        _ = s := by rw [h0, zero_add]
    have ht_eq : t' = t := by
      have h0' : t' + t = 0 := hdiff.symm.trans h0
      calc t' = (t' + t) + t := by rw [add_assoc, BitString.add_self, add_zero]
        _ = t := by rw [h0', zero_add]
    exact Prod.ext (Subtype.ext hs_eq) (Subtype.ext ht_eq)
  let eProd : (↥S × ↥T) ≃ₗ[Bool] ↥(S ⊔ T) :=
    LinearEquiv.ofBijective
      { toFun := fun p ↦ ⟨p.1.1 + p.2.1, Submodule.add_mem_sup p.1.2 p.2.2⟩
        map_add' := fun p q ↦ Subtype.ext (by dsimp; abel)
        map_smul' := fun c p ↦ Subtype.ext (by simp [smul_add]) }
      ⟨fun p q hpq ↦ ((huniq ⟨q.1.1 + q.2.1, Submodule.add_mem_sup q.1.2 q.2.2⟩).unique
          (congrArg Subtype.val hpq) rfl),
        fun x ↦ let ⟨p, hp, _⟩ := huniq x; ⟨p, Subtype.ext hp⟩⟩
  let eSum : BitString (k + k) ≃ₗ[Bool] ↥(S ⊔ T) :=
    ((appendLinearEquiv k k).symm.trans (LinearEquiv.prodCongr eS eT)).trans eProd
  obtain ⟨L, hL⟩ := exists_linear_coord_map_of_equiv eSum
  have hLbS (r : Fin k) : L (bS r).1 = Pi.single (Fin.castAdd k r) true := by
    have h1 : (eSum (Pi.single (Fin.castAdd k r) true)).1 = (bS r).1 := by
      have happ : appendLinearEquiv k k (Pi.single r true, 0) =
          Pi.single (Fin.castAdd k r) true := by
        rw [appendLinearEquiv_apply]
        funext j
        induction j using Fin.addCases with
        | left i =>
          rw [Fin.append_left]
          dsimp only
          by_cases hi : i = r
          · subst hi; simp
          · rw [Pi.single_eq_of_ne hi,
              Pi.single_eq_of_ne (fun h ↦ hi (Fin.castAdd_injective k k h))]
        | right i =>
          rw [Fin.append_right]
          dsimp only
          rw [Pi.zero_apply, Pi.single_eq_of_ne (show Fin.natAdd k i ≠ Fin.castAdd k r by
            intro h; have := congrArg Fin.val h; simp at this; omega)]
      have hsymm : (appendLinearEquiv k k).symm (Pi.single (Fin.castAdd k r) true) =
          (Pi.single r true, 0) := (appendLinearEquiv k k).symm_apply_eq.mpr happ.symm
      simp only [eSum, LinearEquiv.trans_apply, hsymm, LinearEquiv.prodCongr_apply]
      change (eS (Pi.single r true)).1 + (eT 0).1 = (bS r).1
      rw [map_zero, Submodule.coe_zero, add_zero]
    rw [← h1]
    exact hL (Fin.castAdd k r)
  have hLbT (c : Fin k) : L (bT c).1 = Pi.single (Fin.natAdd k c) true := by
    have h1 : (eSum (Pi.single (Fin.natAdd k c) true)).1 = (bT c).1 := by
      have happ : appendLinearEquiv k k (0, Pi.single c true) =
          Pi.single (Fin.natAdd k c) true := by
        rw [appendLinearEquiv_apply]
        funext j
        induction j using Fin.addCases with
        | left i =>
          rw [Fin.append_left]
          dsimp only
          rw [Pi.zero_apply, Pi.single_eq_of_ne (show Fin.castAdd k i ≠ Fin.natAdd k c by
            intro h; have := congrArg Fin.val h; simp at this; omega)]
        | right i =>
          rw [Fin.append_right]
          dsimp only
          by_cases hi : i = c
          · subst hi; simp
          · rw [Pi.single_eq_of_ne hi,
              Pi.single_eq_of_ne (fun h ↦ hi (Fin.natAdd_injective k k h))]
      have hsymm : (appendLinearEquiv k k).symm (Pi.single (Fin.natAdd k c) true) =
          (0, Pi.single c true) := (appendLinearEquiv k k).symm_apply_eq.mpr happ.symm
      simp only [eSum, LinearEquiv.trans_apply, hsymm, LinearEquiv.prodCongr_apply]
      change (eS 0).1 + (eT (Pi.single c true)).1 = (bT c).1
      rw [map_zero, Submodule.coe_zero, zero_add]
    rw [← h1]
    exact hL (Fin.natAdd k c)
  let Ψ : lowDegree (ZMod 2) (Fin n) 2 →ₗ[ZMod 2] (Fin k × Fin k → ZMod 2) :=
    { toFun := fun p e ↦ quadBilin p.1 (bS e.1).1 (bT e.2).1
      map_add' := fun p q ↦ by
        funext e; simp only [Submodule.coe_add, Pi.add_apply, quadBilin]; ring
      map_smul' := fun c p ↦ by
        funext e; simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, quadBilin,
          RingHom.id_apply]; ring }
  have hΨ_surj : Function.Surjective Ψ := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    intro f _
    have hbasis (e₀ : Fin k × Fin k) : Pi.single e₀ (1 : ZMod 2) ∈ LinearMap.range Ψ := by
      have hL_aff : IsAffine L := fun x y z ↦ by rw [map_add, map_add]
      have h1 : (fun x : BitString n ↦ bitVal (ZMod 2) (L x (Fin.castAdd k e₀.1))) ∈
          lowDegree (ZMod 2) (Fin n) 1 :=
        comp_affine_mem_lowDegree hL_aff (bitVal_mem_lowDegree (Fin.castAdd k e₀.1))
      have h2 : (fun x : BitString n ↦ bitVal (ZMod 2) (L x (Fin.natAdd k e₀.2))) ∈
          lowDegree (ZMod 2) (Fin n) 1 :=
        comp_affine_mem_lowDegree hL_aff (bitVal_mem_lowDegree (Fin.natAdd k e₀.2))
      let q : BitString n → ZMod 2 :=
        fun x ↦ bitVal (ZMod 2) (L x (Fin.castAdd k e₀.1)) *
          bitVal (ZMod 2) (L x (Fin.natAdd k e₀.2))
      have hq : q ∈ lowDegree (ZMod 2) (Fin n) 2 := by
        change (fun x : BitString n ↦ bitVal (ZMod 2) (L x (Fin.castAdd k e₀.1))) *
            (fun x : BitString n ↦ bitVal (ZMod 2) (L x (Fin.natAdd k e₀.2))) ∈
          lowDegree (ZMod 2) (Fin n) (1 + 1)
        exact mul_mem_lowDegree h1 h2
      refine ⟨⟨q, hq⟩, ?_⟩
      funext e
      simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, quadBilin, q, map_zero, map_add,
        Pi.zero_apply, Bool.zero_eq_false, bitVal_false, mul_zero, zero_add, Pi.add_apply,
        bitVal_add_zmod2, hLbS, hLbT]
      have hsingle (r j : Fin (k + k)) :
          bitVal (ZMod 2) ((Pi.single r true : BitString (k + k)) j) = if j = r then 1 else 0 := by
        by_cases hjr : j = r
        · subst hjr; simp
        · simp [Bool.zero_eq_false, hjr]
      simp only [hsingle]
      have hne1 : Fin.castAdd k e₀.1 ≠ Fin.natAdd k e.2 := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have hne2 : Fin.natAdd k e₀.2 ≠ Fin.castAdd k e.1 := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp only [hne1, hne2, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add]
      by_cases he : e = e₀
      · subst he; simp
      · rw [Pi.single_eq_of_ne he]
        have hnot : ¬ (Fin.castAdd k e₀.1 = Fin.castAdd k e.1 ∧
            Fin.natAdd k e₀.2 = Fin.natAdd k e.2) := by
          rintro ⟨h1, h2⟩
          apply he
          apply Prod.ext
          · exact (Fin.castAdd_injective k k h1).symm
          · exact (Fin.natAdd_injective k k h2).symm
        by_cases ha : Fin.castAdd k e₀.1 = Fin.castAdd k e.1 <;>
          by_cases hb : Fin.natAdd k e₀.2 = Fin.natAdd k e.2 <;> simp_all
    have hf : f = ∑ e : Fin k × Fin k, f e • Pi.single e (1 : ZMod 2) := by
      funext e
      rw [Finset.sum_apply, Finset.sum_eq_single e]
      · simp
      · intro e' _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
      · intro h; exact absurd (Finset.mem_univ e) h
    rw [hf]
    exact Submodule.sum_mem _ fun e _ ↦ Submodule.smul_mem _ _ (hbasis e)
  have hrank := LinearMap.finrank_range_add_finrank_ker Ψ
  rw [LinearMap.range_eq_top.mpr hΨ_surj, finrank_top, Module.finrank_pi,
    Fintype.card_prod, Fintype.card_fin] at hrank
  have hcard_ker : Fintype.card (LinearMap.ker Ψ) * 2 ^ (k * k) =
      Fintype.card (lowDegree (ZMod 2) (Fin n) 2) := by
    have hc1 : Fintype.card (LinearMap.ker Ψ) = 2 ^ finrank (ZMod 2) (LinearMap.ker Ψ) := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card 2]
    have hc2 : Fintype.card (lowDegree (ZMod 2) (Fin n) 2) =
        2 ^ finrank (ZMod 2) (lowDegree (ZMod 2) (Fin n) 2) := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card 2]
    rw [hc1, hc2, ← pow_add, add_comm, hrank]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← hcard_ker]
  refine Nat.mul_le_mul_right _ ?_
  rw [Fintype.card_subtype]
  have hsub : (Finset.univ.filter fun p : lowDegree (ZMod 2) (Fin n) 2 ↦
      ∀ a ∈ S, ∀ b ∈ T, quadBilin p.1 a b = 0) ⊆
      Finset.univ.filter (fun p : lowDegree (ZMod 2) (Fin n) 2 ↦ p ∈ LinearMap.ker Ψ) := by
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [LinearMap.mem_ker]
    funext e
    exact hp.2 (bS e.1).1 (bS e.1).2 (bT e.2).1 (bT e.2).2
  calc #(Finset.univ.filter fun p : lowDegree (ZMod 2) (Fin n) 2 ↦
          ∀ a ∈ S, ∀ b ∈ T, quadBilin p.1 a b = 0)
      ≤ #(Finset.univ.filter fun p : lowDegree (ZMod 2) (Fin n) 2 ↦ p ∈ LinearMap.ker Ψ) :=
        Finset.card_le_card hsub
    _ = Fintype.card (LinearMap.ker Ψ) := by rw [Fintype.card_subtype]

/-- The number of `k`-dimensional subspaces of `BitString n` is at most `2 ^ (n * k)`. -/
private theorem card_subspaces_finrank_eq_le (n k : ℕ) :
    Nat.card {W : Submodule Bool (BitString n) // finrank Bool W = k} ≤
      2 ^ (n * k) := by
  classical
  let spanMap : (Fin k → BitString n) → Submodule Bool (BitString n) :=
    fun v ↦ Submodule.span Bool (Set.range v)
  have hsub : (Finset.univ.filter fun W : Submodule Bool (BitString n) ↦ finrank Bool W = k) ⊆
      Finset.univ.image spanMap := by
    intro W hW
    rw [Finset.mem_filter] at hW
    let eW : BitString k ≃ₗ[Bool] W := linearEquivSubmoduleBool W hW.2
    refine Finset.mem_image.mpr ⟨fun j ↦ (eW (Pi.single j true)).1, Finset.mem_univ _, ?_⟩
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact (eW (Pi.single j true)).2
    · intro x hx
      let v : BitString k := eW.symm ⟨x, hx⟩
      have hv : v = ∑ j : Fin k, v j • (Pi.single j true : BitString k) := by
        funext i
        rw [Finset.sum_apply, Finset.sum_eq_single i]
        · simp [Pi.smul_apply, smul_eq_mul, Bool.mul_eq_and]
        · intro j _ hji; simp [Pi.smul_apply, Pi.single_eq_of_ne hji.symm]
        · intro h; exact absurd (Finset.mem_univ i) h
      have hx_eq : x = ∑ j : Fin k, v j • (eW (Pi.single j true)).1 := by
        have h1 := congrArg (fun u : BitString k ↦ (eW u).1) hv
        simpa only [v, LinearEquiv.apply_symm_apply, map_sum, map_smul,
          Submodule.coe_sum, SetLike.val_smul] using h1
      rw [hx_eq]
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc #(Finset.univ.filter fun W : Submodule Bool (BitString n) ↦ finrank Bool W = k)
      ≤ #(Finset.univ.image spanMap) := Finset.card_le_card hsub
    _ ≤ #(Finset.univ : Finset (Fin k → BitString n)) := Finset.card_image_le
    _ = 2 ^ (n * k) := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, BitString.card, ← pow_mul]

/-- **Claim 5.12** (`prop:random-poly-map-no-affine-sumset`, `sections/impossibility.tex:175-178`):
there exists a universal constant `c > 0` (explicitly `c = 8`) such that for all `0 < t < n`,
there exist degree-`≤ 2` polynomials `p₁, …, p_t : 𝔽₂ⁿ → 𝔽₂` such that for every pair of nonempty
affine subspaces `U, V ⊆ 𝔽₂ⁿ` of dimensions at least `c * n / t` and every `y ∈ 𝔽₂ᵗ`, there exist
`i : Fin t`, `u ∈ U`, and `v ∈ V` with `p_i(u + v) ≠ p_i(u) + p_i(v) + y_i`. -/
theorem prop_random_poly_map_no_affine_sumset :
    ∃ c : ℝ, 0 < c ∧
      ∀ {t n : ℕ}, 0 < t → t < n →
        ∃ P : Fin t → BitString n → ZMod 2,
          (∀ i : Fin t, P i ∈ lowDegree (ZMod 2) (Fin n) 2) ∧
          ∀ U V : AffineSubspace Bool (BitString n),
            (U : Set (BitString n)).Nonempty →
            (V : Set (BitString n)).Nonempty →
            c * (n : ℝ) / (t : ℝ) ≤ (finrank Bool U.direction : ℝ) →
            c * (n : ℝ) / (t : ℝ) ≤ (finrank Bool V.direction : ℝ) →
            ∀ y : Fin t → ZMod 2,
              ∃ i : Fin t, ∃ u ∈ U, ∃ v ∈ V, P i (u + v) ≠ P i u + P i v + y i := by
  classical
  refine ⟨8, by norm_num, fun {t n} ht htn ↦ ?_⟩
  let r : ℕ := Nat.ceil ((8 : ℝ) * (n : ℝ) / (t : ℝ))
  let k : ℕ := (r + 1) / 2
  -- Check if `r > n`: then no subspace has dimension `≥ 8 n / t`, so `P = 0` works vacuously.
  by_cases hrn : n < r
  · refine ⟨fun _ _ ↦ 0, fun _ ↦ Submodule.zero_mem _, fun U V _ _ hU _ _ ↦ ?_⟩
    have hUle : finrank Bool U.direction ≤ n := by
      calc finrank Bool U.direction ≤ finrank Bool (BitString n) := Submodule.finrank_le _
        _ = n := by rw [Module.finrank_pi, Fintype.card_fin]
    have hrle : r ≤ finrank Bool U.direction := Nat.ceil_le.mpr hU
    omega
  push Not at hrn
  have hr9 : 9 ≤ r := by
    have h8 : (8 : ℝ) < (8 : ℝ) * (n : ℝ) / (t : ℝ) := by
      rw [lt_div_iff₀ (by exact_mod_cast ht)]
      have : (t : ℝ) < (n : ℝ) := by exact_mod_cast htn
      linarith
    have h8lt : (8 : ℝ) < (r : ℝ) := h8.trans_le (Nat.le_ceil _)
    have : 8 < r := by exact_mod_cast h8lt
    omega
  have hk5 : 5 ≤ k := by omega
  have h2k_ge : r ≤ 2 * k := by omega
  have hkt4n : 4 * n ≤ k * t := by
    have h1 : (8 : ℝ) * (n : ℝ) / (t : ℝ) ≤ (r : ℝ) := Nat.le_ceil _
    have h2 : (8 : ℝ) * (n : ℝ) ≤ (r : ℝ) * (t : ℝ) :=
      (div_le_iff₀ (by exact_mod_cast ht)).mp h1
    have h3 : 8 * n ≤ r * t := by exact_mod_cast h2
    have h4 : r * t ≤ 2 * (k * t) := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right t h2k_ge
    omega
  let V2 := lowDegree (ZMod 2) (Fin n) 2
  let M : ℕ := Fintype.card V2
  have hM_pos : 0 < M := Fintype.card_pos
  -- Count bad tuples `P : Fin t → V2` falling into Case 1 or Case 2.
  let SubK : Finset (Submodule Bool (BitString n)) :=
    Finset.univ.filter fun W ↦ finrank Bool W = k
  let Bad1 (W : Submodule Bool (BitString n)) : Finset (Fin t → V2) :=
    Finset.univ.filter fun P ↦ ∀ i : Fin t, ∀ a ∈ W, ∀ b ∈ W, quadBilin (P i).1 a b = 0
  let Bad2 (ST : Submodule Bool (BitString n) × Submodule Bool (BitString n)) :
      Finset (Fin t → V2) :=
    Finset.univ.filter fun P ↦ ∀ i : Fin t, ∀ a ∈ ST.1, ∀ b ∈ ST.2, quadBilin (P i).1 a b = 0
  let DisjPairs := (SubK ×ˢ SubK).filter fun ST ↦ Disjoint ST.1 ST.2
  let AllBad : Finset (Fin t → V2) :=
    (SubK.biUnion Bad1) ∪ (DisjPairs.biUnion Bad2)
  have hBad1_card (W : Submodule Bool (BitString n)) (hW : W ∈ SubK) :
      #(Bad1 W) * (2 ^ k.choose 2) ^ t ≤ M ^ t := by
    let F : Finset V2 := Finset.univ.filter fun p : V2 ↦ ∀ a ∈ W, ∀ b ∈ W, quadBilin p.1 a b = 0
    have hF : #F * 2 ^ k.choose 2 ≤ M := by
      have h1 := card_quadBilin_vanish_diag W (Finset.mem_filter.mp hW).2
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h1
      conv_lhs at h1 => rw [Fintype.card_subtype]
      exact h1
    have hBad1_eq : #(Bad1 W) = (#F) ^ t := by
      have heq : Bad1 W = Fintype.piFinset (fun _ : Fin t ↦ F) := by
        ext P
        rw [Fintype.mem_piFinset]
        simp [Bad1, F]
      rw [heq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hBad1_eq, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left hF t
  have hBad2_card (ST : Submodule Bool (BitString n) × Submodule Bool (BitString n))
      (hST : ST ∈ DisjPairs) :
      #(Bad2 ST) * (2 ^ (k * k)) ^ t ≤ M ^ t := by
    have hmem := Finset.mem_filter.mp hST
    have hprod := Finset.mem_product.mp hmem.1
    have hS := (Finset.mem_filter.mp hprod.1).2
    have hT := (Finset.mem_filter.mp hprod.2).2
    let F : Finset V2 := Finset.univ.filter fun p : V2 ↦
      ∀ a ∈ ST.1, ∀ b ∈ ST.2, quadBilin p.1 a b = 0
    have hF : #F * 2 ^ (k * k) ≤ M := by
      have h1 := card_quadBilin_vanish_cross ST.1 ST.2 hS hT hmem.2
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h1
      conv_lhs at h1 => rw [Fintype.card_subtype]
      exact h1
    have hBad2_eq : #(Bad2 ST) = (#F) ^ t := by
      have heq : Bad2 ST = Fintype.piFinset (fun _ : Fin t ↦ F) := by
        ext P
        rw [Fintype.mem_piFinset]
        simp [Bad2, F]
      rw [heq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hBad2_eq, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left hF t
  -- Arithmetic bounds: `2 * 2 ^ (n * k) < 2 ^ (t * k.choose 2)` and
  -- `2 * 2 ^ (2 * n * k) < 2 ^ (t * (k * k))`.
  have hSubK_card : #SubK ≤ 2 ^ (n * k) := by
    have h1 := card_subspaces_finrank_eq_le n k
    simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using h1
  have hExp1 : n * k + 1 < t * k.choose 2 := by
    have hch : 2 * k.choose 2 = k * (k - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
    have h5k : 4 * k ≤ 5 * (k - 1) := by omega
    have hmul : 5 * (2 * (n * k + 1)) < 5 * (2 * (t * k.choose 2)) := by
      have hleft : 5 * (2 * (t * k.choose 2)) = t * k * (5 * (k - 1)) := by
        calc 5 * (2 * (t * k.choose 2)) = t * (5 * (2 * k.choose 2)) := by ring
          _ = t * (5 * (k * (k - 1))) := by rw [hch]
          _ = t * k * (5 * (k - 1)) := by ring
      rw [hleft]
      have h1 : 4 * n * (4 * k) ≤ t * k * (5 * (k - 1)) :=
        Nat.mul_le_mul (by rw [mul_comm t k]; exact hkt4n) h5k
      have hnk : 10 ≤ n * k := by nlinarith
      linarith
    omega
  have hExp2 : 2 * n * k + 1 < t * (k * k) := by
    have h1 : 4 * n * k ≤ t * (k * k) := by
      calc 4 * n * k ≤ (k * t) * k := Nat.mul_le_mul_right k hkt4n
        _ = t * (k * k) := by ring
    have hnk : 10 ≤ n * k := by nlinarith
    linarith
  -- Compare `#AllBad < M ^ t` in `ℕ` by multiplying both sides by `2`.
  have hPart1 : 2 * #(SubK.biUnion Bad1) < M ^ t := by
    have hpow1 : 2 * #SubK < (2 ^ k.choose 2) ^ t := by
      rw [← pow_mul, mul_comm (k.choose 2) t]
      calc 2 * #SubK ≤ 2 * 2 ^ (n * k) := Nat.mul_le_mul_left 2 hSubK_card
        _ = 2 ^ (n * k + 1) := by rw [pow_succ, mul_comm]
        _ < 2 ^ (t * k.choose 2) := Nat.pow_lt_pow_right (by norm_num) hExp1
    have h1 : #(SubK.biUnion Bad1) * (2 ^ k.choose 2) ^ t ≤ #SubK * M ^ t := by
      calc #(SubK.biUnion Bad1) * (2 ^ k.choose 2) ^ t
          ≤ (∑ W ∈ SubK, #(Bad1 W)) * (2 ^ k.choose 2) ^ t :=
            Nat.mul_le_mul_right _ Finset.card_biUnion_le
        _ = ∑ W ∈ SubK, #(Bad1 W) * (2 ^ k.choose 2) ^ t := Finset.sum_mul _ _ _
        _ ≤ ∑ _W ∈ SubK, M ^ t := Finset.sum_le_sum hBad1_card
        _ = #SubK * M ^ t := by rw [Finset.sum_const, smul_eq_mul]
    have h2 : (2 * #(SubK.biUnion Bad1)) * (2 ^ k.choose 2) ^ t <
        M ^ t * (2 ^ k.choose 2) ^ t := by
      calc (2 * #(SubK.biUnion Bad1)) * (2 ^ k.choose 2) ^ t
          = 2 * (#(SubK.biUnion Bad1) * (2 ^ k.choose 2) ^ t) := by ring
        _ ≤ 2 * (#SubK * M ^ t) := Nat.mul_le_mul_left 2 h1
        _ = (2 * #SubK) * M ^ t := by ring
        _ < (2 ^ k.choose 2) ^ t * M ^ t := Nat.mul_lt_mul_of_pos_right hpow1 (pow_pos hM_pos t)
        _ = M ^ t * (2 ^ k.choose 2) ^ t := by ring
    exact Nat.lt_of_mul_lt_mul_right h2
  have hPart2 : 2 * #(DisjPairs.biUnion Bad2) < M ^ t := by
    have hDisj_card : #DisjPairs ≤ 2 ^ (2 * n * k) := by
      calc #DisjPairs ≤ #(SubK ×ˢ SubK) := Finset.card_filter_le _ _
        _ = #SubK * #SubK := Finset.card_product _ _
        _ ≤ 2 ^ (n * k) * 2 ^ (n * k) := Nat.mul_le_mul hSubK_card hSubK_card
        _ = 2 ^ (2 * n * k) := by rw [← pow_add]; congr 1; ring
    have hpow2 : 2 * #DisjPairs < (2 ^ (k * k)) ^ t := by
      rw [← pow_mul, mul_comm (k * k) t]
      calc 2 * #DisjPairs ≤ 2 * 2 ^ (2 * n * k) := Nat.mul_le_mul_left 2 hDisj_card
        _ = 2 ^ (2 * n * k + 1) := by rw [pow_succ, mul_comm]
        _ < 2 ^ (t * (k * k)) := Nat.pow_lt_pow_right (by norm_num) hExp2
    have h1 : #(DisjPairs.biUnion Bad2) * (2 ^ (k * k)) ^ t ≤ #DisjPairs * M ^ t := by
      calc #(DisjPairs.biUnion Bad2) * (2 ^ (k * k)) ^ t
          ≤ (∑ ST ∈ DisjPairs, #(Bad2 ST)) * (2 ^ (k * k)) ^ t :=
            Nat.mul_le_mul_right _ Finset.card_biUnion_le
        _ = ∑ ST ∈ DisjPairs, #(Bad2 ST) * (2 ^ (k * k)) ^ t := Finset.sum_mul _ _ _
        _ ≤ ∑ _ST ∈ DisjPairs, M ^ t := Finset.sum_le_sum hBad2_card
        _ = #DisjPairs * M ^ t := by rw [Finset.sum_const, smul_eq_mul]
    have h2 : (2 * #(DisjPairs.biUnion Bad2)) * (2 ^ (k * k)) ^ t <
        M ^ t * (2 ^ (k * k)) ^ t := by
      calc (2 * #(DisjPairs.biUnion Bad2)) * (2 ^ (k * k)) ^ t
          = 2 * (#(DisjPairs.biUnion Bad2) * (2 ^ (k * k)) ^ t) := by ring
        _ ≤ 2 * (#DisjPairs * M ^ t) := Nat.mul_le_mul_left 2 h1
        _ = (2 * #DisjPairs) * M ^ t := by ring
        _ < (2 ^ (k * k)) ^ t * M ^ t := Nat.mul_lt_mul_of_pos_right hpow2 (pow_pos hM_pos t)
        _ = M ^ t * (2 ^ (k * k)) ^ t := by ring
    exact Nat.lt_of_mul_lt_mul_right h2
  have hAllBad_lt : #AllBad < #(Finset.univ : Finset (Fin t → V2)) := by
    have huniv : #(Finset.univ : Finset (Fin t → V2)) = M ^ t := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    have hunion : #AllBad ≤ #(SubK.biUnion Bad1) + #(DisjPairs.biUnion Bad2) :=
      Finset.card_union_le _ _
    omega
  obtain ⟨P, -, hP_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hAllBad_lt
  refine ⟨fun i ↦ (P i).1, fun i ↦ (P i).2, fun U V hUne hVne hU hV y ↦ ?_⟩
  by_contra hAllEq
  push Not at hAllEq
  have hBilin_zero : ∀ i : Fin t, ∀ a ∈ U.direction, ∀ b ∈ V.direction,
      quadBilin (P i).1 a b = 0 :=
    fun i a ha b hb ↦ quadBilin_eq_zero_of_affine_sumset (fun j ↦ (P j).2) hUne hVne
      (fun u hu v hv j ↦ by
        have h1 := hAllEq j u hu v hv
        have h2 := zmod2_add_self (y j)
        linear_combination -h1 - h2) i ha hb
  have hU_ge : r ≤ finrank Bool U.direction := Nat.ceil_le.mpr hU
  have hV_ge : r ≤ finrank Bool V.direction := Nat.ceil_le.mpr hV
  by_cases hinter : k ≤ finrank Bool (U.direction ⊓ V.direction : Submodule Bool (BitString n))
  · -- Case 1: `dim(U ∩ V) ≥ k`.
    obtain ⟨W, hW_le, hW_dim⟩ :=
      exists_submodule_finrank_eq_bool (U.direction ⊓ V.direction) k hinter
    have hW_mem : W ∈ SubK := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW_dim⟩
    have hP_bad : P ∈ Bad1 W := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun i a ha b hb ↦ ?_⟩
      exact hBilin_zero i a (hW_le ha).1 b (hW_le hb).2
    exact hP_not_bad (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨W, hW_mem, hP_bad⟩))
  · -- Case 2: `dim(U ∩ V) < k`, so complements inside `U` and `V` have dim `≥ k`.
    push Not at hinter
    let I := U.direction ⊓ V.direction
    have hI_lt : finrank Bool I < k := hinter
    obtain ⟨S', hS'_le, hS'_inf, hS'_sup⟩ :=
      exists_isCompl_submodule_bool (inf_le_left : I ≤ U.direction)
    obtain ⟨T', hT'_le, hT'_inf, hT'_sup⟩ :=
      exists_isCompl_submodule_bool (inf_le_right : I ≤ V.direction)
    have hS'_dim : k ≤ finrank Bool S' := by
      have hsum := finrank_sup_add_finrank_inf_bool S' I
      rw [hS'_sup, hS'_inf, finrank_bot, add_zero] at hsum
      omega
    have hT'_dim : k ≤ finrank Bool T' := by
      have hsum := finrank_sup_add_finrank_inf_bool T' I
      rw [hT'_sup, hT'_inf, finrank_bot, add_zero] at hsum
      omega
    obtain ⟨S, hS_le, hS_dim⟩ := exists_submodule_finrank_eq_bool S' k hS'_dim
    obtain ⟨T, hT_le, hT_dim⟩ := exists_submodule_finrank_eq_bool T' k hT'_dim
    have hST_disj : Disjoint S T := by
      rw [Submodule.disjoint_def]
      intro x hxS hxT
      have hxI : x ∈ I := ⟨hS'_le (hS_le hxS), hT'_le (hT_le hxT)⟩
      have hxbot : x ∈ (S' ⊓ I : Submodule Bool (BitString n)) := ⟨hS_le hxS, hxI⟩
      rwa [hS'_inf, Submodule.mem_bot] at hxbot
    have hST_mem : (S, T) ∈ DisjPairs := by
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
      exact ⟨⟨⟨Finset.mem_univ _, hS_dim⟩, ⟨Finset.mem_univ _, hT_dim⟩⟩, hST_disj⟩
    have hP_bad : P ∈ Bad2 (S, T) := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun i a ha b hb ↦ ?_⟩
      exact hBilin_zero i a (hS'_le (hS_le ha)) b (hT'_le (hT_le hb))
    exact hP_not_bad (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(S, T), hST_mem, hP_bad⟩))

/-- Projection onto the first `k` coordinates of `BitString (k + t)`. -/
private def fstPrefix {k t : ℕ} (x : BitString (k + t)) : BitString k :=
  fun i ↦ x (Fin.castAdd t i)

/-- Projection onto the last `t` coordinates of `BitString (k + t)`. -/
private def sndSuffix {k t : ℕ} (x : BitString (k + t)) : BitString t :=
  fun i ↦ x (Fin.natAdd k i)

/-- **Claim 5.11** (`prop:quadratic-nobf-no-sumset-general`, `sections/impossibility.tex:162-165`):
there exists a universal constant `c > 0` such that for all `0 < t < k`, there exists a degree-`2`
binary polynomial NOBF source `X` on `n = k + t` bits with `minEntropy X = k` whose support
contains no sumset `A + B` with `|A| ≥ 2 ^ (c * n / t)` and `|B| ≥ 2 ^ (c * n / t)`. -/
theorem prop_quadratic_nobf_no_sumset_general :
    ∃ c : ℝ, 0 < c ∧
      ∀ {t k : ℕ}, 0 < t → t < k →
        ∃ X : PMF (BitString (k + t)),
          IsBinaryPolyNOBFSource 2 k X ∧
          minEntropy X = (k : ℝ) ∧
          ∀ A B : Finset (BitString (k + t)),
            (2 : ℝ) ^ (c * ((k + t : ℕ) : ℝ) / (t : ℝ)) ≤ (A.card : ℝ) →
            (2 : ℝ) ^ (c * ((k + t : ℕ) : ℝ) / (t : ℝ)) ≤ (B.card : ℝ) →
            ¬ (∀ a ∈ A, ∀ b ∈ B, a + b ∈ X.support) := by
  classical
  obtain ⟨c, hc_pos, hP_exists⟩ := prop_random_poly_map_no_affine_sumset
  refine ⟨c, hc_pos, fun {t k} ht htk ↦ ?_⟩
  obtain ⟨P, hP_deg, hP_good⟩ := hP_exists ht htk
  -- Construct the degree-2 polynomial NOBF source `X` with first `k` bits uniform and last `t`
  -- bits equal to `P`.
  let f : BitString k → BitString (k + t) :=
    fun x ↦ Fin.append x (fun i ↦ bitEquiv (P i x))
  let X : PMF (BitString (k + t)) := (PMF.uniformOfFintype (BitString k)).map f
  have hX_nobf : IsBinaryPolyNOBFSource 2 k X := by
    -- Extract degree-≤ 2 `MvPolynomial`s representing each `P i`.
    have hQ : ∀ i : Fin t, ∃ q : MvPolynomial (Fin k) (ZMod 2),
        q.totalDegree ≤ 2 ∧
        ∀ x : BitString k, MvPolynomial.eval ((zmod2EquivBitString k).symm x) q = P i x := by
      intro i
      have hi := hP_deg i
      rw [lowDegree_eq_map_restrictTotalDegree] at hi
      obtain ⟨q, hq, hq_eq⟩ := hi
      refine ⟨q, (MvPolynomial.mem_restrictTotalDegree _ _ _).mp hq, fun x ↦ ?_⟩
      have h1 := congrFun hq_eq x
      simp only [AlgHom.toLinearMap_apply] at h1
      rw [← h1]
      exact (aeval_bitVal_eq_eval q x).symm
    choose Q hQ_deg hQ_eval using hQ
    let G : Finset (Fin (k + t)) := Finset.univ.image (Fin.castAdd t)
    have hG_card : #G = k := by
      rw [Finset.card_image_of_injective _ (Fin.castAdd_injective k t), Finset.card_univ,
        Fintype.card_fin]
    let eG : Fin k ≃ G :=
      { toFun := fun i ↦ ⟨Fin.castAdd t i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
        invFun := fun g ↦ ⟨g.1.1, by
          obtain ⟨i, -, hi⟩ := Finset.mem_image.mp g.2
          have := congrArg Fin.val hi; simp at this; omega⟩
        left_inv := fun i ↦ Fin.ext rfl
        right_inv := fun g ↦ Subtype.ext (Fin.ext rfl) }
    let Ppoly : Fin (k + t) → MvPolynomial G (ZMod 2) := fun idx ↦
      if h : idx ∈ G then MvPolynomial.X ⟨idx, h⟩
      else MvPolynomial.rename eG (Q ⟨idx.1 - k, by
        have hge : k ≤ idx.1 := by
          by_contra hlt; push Not at hlt
          exact h (Finset.mem_image.mpr ⟨⟨idx.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        omega⟩)
    refine ⟨G, hG_card, Ppoly, fun idx hidx ↦ dite_eq_left hidx, fun idx hidx ↦ ?_, ?_⟩
    · simp only [Ppoly, hidx, ↓reduceDIte]
      exact (MvPolynomial.totalDegree_rename_le eG _).trans (hQ_deg _)
    · let eDom : BitString k ≃ (G → ZMod 2) :=
        (zmod2EquivBitString k).symm.toEquiv.trans (Equiv.arrowCongr eG (Equiv.refl (ZMod 2)))
      have hunif : PMF.uniformOfFintype (G → ZMod 2) =
          (PMF.uniformOfFintype (BitString k)).map eDom := by
        rw [PMF.uniformOfFintype_map_equiv]
      rw [hunif, PMF.map_comp, PMF.map_comp]
      congr 1
      funext x
      funext idx
      simp only [Function.comp_apply, zmod2EquivBitString_symm_apply, eDom, Equiv.trans_apply]
      by_cases hidx : idx ∈ G
      · simp only [Ppoly, hidx, ↓reduceDIte, MvPolynomial.eval_X]
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hidx
        simp [f, Fin.append_left, eG]
      · simp only [Ppoly, hidx, ↓reduceDIte, MvPolynomial.eval_rename]
        have hge : k ≤ idx.1 := by
          by_contra hlt; push Not at hlt
          exact hidx (Finset.mem_image.mpr ⟨⟨idx.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        have hidx_eq : idx = Fin.natAdd k ⟨idx.1 - k, by omega⟩ := Fin.ext (by simp; omega)
        conv_lhs => rw [hidx_eq]
        simp only [f, Fin.append_right, bitEquiv.symm_apply_apply]
        rw [← hQ_eval ⟨idx.1 - k, by omega⟩ x]
        congr 1
  refine ⟨X, hX_nobf, minEntropy_of_isBinaryPolyNOBFSource hX_nobf, fun A B hA hB hsub ↦ ?_⟩
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by
    have h1 : (0 : ℝ) < (A.card : ℝ) := lt_of_lt_of_le (by positivity) hA
    exact_mod_cast h1)
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by
    have h1 : (0 : ℝ) < (B.card : ℝ) := lt_of_lt_of_le (by positivity) hB
    exact_mod_cast h1)
  obtain ⟨a₀, ha₀⟩ := hA_ne
  obtain ⟨b₀, hb₀⟩ := hB_ne
  -- Shift `A' = a₀ + A`, `B' = b₀ + B` and project onto the first `k` coordinates.
  let g : BitString k := fstPrefix (a₀ + b₀)
  let h : Fin t → ZMod 2 := fun i ↦ bitEquiv.symm (sndSuffix (a₀ + b₀) i)
  have hsupp_eq (z : BitString (k + t)) (hz : z ∈ X.support) (i : Fin t) :
      bitEquiv.symm (sndSuffix z i) = P i (fstPrefix z) := by
    rw [PMF.support_map] at hz
    obtain ⟨x, -, rfl⟩ := hz
    have hpf : fstPrefix (f x) = x := funext fun j ↦ by simp [fstPrefix, f, Fin.append_left]
    rw [hpf]
    simp [f, sndSuffix, Fin.append_right]
  let A₀ : Finset (BitString k) := A.image fun a ↦ fstPrefix (a₀ + a)
  let B₀ : Finset (BitString k) := B.image fun b ↦ fstPrefix (b₀ + b)
  -- Projection is injective on `A` and `B` because `a + b₀ ∈ supp(X)` determines `sndSuffix a`.
  have hA₀_card : #A₀ = #A := by
    refine Finset.card_image_of_injOn fun a₁ ha₁ a₂ ha₂ hEq ↦ ?_
    have hfst : fstPrefix a₁ = fstPrefix a₂ := by
      funext j
      have hj := congrFun hEq j
      simp only [fstPrefix, Pi.add_apply] at hj
      exact add_left_cancel hj
    have hsnd : sndSuffix a₁ = sndSuffix a₂ := by
      funext i
      have h1 := hsupp_eq (a₁ + b₀) (hsub a₁ ha₁ b₀ hb₀) i
      have h2 := hsupp_eq (a₂ + b₀) (hsub a₂ ha₂ b₀ hb₀) i
      have hpf : fstPrefix (a₁ + b₀) = fstPrefix (a₂ + b₀) := by
        funext j
        simp only [fstPrefix, Pi.add_apply]
        rw [show a₁ (Fin.castAdd t j) = a₂ (Fin.castAdd t j) from congrFun hfst j]
      rw [hpf, ← h2] at h1
      have h3 := bitEquiv.symm.injective h1
      simp only [sndSuffix, Pi.add_apply] at h3
      exact add_right_cancel h3
    funext idx
    refine Fin.addCases (fun j ↦ congrFun hfst j) (fun j ↦ congrFun hsnd j) idx
  have hB₀_card : #B₀ = #B := by
    refine Finset.card_image_of_injOn fun b₁ hb₁ b₂ hb₂ hEq ↦ ?_
    have hfst : fstPrefix b₁ = fstPrefix b₂ := by
      funext j
      have hj := congrFun hEq j
      simp only [fstPrefix, Pi.add_apply] at hj
      exact add_left_cancel hj
    have hsnd : sndSuffix b₁ = sndSuffix b₂ := by
      funext i
      have h1 := hsupp_eq (a₀ + b₁) (hsub a₀ ha₀ b₁ hb₁) i
      have h2 := hsupp_eq (a₀ + b₂) (hsub a₀ ha₀ b₂ hb₂) i
      have hpf : fstPrefix (a₀ + b₁) = fstPrefix (a₀ + b₂) := by
        funext j
        simp only [fstPrefix, Pi.add_apply]
        rw [show b₁ (Fin.castAdd t j) = b₂ (Fin.castAdd t j) from congrFun hfst j]
      rw [hpf, ← h2] at h1
      have h3 := bitEquiv.symm.injective h1
      simp only [sndSuffix, Pi.add_apply] at h3
      exact add_left_cancel h3
    funext idx
    refine Fin.addCases (fun j ↦ congrFun hfst j) (fun j ↦ congrFun hsnd j) idx
  -- Show `P i x + P i y = P i (x + y) + (h i + P i g + P i 0)` on `A₀ × B₀` via
  -- `quad_shift_sum_identity`.
  let y : Fin t → ZMod 2 := fun i ↦ h i + P i g + P i 0
  have hA₀B₀ : ∀ x ∈ A₀, ∀ z ∈ B₀, ∀ i : Fin t, P i x + P i z = P i (x + z) + y i := by
    intro x hx z hz i
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz
    have h1 := hsupp_eq (a + b₀) (hsub a ha b₀ hb₀) i
    have h2 := hsupp_eq (a₀ + b) (hsub a₀ ha₀ b hb) i
    have h3 := hsupp_eq (a + b) (hsub a ha b hb) i
    have hfst_add (u v : BitString (k + t)) :
        fstPrefix (u + v) = fstPrefix u + fstPrefix v := rfl
    have hfst1 : g + fstPrefix (a₀ + a) = fstPrefix (a + b₀) := by
      dsimp only [g]; rw [hfst_add, hfst_add, hfst_add]
      calc (fstPrefix a₀ + fstPrefix b₀) + (fstPrefix a₀ + fstPrefix a)
          = (fstPrefix a₀ + fstPrefix a₀) + (fstPrefix a + fstPrefix b₀) := by abel
        _ = fstPrefix a + fstPrefix b₀ := by rw [BitString.add_self, zero_add]
    have hfst2 : g + fstPrefix (b₀ + b) = fstPrefix (a₀ + b) := by
      dsimp only [g]; rw [hfst_add, hfst_add, hfst_add]
      calc (fstPrefix a₀ + fstPrefix b₀) + (fstPrefix b₀ + fstPrefix b)
          = (fstPrefix b₀ + fstPrefix b₀) + (fstPrefix a₀ + fstPrefix b) := by abel
        _ = fstPrefix a₀ + fstPrefix b := by rw [BitString.add_self, zero_add]
    have hfst3 : g + fstPrefix (a₀ + a) + fstPrefix (b₀ + b) = fstPrefix (a + b) := by
      dsimp only [g]; rw [hfst_add, hfst_add, hfst_add, hfst_add]
      calc (fstPrefix a₀ + fstPrefix b₀) + (fstPrefix a₀ + fstPrefix a) +
            (fstPrefix b₀ + fstPrefix b)
          = (fstPrefix a₀ + fstPrefix a₀) + (fstPrefix b₀ + fstPrefix b₀) +
            (fstPrefix a + fstPrefix b) := by abel
        _ = fstPrefix a + fstPrefix b := by
            rw [BitString.add_self, BitString.add_self, zero_add, zero_add]
    have hsnd_sum : bitEquiv.symm (sndSuffix (a + b₀) i) + bitEquiv.symm (sndSuffix (a₀ + b) i) =
        bitEquiv.symm (sndSuffix (a + b) i) + h i := by
      simp only [h, sndSuffix, Pi.add_apply, map_add]
      ring
    have hshifted : P i (g + fstPrefix (a₀ + a)) + P i (g + fstPrefix (b₀ + b)) =
        P i (g + fstPrefix (a₀ + a) + fstPrefix (b₀ + b)) + h i := by
      rw [hfst3, hfst1, hfst2, ← h1, ← h2, ← h3]
      exact hsnd_sum
    have hid := quad_shift_sum_identity (hP_deg i) g (fstPrefix (a₀ + a)) (fstPrefix (b₀ + b))
    have h2p3 := zmod2_add_self (P i (g + fstPrefix (a₀ + a) + fstPrefix (b₀ + b)))
    have h2p4 := zmod2_add_self (P i (fstPrefix (a₀ + a) + fstPrefix (b₀ + b)))
    have h2pg := zmod2_add_self (P i g)
    have h2p0 := zmod2_add_self (P i 0)
    dsimp only [y]
    linear_combination hshifted - hid + h2p3 - h2p4 - h2pg - h2p0
  obtain ⟨U, V, hAU, hBV, hUV⟩ := prop_poly_map_sumset_is_affine P hP_deg y A₀ B₀ hA₀B₀
  have hUne : (U : Set (BitString k)).Nonempty :=
    ⟨fstPrefix (a₀ + a₀), hAU (Finset.mem_image_of_mem _ ha₀)⟩
  have hVne : (V : Set (BitString k)).Nonempty :=
    ⟨fstPrefix (b₀ + b₀), hBV (Finset.mem_image_of_mem _ hb₀)⟩
  have hU_dim : c * (k : ℝ) / (t : ℝ) ≤ (finrank Bool U.direction : ℝ) := by
    have hcard_le : #A₀ ≤ Fintype.card U := by
      have h1 : A₀ ⊆ Finset.univ.filter (· ∈ U) := fun x hx ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAU hx⟩
      exact (Finset.card_le_card h1).trans_eq (Fintype.card_subtype _).symm
    have hU_card : Fintype.card U = 2 ^ finrank Bool U.direction := by
      obtain ⟨u₀, hu₀⟩ := hUne
      let e : U.direction ≃ U :=
        { toFun := fun v ↦ ⟨v.1 +ᵥ u₀, AffineSubspace.vadd_mem_of_mem_direction v.2 hu₀⟩
          invFun := fun u ↦ ⟨u.1 -ᵥ u₀, AffineSubspace.vsub_mem_direction u.2 hu₀⟩
          left_inv := fun v ↦ Subtype.ext (vadd_vsub v.1 u₀)
          right_inv := fun u ↦ Subtype.ext (vsub_vadd u.1 u₀) }
      rw [← Fintype.card_congr e, ← Nat.card_eq_fintype_card, natCard_submodule_bool]
    have hpow : (2 : ℝ) ^ (c * (k : ℝ) / (t : ℝ)) ≤ (2 : ℝ) ^ (finrank Bool U.direction : ℝ) := by
      have hkt_le : c * (k : ℝ) / (t : ℝ) ≤ c * ((k + t : ℕ) : ℝ) / (t : ℝ) := by
        gcongr
        exact_mod_cast Nat.le_add_right k t
      calc (2 : ℝ) ^ (c * (k : ℝ) / (t : ℝ))
          ≤ (2 : ℝ) ^ (c * ((k + t : ℕ) : ℝ) / (t : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hkt_le
        _ ≤ (#A : ℝ) := hA
        _ = (#A₀ : ℝ) := by rw [hA₀_card]
        _ ≤ (Fintype.card U : ℝ) := by exact_mod_cast hcard_le
        _ = (2 : ℝ) ^ (finrank Bool U.direction : ℝ) := by
            rw [hU_card, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
    exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hpow
  have hV_dim : c * (k : ℝ) / (t : ℝ) ≤ (finrank Bool V.direction : ℝ) := by
    have hcard_le : #B₀ ≤ Fintype.card V := by
      have h1 : B₀ ⊆ Finset.univ.filter (· ∈ V) := fun x hx ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBV hx⟩
      exact (Finset.card_le_card h1).trans_eq (Fintype.card_subtype _).symm
    have hV_card : Fintype.card V = 2 ^ finrank Bool V.direction := by
      obtain ⟨v₀, hv₀⟩ := hVne
      let e : V.direction ≃ V :=
        { toFun := fun v ↦ ⟨v.1 +ᵥ v₀, AffineSubspace.vadd_mem_of_mem_direction v.2 hv₀⟩
          invFun := fun u ↦ ⟨u.1 -ᵥ v₀, AffineSubspace.vsub_mem_direction u.2 hv₀⟩
          left_inv := fun v ↦ Subtype.ext (vadd_vsub v.1 v₀)
          right_inv := fun u ↦ Subtype.ext (vsub_vadd u.1 v₀) }
      rw [← Fintype.card_congr e, ← Nat.card_eq_fintype_card, natCard_submodule_bool]
    have hpow : (2 : ℝ) ^ (c * (k : ℝ) / (t : ℝ)) ≤ (2 : ℝ) ^ (finrank Bool V.direction : ℝ) := by
      have hkt_le : c * (k : ℝ) / (t : ℝ) ≤ c * ((k + t : ℕ) : ℝ) / (t : ℝ) := by
        gcongr
        exact_mod_cast Nat.le_add_right k t
      calc (2 : ℝ) ^ (c * (k : ℝ) / (t : ℝ))
          ≤ (2 : ℝ) ^ (c * ((k + t : ℕ) : ℝ) / (t : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hkt_le
        _ ≤ (#B : ℝ) := hB
        _ = (#B₀ : ℝ) := by rw [hB₀_card]
        _ ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard_le
        _ = (2 : ℝ) ^ (finrank Bool V.direction : ℝ) := by
            rw [hV_card, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
    exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hpow
  obtain ⟨i, u, hu, v, hv, hne⟩ := hP_good U V hUne hVne hU_dim hV_dim y
  exact hne (by
    have h1 := hUV u hu v hv i
    have h2 := zmod2_add_self (y i)
    linear_combination -h1 - h2)

/-- **Theorem 5.10** (`thm:quadratic-nobf-sumset-disperser-lower-bound`,
`sections/impossibility.tex:154-158`): for any `c₁ > 0`, there exist `c₂ > 0` and `N₀` such that
for all `n ≥ N₀`, there exists a degree-`2` binary polynomial NOBF source `X` on `n` bits with
`minEntropy X ≥ n - c₂ * n / log₂ n` whose support contains no sumset `A + B` with
`|A| ≥ n ^ c₁` and `|B| ≥ n ^ c₁`. -/
theorem thm_quadratic_nobf_sumset_disperser_lower_bound {c₁ : ℝ} (hc₁ : 0 < c₁) :
    ∃ (c₂ : ℝ) (N₀ : ℕ), 0 < c₂ ∧
      ∀ n ≥ N₀,
        ∃ X : PMF (BitString n),
          (∃ k, IsBinaryPolyNOBFSource 2 k X ∧
            (n : ℝ) - c₂ * (n : ℝ) / Real.logb 2 (n : ℝ) ≤ (k : ℝ)) ∧
          ∀ A B : Finset (BitString n),
            (n : ℝ) ^ c₁ ≤ (A.card : ℝ) →
            (n : ℝ) ^ c₁ ≤ (B.card : ℝ) →
            ¬ (∀ a ∈ A, ∀ b ∈ B, a + b ∈ X.support) := by
  obtain ⟨c, hc_pos, hgen⟩ := prop_quadratic_nobf_no_sumset_general
  let c₂ : ℝ := 2 * c / c₁
  have hc₂_pos : 0 < c₂ := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let M : ℕ := max 4 (Nat.ceil (4 * c₂ + 4))
  let K : ℕ := Nat.ceil (((2 / Real.log 2) * (2 / c₂)) ^ 2) + 1
  let N₀ : ℕ := max (2 ^ M) K
  refine ⟨c₂, N₀, hc₂_pos, fun n hn ↦ ?_⟩
  have hn4 : 4 ≤ n := by
    have hM4 : 4 ≤ M := le_max_left _ _
    have : 4 ≤ 2 ^ M := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ M := Nat.pow_le_pow_right two_pos (by omega)
    exact this.trans ((le_max_left _ _).trans hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_ge : (M : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have h1 : (2 : ℝ) ^ M ≤ (n : ℝ) := by exact_mod_cast (le_max_left _ _).trans hn
    rw [← Real.logb_two_pow M]
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) h1
  have hlog_pos : 0 < Real.logb 2 (n : ℝ) := by
    have hM4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_left 4 _
    linarith
  set tReal : ℝ := c₂ * (n : ℝ) / Real.logb 2 (n : ℝ)
  have htReal_le : tReal ≤ (n : ℝ) / 4 := by
    have hM_ge : 4 * c₂ + 4 ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 4 _)
    dsimp only [tReal]
    rw [div_le_iff₀ hlog_pos]
    nlinarith
  have htReal_ge2 : 2 ≤ tReal := by
    have hlog_le : Real.log (n : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
      have hy_pos : 0 < (n : ℝ) ^ ((1 : ℝ) / 2) := by positivity
      have h1 : Real.log ((n : ℝ) ^ ((1 : ℝ) / 2)) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
        linarith [Real.log_le_sub_one_of_pos hy_pos]
      rw [Real.log_rpow hn_pos] at h1
      linarith
    have hlogb_le : Real.logb 2 (n : ℝ) ≤ (2 / Real.log 2) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [Real.logb, div_le_iff₀ hlog2_pos]
      calc Real.log (n : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 2) := hlog_le
        _ = (2 / Real.log 2) * (n : ℝ) ^ ((1 : ℝ) / 2) * Real.log 2 := by field_simp
    have hC_le : (2 / Real.log 2) * (2 / c₂) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
      have hnK : ((2 / Real.log 2) * (2 / c₂)) ^ 2 ≤ (n : ℝ) := by
        have hK1 : ((2 / Real.log 2) * (2 / c₂)) ^ 2 ≤ (K : ℝ) := by
          have : ((2 / Real.log 2) * (2 / c₂)) ^ 2 ≤
              (Nat.ceil (((2 / Real.log 2) * (2 / c₂)) ^ 2) : ℝ) := Nat.le_ceil _
          have hK_eq : (K : ℝ) = (Nat.ceil (((2 / Real.log 2) * (2 / c₂)) ^ 2) : ℝ) + 1 := by
            dsimp only [K]; push_cast; rfl
          linarith
        exact hK1.trans (by exact_mod_cast (le_max_right _ _).trans hn)
      have hsq : (((2 / Real.log 2) * (2 / c₂)) ^ 2) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow (by positivity) hnK (by norm_num)
      rwa [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
        show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at hsq
    have hhalf_sq : (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos, show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, Real.rpow_one]
    have hdenom : Real.logb 2 (n : ℝ) ≤ (c₂ / 2) * (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hC_le
        (show 0 ≤ (c₂ / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) by positivity)
      calc Real.logb 2 (n : ℝ) ≤ (2 / Real.log 2) * (n : ℝ) ^ ((1 : ℝ) / 2) := hlogb_le
        _ = (2 / Real.log 2) * (2 / c₂) * ((c₂ / 2) * (n : ℝ) ^ ((1 : ℝ) / 2)) := by field_simp
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) * ((c₂ / 2) * (n : ℝ) ^ ((1 : ℝ) / 2)) := hmul
        _ = (c₂ / 2) * ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2)) := by ring
        _ = (c₂ / 2) * (n : ℝ) := by rw [hhalf_sq]
    dsimp only [tReal]
    rw [le_div_iff₀ hlog_pos]
    linarith
  set t : ℕ := Nat.floor tReal
  have ht_pos : 0 < t := Nat.floor_pos.mpr (by linarith)
  have ht_le_real : (t : ℝ) ≤ tReal := Nat.floor_le (by positivity)
  have ht_ge_half : tReal / 2 ≤ (t : ℝ) := by
    have hlt := Nat.lt_floor_add_one tReal
    linarith
  have h4t : 4 * t ≤ n := by
    have : ((4 * t : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
    exact_mod_cast this
  let k : ℕ := n - t
  have htk : t < k := by omega
  have hkt : k + t = n := Nat.sub_add_cancel (by omega)
  obtain ⟨X, hnobf, -, hno⟩ := hgen ht_pos htk
  have hk_ge : (n : ℝ) - c₂ * (n : ℝ) / Real.logb 2 (n : ℝ) ≤ (k : ℝ) := by
    have hkn : (n : ℝ) - (t : ℝ) = (k : ℝ) := by
      have : (k : ℝ) + (t : ℝ) = (n : ℝ) := by exact_mod_cast hkt
      linarith
    linarith [ht_le_real]
  have hpow_le : (2 : ℝ) ^ (c * ((k + t : ℕ) : ℝ) / (t : ℝ)) ≤ (n : ℝ) ^ c₁ := by
    have hexp_le : c * ((k + t : ℕ) : ℝ) / (t : ℝ) ≤ c₁ * Real.logb 2 (n : ℝ) := by
      have ht_ge : c * (n : ℝ) / (c₁ * Real.logb 2 (n : ℝ)) ≤ (t : ℝ) := by
        have hEq : tReal / 2 = c * (n : ℝ) / (c₁ * Real.logb 2 (n : ℝ)) := by
          dsimp only [tReal, c₂]
          field_simp
        rwa [← hEq]
      rw [hkt, div_le_iff₀ (by exact_mod_cast ht_pos)]
      have h1 := (div_le_iff₀ (by positivity : 0 < c₁ * Real.logb 2 (n : ℝ))).mp ht_ge
      linarith
    calc (2 : ℝ) ^ (c * ((k + t : ℕ) : ℝ) / (t : ℝ))
        ≤ (2 : ℝ) ^ (c₁ * Real.logb 2 (n : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      _ = ((2 : ℝ) ^ Real.logb 2 (n : ℝ)) ^ c₁ := by
          rw [mul_comm, Real.rpow_mul two_pos.le]
      _ = (n : ℝ) ^ c₁ := by
          rw [Real.rpow_logb two_pos (by norm_num) hn_pos]
  have hcast : ∀ {n₁ n₂ : ℕ} (_ : n₁ = n₂) {X₁ : PMF (BitString n₁)},
      (IsBinaryPolyNOBFSource 2 k X₁ ∧
        ∀ A B : Finset (BitString n₁), (n : ℝ) ^ c₁ ≤ (A.card : ℝ) →
          (n : ℝ) ^ c₁ ≤ (B.card : ℝ) → ¬ (∀ a ∈ A, ∀ b ∈ B, a + b ∈ X₁.support)) →
      ∃ X₂ : PMF (BitString n₂),
        (∃ k', IsBinaryPolyNOBFSource 2 k' X₂ ∧
          (n : ℝ) - c₂ * (n : ℝ) / Real.logb 2 (n : ℝ) ≤ (k' : ℝ)) ∧
        ∀ A B : Finset (BitString n₂), (n : ℝ) ^ c₁ ≤ (A.card : ℝ) →
          (n : ℝ) ^ c₁ ≤ (B.card : ℝ) → ¬ (∀ a ∈ A, ∀ b ∈ B, a + b ∈ X₂.support) := by
    rintro n₁ _ rfl X₁ ⟨h1, h2⟩
    exact ⟨X₁, ⟨k, h1, hk_ge⟩, h2⟩
  exact hcast hkt ⟨hnobf, fun A B hA hB ↦ hno A B (hpow_le.trans hA) (hpow_le.trans hB)⟩


end Papers.arxiv_2309_11019
