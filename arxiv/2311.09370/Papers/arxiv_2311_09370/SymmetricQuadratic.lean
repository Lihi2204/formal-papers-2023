module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Ivanov, Liam Pavlovic, Emanuele
   Viola, "On correlation bounds against polynomials", arXiv:2311.09370,
   https://arxiv.org/abs/2311.09370. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2311_09370.Defs
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Choose
import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.ExpectPi
import Mathlib.Algebra.CharP.Two
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic Polynomial Graphs and Symmetric Quadratic Correlations (`arXiv:2311.09370`, §§3–5.1)

This module formalizes:
* Section 3 & Section 5.2: the quadratic polynomial graph `quadGraph`, Proposition 14, and Claim 16.
* Section 4: Lemma 17,
  Theorem 5 Items 1(a)–(c), and Corollary 20.
* Section 5.1: directional restrictions `r ∈ {0, 1, *}^n`, `c(p, r)`, and `v_φ(r)`.
-/

public section

namespace Papers.arxiv_2311_09370

open Cslib.BitString Finset PaperLib PaperLib.BooleanFunction
open scoped BigOperators

/-! ### Quadratic polynomial graph, Proposition 14, and Claim 16 -/

/-- Basis unit vector `e^{(i)} ∈ {0, 1}^n` with `true` solely at coordinate `i`. -/
def singleBit {n : ℕ} (i : Fin n) : Cslib.BitString n :=
  fun j ↦ decide (j = i)

/-- Pointwise characterization `singleBit i j = decide (j = i)`. -/
theorem singleBit_apply {n : ℕ} (i j : Fin n) :
    singleBit i j = decide (j = i) := by
  rfl

@[simp]
theorem singleBit_self {n : ℕ} (i : Fin n) :
    singleBit i i = true := by
  simp [singleBit]

theorem singleBit_of_ne {n : ℕ} {i j : Fin n} (h : j ≠ i) :
    singleBit i j = false := by
  simp [singleBit, h]

@[simp]
theorem weight_singleBit {n : ℕ} (i : Fin n) :
    weight (singleBit i) = 1 := by
  rw [weight]
  have hflt : (univ.filter fun m : Fin n ↦ singleBit i m = true) = {i} := by
    ext m
    simp [singleBit]
  rw [hflt, card_singleton]

theorem weight_singleBit_add {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    weight (singleBit i + singleBit j) = 2 := by
  rw [weight]
  have hflt : (univ.filter fun m : Fin n ↦ (singleBit i + singleBit j) m = true) = {i, j} := by
    ext m
    by_cases hmi : m = i
    · subst hmi
      simp only [mem_filter, mem_univ, true_and, Pi.add_apply, singleBit_self,
        singleBit_of_ne hij, mem_insert, mem_singleton, true_or, iff_true]
      rfl
    · by_cases hmj : m = j
      · subst hmj
        simp only [mem_filter, mem_univ, true_and, Pi.add_apply, singleBit_of_ne (Ne.symm hij),
          singleBit_self, mem_insert, mem_singleton, or_true, iff_true]
        rfl
      · simp only [mem_filter, mem_univ, true_and, Pi.add_apply, singleBit_of_ne hmi,
          singleBit_of_ne hmj, mem_insert, mem_singleton, hmi, hmj, or_self, iff_false]
        decide
  rw [hflt, card_pair hij]

/-- Second-order difference `p(e_i + e_j) + p(e_i) + p(e_j) + p(0) ∈ ZMod 2` detecting whether the
degree-`2` monomial `x_i x_j` (`i ≠ j`) appears in `p`. -/
def quadEdgeCoeff {n : ℕ} (p : BoolPoly n) (i j : Fin n) : ZMod 2 :=
  p (singleBit i + singleBit j) + p (singleBit i) + p (singleBit j) + p 0

/-- Explicit formula for `quadEdgeCoeff`. -/
theorem quadEdgeCoeff_eq {n : ℕ} (p : BoolPoly n) (i j : Fin n) :
    quadEdgeCoeff p i j =
      p (singleBit i + singleBit j) + p (singleBit i) + p (singleBit j) + p 0 := by
  rfl

/-- **Polynomial graph `G_p`** (`corr_may17.tex:1170-1177`): simple graph on `Fin n` where `i` and
`j` are adjacent iff `i ≠ j` and the quadratic monomial `x_i x_j` has coefficient `1` in `p`. -/
def quadGraph {n : ℕ} (p : BoolPoly n) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ quadEdgeCoeff p i j = 1
  symm := ⟨fun i j h ↦ ⟨h.1.symm, by
    have heq : quadEdgeCoeff p j i = quadEdgeCoeff p i j := by
      unfold quadEdgeCoeff
      rw [add_comm (singleBit j) (singleBit i)]
      ring
    exact heq.trans h.2⟩⟩
  loopless := ⟨fun i h ↦ h.1 rfl⟩

/-- Adjacency characterization for `quadGraph`. -/
theorem quadGraph_adj {n : ℕ} (p : BoolPoly n) (i j : Fin n) :
    (quadGraph p).Adj i j ↔ i ≠ j ∧ quadEdgeCoeff p i j = 1 := by
  rfl

instance instDecidableRelQuadGraphAdj {n : ℕ} (p : BoolPoly n) :
    DecidableRel (quadGraph p).Adj :=
  fun i j ↦ by
    rw [quadGraph_adj]
    infer_instance

/-- Adding any linear polynomial `ℓ` leaves `quadGraph` unchanged (`corr_may17.tex:1174`). -/
theorem quadGraph_add_of_isLinearPoly {n : ℕ} (p ℓ : BoolPoly n) (hℓ : IsLinearPoly n ℓ) :
    quadGraph (p + ℓ) = quadGraph p := by
  have hℓ_edge : ∀ i j : Fin n, i ≠ j → quadEdgeCoeff ℓ i j = 0 := by
    intro i j _
    have hspan : ∀ f ∈ lowDegree (ZMod 2) (Fin n) 1, quadEdgeCoeff f i j = 0 := by
      intro f hf
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
      · rintro _ ⟨S, hS, rfl⟩
        unfold quadEdgeCoeff
        have hle1 : #S ≤ 1 := hS
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
        · rw [card_eq_zero.mp h0]
          simp [CharTwo.add_self_eq_zero]
        · obtain ⟨k, rfl⟩ := card_eq_one.mp h1
          simp only [monomial_singleton, Pi.add_apply, Pi.zero_apply, bool_zero_eq_false,
            bitVal_false, bitVal_zmod2_add]
          generalize bitVal (ZMod 2) (singleBit i k) = u, bitVal (ZMod 2) (singleBit j k) = v
          revert u v; decide
      · simp [quadEdgeCoeff]
      · intro f₁ f₂ _ _ h1 h2
        have hadd : quadEdgeCoeff (f₁ + f₂) i j = quadEdgeCoeff f₁ i j + quadEdgeCoeff f₂ i j := by
          unfold quadEdgeCoeff
          simp only [Pi.add_apply]
          ring
        rw [hadd, h1, h2, add_zero]
      · intro c f _ hf0
        have hsmul : quadEdgeCoeff (c • f) i j = c * quadEdgeCoeff f i j := by
          unfold quadEdgeCoeff
          simp only [Pi.smul_apply, smul_eq_mul]
          ring
        rw [hsmul, hf0, mul_zero]
    exact hspan ℓ hℓ
  ext i j
  simp only [quadGraph]
  refine and_congr_right fun hij ↦ ?_
  have hadd : quadEdgeCoeff (p + ℓ) i j = quadEdgeCoeff p i j + quadEdgeCoeff ℓ i j := by
    unfold quadEdgeCoeff
    simp only [Pi.add_apply]
    ring
  rw [hadd, hℓ_edge i j hij, add_zero]

/-- The quadratic graph of `e^2` is the complete graph `⊤` (`corr_may17.tex:1096`). -/
@[simp]
theorem quadGraph_e2 (n : ℕ) : quadGraph (e2 n) = ⊤ := by
  ext i j
  simp only [quadGraph, SimpleGraph.top_adj, and_iff_left_iff_imp]
  intro hij
  unfold quadEdgeCoeff
  rw [e2_eq_choose, e2_eq_choose, e2_eq_choose, e2_eq_choose]
  have hw0 : weight (0 : Cslib.BitString n) = 0 := by simp [weight]
  rw [hw0, weight_singleBit i, weight_singleBit j, weight_singleBit_add hij]
  decide

/-- A quadratic polynomial `p` has `quadGraph p = ⊤` iff `p = e2 n + ℓ` for some linear polynomial
`ℓ` (`corr_may17.tex:1091-1093, 1307-1308`). -/
theorem quadGraph_eq_top_iff_exists_linear {n : ℕ} {p : BoolPoly n} (hp : IsQuadraticPoly n p) :
    quadGraph p = ⊤ ↔ ∃ ℓ : BoolPoly n, IsLinearPoly n ℓ ∧ p = e2 n + ℓ := by
  constructor
  · intro htop
    refine ⟨p - e2 n, ?_, by ext x; simp⟩
    let q := p - e2 n
    have hq_quad : IsQuadraticPoly n q := Submodule.sub_mem _ hp (isDegreeLE_esymmPoly n 2)
    let qLin : BoolPoly n := fun x ↦
      q 0 + ∑ i : Fin n, (q (singleBit i) + q 0) * bitVal (ZMod 2) (x i)
    have hqLin_mem : IsLinearPoly n qLin := by
      have hqLin_eq : qLin = constPoly n (q 0) +
          ∑ i : Fin n, (q (singleBit i) + q 0) •
            (fun x : Cslib.BitString n ↦ bitVal (ZMod 2) (x i)) := by
        funext x
        simp [qLin, Finset.sum_apply]
      rw [hqLin_eq]
      refine (lowDegree (ZMod 2) (Fin n) 1).add_mem (const_mem_lowDegree 1 (q 0)) ?_
      refine (lowDegree (ZMod 2) (Fin n) 1).sum_mem fun i _ ↦ ?_
      exact (lowDegree (ZMod 2) (Fin n) 1).smul_mem (q (singleBit i) + q 0)
        (bitVal_mem_lowDegree (R := ZMod 2) i)
    have hdiff : q - qLin = 0 := by
      refine eq_zero_of_mem_lowDegree_of_forall_weight_le
        (Submodule.sub_mem _ hq_quad (lowDegree_mono (by decide) hqLin_mem)) ?_
      intro x hx
      interval_cases hwx : weight x
      · have hx0 : x = 0 := by
          funext i
          by_contra hxi
          have htrue : x i = true := Bool.eq_true_of_not_eq_false hxi
          have hpos : 0 < weight x := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, htrue⟩⟩
          omega
        subst hx0
        simp [qLin, bitVal_false]
      · have hex1 : ∃ i : Fin n, x = singleBit i := by
          obtain ⟨i, hi⟩ := card_eq_one.mp hwx
          refine ⟨i, funext fun m ↦ ?_⟩
          have hm : m ∈ univ.filter (fun k ↦ x k = true) ↔ m = i := by rw [hi, mem_singleton]
          by_cases hmi : m = i
          · subst hmi
            rw [singleBit_self]
            exact (mem_filter.mp (hm.mpr rfl)).2
          · have hnot : ¬ x m = true := fun ht ↦ hmi (hm.mp (mem_filter.mpr ⟨mem_univ m, ht⟩))
            rw [singleBit_of_ne hmi, Bool.eq_false_iff.mpr hnot]
        obtain ⟨i, rfl⟩ := hex1
        simp only [Pi.sub_apply, qLin]
        have hsum : (∑ m : Fin n, (q (singleBit m) + q 0) * bitVal (ZMod 2) (singleBit i m)) =
            q (singleBit i) + q 0 := by
          rw [sum_eq_single i]
          · rw [singleBit_self, bitVal_true, mul_one]
          · intro m _ hmi
            rw [singleBit_of_ne hmi, bitVal_false, mul_zero]
          · intro hi
            exact absurd (mem_univ i) hi
        rw [hsum]
        have : q 0 + (q (singleBit i) + q 0) = q (singleBit i) := by
          calc
            q 0 + (q (singleBit i) + q 0) = q (singleBit i) + (q 0 + q 0) := by ring
            _ = q (singleBit i) := by rw [CharTwo.add_self_eq_zero, add_zero]
        rw [this, sub_self]
      · obtain ⟨S, hS_eq⟩ : ∃ S : Finset (Fin n),
            S = univ.filter (fun k ↦ x k = true) := ⟨_, rfl⟩
        have hScard : #S = 2 := hS_eq ▸ hwx
        obtain ⟨i, j, hij, hSij⟩ := card_eq_two.mp hScard
        have hx_ij : x = singleBit i + singleBit j := by
          funext m
          have hmS : x m = true ↔ m = i ∨ m = j := by
            have : m ∈ S ↔ x m = true := by rw [hS_eq, mem_filter]; simp
            rw [← this, hSij]
            simp
          by_cases hmi : m = i
          · subst hmi
            rw [hmS.mpr (Or.inl rfl), Pi.add_apply, singleBit_self, singleBit_of_ne hij]
            rfl
          · by_cases hmj : m = j
            · subst hmj
              rw [hmS.mpr (Or.inr rfl), Pi.add_apply, singleBit_of_ne (Ne.symm hij),
                singleBit_self]
              rfl
            · have hxm : x m = false :=
                Bool.eq_false_iff.mpr fun ht ↦ (hmS.mp ht).elim hmi hmj
              rw [hxm, Pi.add_apply, singleBit_of_ne hmi, singleBit_of_ne hmj]
              rfl
        subst hx_ij
        have hp_adj : (quadGraph p).Adj i j := by
          rw [htop, SimpleGraph.top_adj]
          exact hij
        have he2_adj : (quadGraph (e2 n)).Adj i j := by
          rw [quadGraph_e2, SimpleGraph.top_adj]
          exact hij
        have hq_edge : quadEdgeCoeff q i j = 0 := by
          have hsub_edge : quadEdgeCoeff q i j =
              quadEdgeCoeff p i j - quadEdgeCoeff (e2 n) i j := by
            unfold quadEdgeCoeff q
            simp only [Pi.sub_apply]
            ring
          rw [hsub_edge, hp_adj.2, he2_adj.2, sub_self]
        simp only [Pi.sub_apply, qLin]
        have hsum : (∑ m : Fin n,
            (q (singleBit m) + q 0) * bitVal (ZMod 2) ((singleBit i + singleBit j) m)) =
            (q (singleBit i) + q 0) + (q (singleBit j) + q 0) := by
          rw [← sum_subset (subset_univ ({i, j} : Finset (Fin n)))]
          · rw [sum_pair hij]
            have h1 : (singleBit i + singleBit j) i = true := by
              rw [Pi.add_apply, singleBit_self, singleBit_of_ne hij]; rfl
            have h2 : (singleBit i + singleBit j) j = true := by
              rw [Pi.add_apply, singleBit_of_ne (Ne.symm hij), singleBit_self]; rfl
            rw [h1, h2, bitVal_true, mul_one, mul_one]
          · intro m _ hm_not
            have hmi : m ≠ i := fun h ↦ hm_not (by simp [h])
            have hmj : m ≠ j := fun h ↦ hm_not (by simp [h])
            have h0 : (singleBit i + singleBit j) m = false := by
              rw [Pi.add_apply, singleBit_of_ne hmi, singleBit_of_ne hmj]; rfl
            rw [h0, bitVal_false, mul_zero]
        rw [hsum]
        unfold quadEdgeCoeff at hq_edge
        have hchar : q (singleBit i + singleBit j) =
            q 0 + ((q (singleBit i) + q 0) + (q (singleBit j) + q 0)) := by
          revert hq_edge
          generalize q (singleBit i + singleBit j) = a, q (singleBit i) = b,
            q (singleBit j) = c, q 0 = d
          revert a b c d
          decide
        rw [hchar, sub_self]
    have hq_eq : p - e2 n = qLin := sub_eq_zero.mp hdiff
    rwa [hq_eq]
  · rintro ⟨ℓ, hℓ, rfl⟩
    rw [quadGraph_add_of_isLinearPoly (e2 n) ℓ hℓ, quadGraph_e2]

/-- Linear coefficient `p_{y, i} ∈ ZMod 2` of `x_i` in the directional derivative `p_y` of a
quadratic polynomial `p` (`corr_may17.tex:868-870`): sum of `y_j` over neighbors `j` of `i` in
`quadGraph p`. -/
def derivLinCoeff {n : ℕ} (p : BoolPoly n) (y : Cslib.BitString n) (i : Fin n) : ZMod 2 :=
  ∑ j ∈ (quadGraph p).neighborFinset i, bitVal (ZMod 2) (y j)

/-- Neighbor-sum formula for `derivLinCoeff`. -/
theorem derivLinCoeff_eq_sum {n : ℕ} (p : BoolPoly n) (y : Cslib.BitString n) (i : Fin n) :
    derivLinCoeff p y i = ∑ j ∈ (quadGraph p).neighborFinset i, bitVal (ZMod 2) (y j) := by
  rfl

/-- Adding a linear polynomial `ℓ` leaves `derivLinCoeff` unchanged. -/
theorem derivLinCoeff_add_of_isLinearPoly {n : ℕ} (p ℓ : BoolPoly n) (hℓ : IsLinearPoly n ℓ)
    (y : Cslib.BitString n) (i : Fin n) :
    derivLinCoeff (p + ℓ) y i = derivLinCoeff p y i := by
  unfold derivLinCoeff
  have hnb : (quadGraph (p + ℓ)).neighborFinset i = (quadGraph p).neighborFinset i := by
    ext j
    simp [SimpleGraph.mem_neighborFinset, quadGraph_add_of_isLinearPoly p ℓ hℓ]
  rw [hnb]

/-- Taking a directional derivative reduces degree by `1`: if `IsDegreeLE n (d + 1) p`, then
`IsDegreeLE n d (polyDeriv p y)`. -/
theorem isDegreeLE_polyDeriv {n d : ℕ} {p : BoolPoly n} (hp : IsDegreeLE n (d + 1) p)
    (y : Cslib.BitString n) :
    IsDegreeLE n d (polyDeriv p y) := by
  let L : BoolPoly n →ₗ[ZMod 2] BoolPoly n :=
    { toFun := fun f ↦ polyDeriv f y
      map_add' := fun f g ↦ polyDeriv_add f g y
      map_smul' := fun c f ↦ funext fun x ↦ by
        simp only [polyDeriv_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add] }
  suffices hspan : lowDegree (ZMod 2) (Fin n) (d + 1) ≤
      (lowDegree (ZMod 2) (Fin n) d).comap L from hspan hp
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨S, hS, rfl⟩
  change polyDeriv (monomial (ZMod 2) S) y ∈ lowDegree (ZMod 2) (Fin n) d
  have hexp : polyDeriv (monomial (ZMod 2) S) y =
      ∑ T ∈ S.powerset.erase S,
        (∏ j ∈ S \ T, bitVal (ZMod 2) (y j)) • monomial (ZMod 2) T := by
    funext x
    simp only [polyDeriv_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hshift : monomial (ZMod 2) S (x + y) =
        ∑ T ∈ S.powerset,
          (∏ j ∈ S \ T, bitVal (ZMod 2) (y j)) * monomial (ZMod 2) T x := by
      unfold monomial
      simp only [Pi.add_apply, bitVal_zmod2_add]
      rw [prod_add]
      refine sum_congr rfl fun T _ ↦ ?_
      rw [mul_comm]
    rw [hshift, ← sum_erase_add _ _ (mem_powerset_self S), sdiff_self, Finset.bot_eq_empty,
      prod_empty, one_mul, add_comm (∑ _ ∈ _, _) (monomial (ZMod 2) S x), ← add_assoc,
      CharTwo.add_self_eq_zero, zero_add]
  rw [hexp]
  refine Submodule.sum_mem _ fun T hT ↦ Submodule.smul_mem _ _ ?_
  have hTsub : T ⊂ S := Finset.ssubset_iff_subset_ne.mpr
    ⟨mem_powerset.mp (mem_of_mem_erase hT), ne_of_mem_erase hT⟩
  have hTcard : #T ≤ d := Nat.lt_succ_iff.mp ((card_lt_card hTsub).trans_le hS)
  exact monomial_mem_lowDegree hTcard

/-- For any quadratic polynomial `p`, `polyDeriv p y` is affine-linear with constant term
`p 0 + p y` and linear coefficients `derivLinCoeff p y i` (`corr_may17.tex:868-870`). -/
theorem polyDeriv_eq_of_isQuadraticPoly {n : ℕ} {p : BoolPoly n} (hp : IsQuadraticPoly n p)
    (y x : Cslib.BitString n) :
    polyDeriv p y x =
      polyDeriv p y 0 + ∑ i : Fin n, derivLinCoeff p y i * bitVal (ZMod 2) (x i) := by
  have hlin : IsLinearPoly n (polyDeriv p y) := isDegreeLE_polyDeriv hp y
  let rhs : BoolPoly n := fun z ↦
    polyDeriv p y 0 + ∑ i : Fin n, derivLinCoeff p y i * bitVal (ZMod 2) (z i)
  have hrhs_lin : IsLinearPoly n rhs := by
    have hrhs_eq : rhs = constPoly n (polyDeriv p y 0) +
        ∑ i : Fin n, derivLinCoeff p y i •
          (fun z : Cslib.BitString n ↦ bitVal (ZMod 2) (z i)) := by
      funext z
      simp [rhs, Finset.sum_apply]
    rw [hrhs_eq]
    refine (lowDegree (ZMod 2) (Fin n) 1).add_mem (const_mem_lowDegree 1 _) ?_
    exact (lowDegree (ZMod 2) (Fin n) 1).sum_mem fun i _ ↦
      (lowDegree (ZMod 2) (Fin n) 1).smul_mem _ (bitVal_mem_lowDegree (R := ZMod 2) i)
  have hdiff : polyDeriv p y - rhs = 0 := by
    refine eq_zero_of_mem_lowDegree_of_forall_weight_le (Submodule.sub_mem _ hlin hrhs_lin) ?_
    intro z hz
    interval_cases hwz : weight z
    · have hz0 : z = 0 := by
        funext i
        by_contra hzi
        have htrue : z i = true := Bool.eq_true_of_not_eq_false hzi
        have hpos : 0 < weight z := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, htrue⟩⟩
        omega
      subst hz0
      simp [rhs, bitVal_false]
    · obtain ⟨i, rfl⟩ : ∃ i : Fin n, z = singleBit i := by
        obtain ⟨i, hi⟩ := card_eq_one.mp hwz
        refine ⟨i, funext fun m ↦ ?_⟩
        have hm : m ∈ univ.filter (fun k ↦ z k = true) ↔ m = i := by rw [hi, mem_singleton]
        by_cases hmi : m = i
        · subst hmi
          rw [singleBit_self]
          exact (mem_filter.mp (hm.mpr rfl)).2
        · have hnot : ¬ z m = true := fun ht ↦ hmi (hm.mp (mem_filter.mpr ⟨mem_univ m, ht⟩))
          rw [singleBit_of_ne hmi, Bool.eq_false_iff.mpr hnot]
      simp only [Pi.sub_apply, rhs]
      have hsum : (∑ m : Fin n, derivLinCoeff p y m * bitVal (ZMod 2) (singleBit i m)) =
          derivLinCoeff p y i := by
        rw [sum_eq_single i]
        · rw [singleBit_self, bitVal_true, mul_one]
        · intro m _ hmi
          rw [singleBit_of_ne hmi, bitVal_false, mul_zero]
        · intro hi
          exact absurd (mem_univ i) hi
      rw [hsum]
      suffices hpt : ∀ q ∈ lowDegree (ZMod 2) (Fin n) 2,
          polyDeriv q y (singleBit i) = polyDeriv q y 0 + derivLinCoeff q y i by
        rw [hpt p hp, sub_self]
      intro q hq
      have hcoeff_eq : ∀ f : BoolPoly n,
          derivLinCoeff f y i =
            ∑ j ∈ univ.erase i, quadEdgeCoeff f i j * bitVal (ZMod 2) (y j) := by
        intro f
        unfold derivLinCoeff
        have hflt : (quadGraph f).neighborFinset i =
            (univ.erase i).filter (fun j ↦ quadEdgeCoeff f i j = 1) := by
          ext j
          rw [SimpleGraph.mem_neighborFinset, quadGraph_adj, mem_filter, mem_erase]
          simp only [mem_univ, and_true]
          exact and_congr_left fun _ ↦ ne_comm
        rw [hflt, sum_filter]
        refine sum_congr rfl fun j _ ↦ ?_
        rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (quadEdgeCoeff f i j) with h | h <;>
          simp [h]
      rw [hcoeff_eq]
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
      · rintro _ ⟨S, hS, rfl⟩
        have hSle : #S ≤ 2 := hS
        rcases (by omega : #S = 0 ∨ #S = 1 ∨ #S = 2) with h0 | h1 | h2
        · rw [card_eq_zero.mp h0]
          simp [polyDeriv_apply, quadEdgeCoeff, CharTwo.add_self_eq_zero]
        · obtain ⟨k, rfl⟩ := card_eq_one.mp h1
          have hedge0 : ∀ j ∈ univ.erase i, quadEdgeCoeff (monomial (ZMod 2) {k}) i j = 0 := by
            intro j _
            unfold quadEdgeCoeff
            simp only [monomial_singleton, Pi.add_apply, Pi.zero_apply, bool_zero_eq_false,
              bitVal_false, bitVal_zmod2_add]
            generalize bitVal (ZMod 2) (singleBit i k) = u, bitVal (ZMod 2) (singleBit j k) = v
            revert u v; decide
          rw [sum_eq_zero fun j hj ↦ by rw [hedge0 j hj, zero_mul], add_zero]
          simp only [polyDeriv_apply, monomial_singleton, Pi.add_apply, zero_add, Pi.zero_apply,
            bool_zero_eq_false, bitVal_false, bitVal_zmod2_add]
          generalize bitVal (ZMod 2) (singleBit i k) = u, bitVal (ZMod 2) (y k) = v
          revert u v; decide
        · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp h2
          have hpair : monomial (ZMod 2) {a, b} =
              fun w : Cslib.BitString n ↦ bitVal (ZMod 2) (w a) * bitVal (ZMod 2) (w b) := by
            funext w
            simp [monomial, prod_pair hab]
          simp only [hpair]
          by_cases hia : i = a
          · subst hia
            have hsum_ab :
                (∑ j ∈ univ.erase i,
                    quadEdgeCoeff (fun w : Cslib.BitString n ↦
                      bitVal (ZMod 2) (w i) * bitVal (ZMod 2) (w b)) i j *
                      bitVal (ZMod 2) (y j)) = bitVal (ZMod 2) (y b) := by
              rw [sum_eq_single b]
              · unfold quadEdgeCoeff
                simp only [Pi.add_apply, Pi.zero_apply, bool_zero_eq_false, bitVal_zmod2_add,
                  singleBit_self, singleBit_of_ne hab, singleBit_of_ne hab.symm,
                  bitVal_true, bitVal_false]
                generalize bitVal (ZMod 2) (y b) = v
                revert v; decide
              · intro j hj hjb
                have hji : j ≠ i := ne_of_mem_erase hj
                unfold quadEdgeCoeff
                simp only [Pi.add_apply, Pi.zero_apply, bool_zero_eq_false, bitVal_zmod2_add,
                  singleBit_self, singleBit_of_ne hab.symm, singleBit_of_ne hji.symm,
                  singleBit_of_ne hjb.symm, bitVal_true, bitVal_false]
                generalize bitVal (ZMod 2) (y j) = v
                revert v; decide
              · intro hb_not
                exact absurd (mem_erase.mpr ⟨hab.symm, mem_univ b⟩) hb_not
            rw [hsum_ab]
            simp only [polyDeriv_apply, Pi.add_apply, zero_add, Pi.zero_apply, bool_zero_eq_false,
              bitVal_zmod2_add, singleBit_self, singleBit_of_ne hab.symm, bitVal_true, bitVal_false]
            generalize bitVal (ZMod 2) (y i) = u, bitVal (ZMod 2) (y b) = v
            revert u v; decide
          · by_cases hib : i = b
            · subst hib
              have hsum_ab :
                  (∑ j ∈ univ.erase i,
                      quadEdgeCoeff (fun w : Cslib.BitString n ↦
                        bitVal (ZMod 2) (w a) * bitVal (ZMod 2) (w i)) i j *
                        bitVal (ZMod 2) (y j)) = bitVal (ZMod 2) (y a) := by
                rw [sum_eq_single a]
                · unfold quadEdgeCoeff
                  simp only [Pi.add_apply, Pi.zero_apply, bool_zero_eq_false, bitVal_zmod2_add,
                    singleBit_self, singleBit_of_ne hab, singleBit_of_ne hab.symm,
                    bitVal_true, bitVal_false]
                  generalize bitVal (ZMod 2) (y a) = v
                  revert v; decide
                · intro j hj hja
                  have hji : j ≠ i := ne_of_mem_erase hj
                  unfold quadEdgeCoeff
                  simp only [Pi.add_apply, Pi.zero_apply, bool_zero_eq_false, bitVal_zmod2_add,
                    singleBit_self, singleBit_of_ne hab, singleBit_of_ne hji.symm,
                    singleBit_of_ne hja.symm, bitVal_true, bitVal_false]
                  generalize bitVal (ZMod 2) (y j) = v
                  revert v; decide
                · intro ha_not
                  exact absurd (mem_erase.mpr ⟨hab, mem_univ a⟩) ha_not
              rw [hsum_ab]
              simp only [polyDeriv_apply, Pi.add_apply, zero_add, Pi.zero_apply, bool_zero_eq_false,
                bitVal_zmod2_add, singleBit_self, singleBit_of_ne hab, bitVal_true, bitVal_false]
              generalize bitVal (ZMod 2) (y a) = u, bitVal (ZMod 2) (y i) = v
              revert u v; decide
            · have hsum_0 :
                  (∑ j ∈ univ.erase i,
                      quadEdgeCoeff (fun w : Cslib.BitString n ↦
                        bitVal (ZMod 2) (w a) * bitVal (ZMod 2) (w b)) i j *
                        bitVal (ZMod 2) (y j)) = 0 := by
                refine sum_eq_zero fun j _ ↦ ?_
                unfold quadEdgeCoeff
                simp only [Pi.add_apply, Pi.zero_apply, bool_zero_eq_false, bitVal_false,
                  bitVal_zmod2_add, singleBit_of_ne (Ne.symm hia), singleBit_of_ne (Ne.symm hib)]
                generalize bitVal (ZMod 2) (singleBit j a) = u,
                  bitVal (ZMod 2) (singleBit j b) = v, bitVal (ZMod 2) (y j) = w
                revert u v w; decide
              rw [hsum_0, add_zero]
              simp only [polyDeriv_apply, Pi.add_apply, zero_add, Pi.zero_apply, bool_zero_eq_false,
                bitVal_false, bitVal_zmod2_add, singleBit_of_ne (Ne.symm hia),
                singleBit_of_ne (Ne.symm hib)]
      · simp [polyDeriv_apply, quadEdgeCoeff]
      · intro f₁ f₂ _ _ h1 h2
        have hedge_add : ∀ j, quadEdgeCoeff (f₁ + f₂) i j =
            quadEdgeCoeff f₁ i j + quadEdgeCoeff f₂ i j := fun j ↦ by
          unfold quadEdgeCoeff; simp only [Pi.add_apply]; ring
        simp only [polyDeriv_add, Pi.add_apply, hedge_add, add_mul, sum_add_distrib]
        rw [h1, h2]
        ring
      · intro c f _ hf1
        have hedge_smul : ∀ j, quadEdgeCoeff (c • f) i j = c * quadEdgeCoeff f i j := fun j ↦ by
          unfold quadEdgeCoeff; simp only [Pi.smul_apply, smul_eq_mul]; ring
        have hderiv_smul : ∀ w, polyDeriv (c • f) y w = c * polyDeriv f y w := fun w ↦ by
          simp only [polyDeriv_apply, Pi.smul_apply, smul_eq_mul, mul_add]
        simp_rw [hderiv_smul, hedge_smul, mul_assoc, ← mul_sum]
        rw [hf1, mul_add]
  exact sub_eq_zero.mp (congrFun hdiff x)

@[simp]
private lemma zmod2_beq_zero_zero : ((0 : ZMod 2) == 0) = true :=
  rfl

@[simp]
private lemma zmod2_beq_one_zero : ((1 : ZMod 2) == 0) = false :=
  rfl

/-- Single-coordinate factor `𝔼_{b : Bool} (-1)^{c · b} ω^{b - (b ⊕ y_i)}` appearing in Proposition
14 (`\label{prop:table}`, `corr_may17.tex:878-886`). -/
noncomputable def coordFactor (φ : ℝ) (c : ZMod 2) (yi : Bool) : ℂ :=
  𝔼 b : Bool,
    ((-1 : ℂ) ^ (c * bitVal (ZMod 2) b).val) *
      Complex.exp ((φ : ℂ) * Complex.I * ((b.toNat : ℂ) - ((b + yi).toNat : ℂ)))

/-- **Proposition 14** (`corr_may17.tex:883-901`): exact evaluation of the
four possible values of `coordFactor φ c yi`. -/
theorem coordFactor_eq (φ : ℝ) (c : ZMod 2) (yi : Bool) :
    coordFactor φ c yi =
      match c == 0, yi with
      | true, false => 1
      | false, false => 0
      | true, true => (Real.cos φ : ℂ)
      | false, true => -Complex.I * (Real.sin φ : ℂ) := by
  unfold coordFactor
  rw [Fintype.expect_bool]
  have hb_ff : (false + false : Bool) = false := rfl
  have hb_tf : (true + false : Bool) = true := rfl
  have hb_ft : (false + true : Bool) = true := rfl
  have hb_tt : (true + true : Bool) = false := rfl
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) c with rfl | rfl <;> cases yi
  · rw [hb_ff, hb_tf]
    simp
  · rw [hb_ft, hb_tt, zero_mul, zero_mul, ZMod.val_zero, pow_zero, one_mul, one_mul,
      zmod2_beq_zero_zero]
    dsimp only
    simp only [Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one, zero_sub,
      sub_zero, mul_neg, mul_one]
    rw [Complex.ofReal_cos, Complex.cos, neg_mul]
    ring
  · rw [hb_ff, hb_tf, one_mul, one_mul, bitVal_false, bitVal_true, ZMod.val_zero, zmod2_val_one]
    have hc1 : ((1 : ZMod 2) == 0) = false := rfl
    rw [hc1]
    simp
  · rw [hb_ft, hb_tt, one_mul, one_mul, bitVal_false, bitVal_true, ZMod.val_zero, zmod2_val_one,
      pow_zero, pow_one, one_mul, neg_one_mul]
    have hc1 : ((1 : ZMod 2) == 0) = false := rfl
    rw [hc1]
    dsimp only
    simp only [Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one, zero_sub,
      sub_zero, mul_neg, mul_one]
    rw [Complex.ofReal_sin, Complex.sin]
    ring_nf
    rw [Complex.I_sq]
    ring

/-- Product factorization of `c_y(p)` for any quadratic polynomial `p` (`corr_may17.tex:875-877`).
-/
theorem contrib_eq_prod_coordFactor {n : ℕ} (φ : ℝ) {p : BoolPoly n} (hp : IsQuadraticPoly n p)
    (y : Cslib.BitString n) :
    contrib n φ p y =
      polySignC (polyDeriv p y) 0 *
        ∏ i : Fin n, coordFactor φ (derivLinCoeff p y i) (y i) := by
  rw [contrib_eq_expect]
  have hterm : ∀ x : Cslib.BitString n,
      polySignC (polyDeriv p y) x *
        Complex.exp ((φ : ℂ) * Complex.I * ((weight x : ℂ) - (weight (x + y) : ℂ))) =
      polySignC (polyDeriv p y) 0 *
        ∏ i : Fin n,
          ((-1 : ℂ) ^ (derivLinCoeff p y i * bitVal (ZMod 2) (x i)).val) *
            Complex.exp ((φ : ℂ) * Complex.I *
              (((x i).toNat : ℂ) - (((x i + y i).toNat : ℂ)))) := by
    intro x
    have hlin := polyDeriv_eq_of_isQuadraticPoly hp y x
    have hsign : polySignC (polyDeriv p y) x =
        polySignC (polyDeriv p y) 0 *
          ∏ i : Fin n, (-1 : ℂ) ^ (derivLinCoeff p y i * bitVal (ZMod 2) (x i)).val := by
      rw [polySignC_apply, polySignC_apply, hlin, zmod2_neg_one_pow_add]
      congr 1
      -- Induct over `Finset.univ` using `zmod2_neg_one_pow_add`.
      have hsum_pow : ∀ s : Finset (Fin n),
          (-1 : ℂ) ^ (∑ i ∈ s, derivLinCoeff p y i * bitVal (ZMod 2) (x i)).val =
            ∏ i ∈ s, (-1 : ℂ) ^ (derivLinCoeff p y i * bitVal (ZMod 2) (x i)).val := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert i s hi ih =>
          rw [sum_insert hi, prod_insert hi, zmod2_neg_one_pow_add, ih]
      exact hsum_pow univ
    have hexp : Complex.exp ((φ : ℂ) * Complex.I * ((weight x : ℂ) - (weight (x + y) : ℂ))) =
        ∏ i : Fin n,
          Complex.exp ((φ : ℂ) * Complex.I *
            (((x i).toNat : ℂ) - (((x i + y i).toNat : ℂ)))) := by
      rw [← Complex.exp_sum, weight_eq_sum_toNat, weight_eq_sum_toNat]
      congr 1
      simp only [Nat.cast_sum, Pi.add_apply, ← sum_sub_distrib, mul_sum]
    rw [hsign, hexp, mul_assoc, prod_mul_distrib]
  simp_rw [hterm]
  rw [← mul_expect, ← Fintype.prod_expect
    (fun i : Fin n ↦ fun b : Bool ↦
      ((-1 : ℂ) ^ (derivLinCoeff p y i * bitVal (ZMod 2) b).val) *
        Complex.exp ((φ : ℂ) * Complex.I * ((b.toNat : ℂ) - (((b + y i).toNat : ℂ)))))]
  unfold coordFactor
  rfl

/-- If `y i = false` and `derivLinCoeff p y i = 1`, then `contrib n φ p y = 0` (Row 2 of
Proposition 14, `corr_may17.tex:895`). -/
theorem contrib_eq_zero_of_false_of_derivLinCoeff_eq_one {n : ℕ} (φ : ℝ) {p : BoolPoly n}
    (hp : IsQuadraticPoly n p) {y : Cslib.BitString n} {i : Fin n} (hyi : y i = false)
    (hci : derivLinCoeff p y i = 1) :
    contrib n φ p y = 0 := by
  rw [contrib_eq_prod_coordFactor φ hp y]
  have h0 : coordFactor φ (derivLinCoeff p y i) (y i) = 0 := by
    rw [hci, hyi, coordFactor_eq]
    rfl
  rw [prod_eq_zero (mem_univ i) h0, mul_zero]

/-- Norm of `coordFactor φ c yi` for every `c ∈ ZMod 2` and `yi ∈ Bool`. -/
theorem norm_coordFactor (φ : ℝ) (c : ZMod 2) (yi : Bool) :
    ‖coordFactor φ c yi‖ =
      match c == 0, yi with
      | true, false => 1
      | false, false => 0
      | true, true => |Real.cos φ|
      | false, true => |Real.sin φ| := by
  rw [coordFactor_eq]
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) c with rfl | rfl <;> cases yi
  · simp
  · have hc0 : ((0 : ZMod 2) == 0) = true := rfl
    rw [hc0]
    dsimp only
    rw [Complex.norm_real, Real.norm_eq_abs]
  · simp
  · have hc1 : ((1 : ZMod 2) == 0) = false := rfl
    rw [hc1]
    dsimp only
    rw [neg_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

/-- **Claim 16 (`\label{claim:trivial-maximum}`, general `φ`)** (`corr_may17.tex:916-919`):
for any quadratic polynomial `p`, direction `y`, and angle `φ`,
`‖c_y(p)‖ ≤ max(|sin φ|, |cos φ|) ^ weight y`. -/
theorem norm_contrib_le_max_abs_pow_weight {n : ℕ} (φ : ℝ) {p : BoolPoly n}
    (hp : IsQuadraticPoly n p) (y : Cslib.BitString n) :
    ‖contrib n φ p y‖ ≤ max |Real.sin φ| |Real.cos φ| ^ weight y := by
  rw [contrib_eq_prod_coordFactor φ hp y, norm_mul, norm_polySignC, one_mul, norm_prod]
  let M : ℝ := max |Real.sin φ| |Real.cos φ|
  have hM0 : 0 ≤ M := le_max_of_le_left (abs_nonneg _)
  have hpt : ∀ i : Fin n, ‖coordFactor φ (derivLinCoeff p y i) (y i)‖ ≤ M ^ (y i).toNat := by
    intro i
    rw [norm_coordFactor]
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (derivLinCoeff p y i) with hc | hc <;>
      cases y i <;> rw [hc]
    · simp
    · simp [M]
    · simp
    · simp [M]
  calc
    ∏ i : Fin n, ‖coordFactor φ (derivLinCoeff p y i) (y i)‖
        ≤ ∏ i : Fin n, M ^ (y i).toNat :=
          prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hpt i
    _ = M ^ weight y := by rw [prod_pow_eq_pow_sum, ← weight_eq_sum_toNat]

/-- **Claim 16 (`\label{claim:trivial-maximum}`, `φ ∈ [0, π/2]`)** (`corr_may17.tex:916-919`):
for `φ ∈ [0, π/2]` and quadratic `p`, `‖c_y(p)‖ ≤ max(sin φ, cos φ) ^ weight y`. -/
theorem norm_contrib_le_max_pow_weight {n : ℕ} {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ Real.pi / 2)
    {p : BoolPoly n} (hp : IsQuadraticPoly n p) (y : Cslib.BitString n) :
    ‖contrib n φ p y‖ ≤ max (Real.sin φ) (Real.cos φ) ^ weight y := by
  have hsin : 0 ≤ Real.sin φ :=
    Real.sin_nonneg_of_mem_Icc ⟨hφ0, hφ1.trans (by linarith [Real.pi_pos])⟩
  have hcos : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hφ1⟩
  simpa [abs_of_nonneg hsin, abs_of_nonneg hcos] using norm_contrib_le_max_abs_pow_weight φ hp y

/-! ### Section 4: Contributions & Correlations of Symmetric Quadratic Polynomials -/

private lemma derivLinCoeff_e2 (n : ℕ) (y : Cslib.BitString n) (i : Fin n) :
    derivLinCoeff (e2 n) y i = ((weight y : ZMod 2) + bitVal (ZMod 2) (y i)) := by
  unfold derivLinCoeff
  have hnb : (quadGraph (e2 n)).neighborFinset i = univ.erase i := by
    ext j
    simp only [SimpleGraph.mem_neighborFinset, quadGraph_e2, SimpleGraph.top_adj, mem_erase,
      mem_univ, and_true, ne_eq]
    tauto
  rw [hnb]
  have hsum : (∑ j ∈ univ.erase i, bitVal (ZMod 2) (y j)) + bitVal (ZMod 2) (y i) =
      ∑ j : Fin n, bitVal (ZMod 2) (y j) :=
    sum_erase_add univ (fun j ↦ bitVal (ZMod 2) (y j)) (mem_univ i)
  have hall : (∑ j : Fin n, bitVal (ZMod 2) (y j)) = (weight y : ZMod 2) := by
    rw [← e1_eq_sum, e1_eq_weight]
  calc
    (∑ j ∈ univ.erase i, bitVal (ZMod 2) (y j))
        = (∑ j ∈ univ.erase i, bitVal (ZMod 2) (y j)) + bitVal (ZMod 2) (y i) +
            bitVal (ZMod 2) (y i) := by
          rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    _ = (weight y : ZMod 2) + bitVal (ZMod 2) (y i) := by rw [hsum, hall]

/-- **Lemma 17, Item 1**
(`corr_may17.tex:967-968`): if `Even (weight y)`, then `c_y(e^2) = (sin φ)^{weight y}` and
`c_y(e^2 + e^1) = (sin φ)^{weight y}`. -/
theorem contrib_e2_of_even {n : ℕ} (φ : ℝ) {y : Cslib.BitString n} (hy : Even (weight y)) :
    contrib n φ (e2 n) y = (Real.sin φ : ℂ) ^ weight y ∧
      contrib n φ (e2 n + e1 n) y = (Real.sin φ : ℂ) ^ weight y := by
  obtain ⟨k, hwy⟩ := hy
  have hwy2 : weight y = 2 * k := by omega
  have hwy_zmod : (weight y : ZMod 2) = 0 := by
    rw [hwy2, two_mul]
    push_cast
    exact CharTwo.add_self_eq_zero _
  have hprod_val :
      (∏ i : Fin n, coordFactor φ (derivLinCoeff (e2 n) y i) (y i)) =
        ((-Complex.I) ^ weight y) * ((Real.sin φ : ℂ) ^ weight y) := by
    have hpt : ∀ i : Fin n,
        coordFactor φ (derivLinCoeff (e2 n) y i) (y i) =
          ((-Complex.I) * (Real.sin φ : ℂ)) ^ (y i).toNat := fun i ↦ by
      rw [derivLinCoeff_e2, hwy_zmod, zero_add]
      cases y i <;> simp [coordFactor_eq, bitVal_false, bitVal_true]
    simp_rw [hpt]
    rw [prod_pow_eq_pow_sum, ← weight_eq_sum_toNat, mul_pow]
  -- Evaluate constant sign `(-1)^{\binom{2k}{2}} * (-i)^{2k} = (-1)^k * (-1)^k = 1`.
  have hchoose_sign : (-1 : ℂ) ^ ((weight y).choose 2 : ZMod 2).val * (-Complex.I) ^ weight y =
      1 := by
    rw [zmod2_neg_one_pow_natCast, hwy2]
    have hch : (2 * k).choose 2 = k * (2 * k - 1) := by
      rw [Nat.choose_two_right, mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    have hpar : (-1 : ℂ) ^ ((2 * k).choose 2) = (-1 : ℂ) ^ k := by
      cases k with
      | zero => simp
      | succ m =>
        rw [hch]
        have hmul_eq : (m + 1) * (2 * (m + 1) - 1) = m + 1 + 2 * ((m + 1) * m) := by
          change (m + 1) * (2 * m + 1) = m + 1 + 2 * ((m + 1) * m)
          ring
        rw [hmul_eq, pow_add, pow_mul]
        simp
    have hIpow : (-Complex.I) ^ (2 * k) = (-1 : ℂ) ^ k := by
      rw [pow_mul]
      have : (-Complex.I) ^ 2 = -1 := by
        rw [sq, neg_mul_neg, Complex.I_mul_I]
      rw [this]
    rw [hpar, hIpow, ← mul_pow]
    simp
  have hconst_e2 : polySignC (polyDeriv (e2 n) y) 0 =
      (-1 : ℂ) ^ ((weight y).choose 2 : ZMod 2).val := by
    rw [polySignC_apply, polyDeriv_apply, zero_add, e2_eq_choose, e2_eq_choose]
    have hw0 : weight (0 : Cslib.BitString n) = 0 := by simp [weight]
    rw [hw0]
    simp
  have hconst_e21 : polySignC (polyDeriv (e2 n + e1 n) y) 0 =
      (-1 : ℂ) ^ ((weight y).choose 2 : ZMod 2).val := by
    rw [polySignC_apply, polyDeriv_apply]
    simp only [Pi.add_apply, zero_add, e2_eq_choose, e1_eq_weight, hwy_zmod, add_zero]
    have hw0 : weight (0 : Cslib.BitString n) = 0 := by simp [weight]
    rw [hw0]
    simp
  constructor
  · rw [contrib_eq_prod_coordFactor φ (isDegreeLE_esymmPoly n 2) y, hconst_e2, hprod_val,
      ← mul_assoc, hchoose_sign, one_mul]
  · have hq : IsQuadraticPoly n (e2 n + e1 n) :=
      Submodule.add_mem _ (isDegreeLE_esymmPoly n 2)
        (lowDegree_mono (by decide) (isDegreeLE_esymmPoly n 1))
    rw [contrib_eq_prod_coordFactor φ hq y, hconst_e21]
    simp_rw [derivLinCoeff_add_of_isLinearPoly (e2 n) (e1 n) (isDegreeLE_esymmPoly n 1)]
    rw [hprod_val, ← mul_assoc, hchoose_sign, one_mul]

/-- **Lemma 17, Item 2**
(`corr_may17.tex:969-970`): if `Odd (weight y)` and `weight y < n`, then `c_y(e^2) = 0` and
`c_y(e^2 + e^1) = 0`. -/
theorem contrib_e2_of_odd_lt {n : ℕ} (φ : ℝ) {y : Cslib.BitString n} (hy : Odd (weight y))
    (hlt : weight y < n) :
    contrib n φ (e2 n) y = 0 ∧ contrib n φ (e2 n + e1 n) y = 0 := by
  have hex0 : ∃ i : Fin n, y i = false := by
    by_contra hall
    push Not at hall
    have htrue : ∀ i : Fin n, y i = true := fun i ↦ Bool.eq_true_of_not_eq_false (hall i)
    have hwn : weight y = n := by
      simp [weight, htrue]
    omega
  obtain ⟨i, hyi⟩ := hex0
  obtain ⟨k, hwy⟩ := hy
  have hwy_zmod : (weight y : ZMod 2) = 1 := by
    rw [hwy, two_mul]
    push_cast
    rw [CharTwo.add_self_eq_zero, zero_add]
  have hci : derivLinCoeff (e2 n) y i = 1 := by
    rw [derivLinCoeff_e2, hwy_zmod, hyi, bitVal_false, add_zero]
  constructor
  · exact contrib_eq_zero_of_false_of_derivLinCoeff_eq_one φ (isDegreeLE_esymmPoly n 2) hyi hci
  · have hq : IsQuadraticPoly n (e2 n + e1 n) :=
      Submodule.add_mem _ (isDegreeLE_esymmPoly n 2)
        (lowDegree_mono (by decide) (isDegreeLE_esymmPoly n 1))
    refine contrib_eq_zero_of_false_of_derivLinCoeff_eq_one φ hq hyi ?_
    rwa [derivLinCoeff_add_of_isLinearPoly (e2 n) (e1 n) (isDegreeLE_esymmPoly n 1)]

/-- **Lemma 17, Items 3 & 4**
(`corr_may17.tex:971-974`, with the sharp `+\gamma^n` exponent from the proof on line 1002):
if `weight y = n` and `Odd n`, then `c_y(e^2) = (-1)^{n(n-1)/2} (cos φ)^n` and
`c_y(e^2 + e^1) = -(-1)^{n(n-1)/2} (cos φ)^n`. Specifically:
* if `n % 4 = 1`, `c_y(e^2) = (cos φ)^n` and `c_y(e^2 + e^1) = -(cos φ)^n`;
* if `n % 4 = 3`, `c_y(e^2) = -(cos φ)^n` and `c_y(e^2 + e^1) = +(cos φ)^n`. -/
theorem contrib_e2_of_weight_eq_odd {n : ℕ} (φ : ℝ) {y : Cslib.BitString n} (hwy : weight y = n)
    (hn : Odd n) :
    (n % 4 = 1 →
      contrib n φ (e2 n) y = (Real.cos φ : ℂ) ^ n ∧
        contrib n φ (e2 n + e1 n) y = -(Real.cos φ : ℂ) ^ n) ∧
    (n % 4 = 3 →
      contrib n φ (e2 n) y = -(Real.cos φ : ℂ) ^ n ∧
        contrib n φ (e2 n + e1 n) y = (Real.cos φ : ℂ) ^ n) := by
  have hy_all : ∀ i : Fin n, y i = true := by
    intro i
    by_contra hnot
    have hsub : (univ.filter fun j : Fin n ↦ y j = true) ⊆ univ.erase i := by
      intro j hj
      exact mem_erase.mpr ⟨fun hji ↦ hnot (hji ▸ (mem_filter.mp hj).2), mem_univ j⟩
    have hlt : weight y < n := by
      calc
        weight y ≤ #(univ.erase i) := card_le_card hsub
        _ < #univ := card_erase_lt_of_mem (mem_univ i)
        _ = n := by simp
    omega
  obtain ⟨k, hnk⟩ := hn
  have hn_zmod : (n : ZMod 2) = 1 := by
    rw [hnk, two_mul]
    push_cast
    rw [CharTwo.add_self_eq_zero, zero_add]
  have hprod : (∏ i : Fin n, coordFactor φ (derivLinCoeff (e2 n) y i) (y i)) =
      (Real.cos φ : ℂ) ^ n := by
    have hpt : ∀ i : Fin n, coordFactor φ (derivLinCoeff (e2 n) y i) (y i) = (Real.cos φ : ℂ) := by
      intro i
      rw [derivLinCoeff_e2, hwy, hn_zmod, hy_all i, bitVal_true,
        CharTwo.add_self_eq_zero, coordFactor_eq]
      rfl
    simp [hpt]
  have hq : IsQuadraticPoly n (e2 n + e1 n) :=
    Submodule.add_mem _ (isDegreeLE_esymmPoly n 2)
      (lowDegree_mono (by decide) (isDegreeLE_esymmPoly n 1))
  have hprod2 : (∏ i : Fin n, coordFactor φ (derivLinCoeff (e2 n + e1 n) y i) (y i)) =
      (Real.cos φ : ℂ) ^ n := by
    simp_rw [derivLinCoeff_add_of_isLinearPoly (e2 n) (e1 n) (isDegreeLE_esymmPoly n 1)]
    exact hprod
  have hw0 : weight (0 : Cslib.BitString n) = 0 := by simp [weight]
  constructor
  · intro hm1
    obtain ⟨q, hnq⟩ : ∃ q, n = 4 * q + 1 := ⟨n / 4, by omega⟩
    have hch_even : Even (n.choose 2) := by
      rw [hnq, Nat.choose_two_right]
      change Even ((4 * q + 1) * (4 * q) / 2)
      have hmul : (4 * q + 1) * (4 * q) = 2 * (2 * (q * (4 * q + 1))) := by ring
      rw [hmul, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      exact ⟨q * (4 * q + 1), by ring⟩
    have hsign_e2 : polySignC (polyDeriv (e2 n) y) 0 = 1 := by
      rw [polySignC_apply, polyDeriv_apply, zero_add, e2_eq_choose, e2_eq_choose, hw0, hwy]
      simp only [Nat.choose_zero_succ, Nat.cast_zero, zero_add, zmod2_neg_one_pow_natCast]
      exact hch_even.neg_one_pow
    have hsign_e21 : polySignC (polyDeriv (e2 n + e1 n) y) 0 = -1 := by
      rw [polySignC_apply, polyDeriv_apply]
      simp only [Pi.add_apply, zero_add, e2_eq_choose, e1_eq_weight, hw0, hwy,
        Nat.choose_zero_succ, Nat.cast_zero, zero_add]
      rw [zmod2_neg_one_pow_add, zmod2_neg_one_pow_natCast, hch_even.neg_one_pow, hn_zmod]
      simp
    constructor
    · rw [contrib_eq_prod_coordFactor φ (isDegreeLE_esymmPoly n 2) y, hsign_e2, hprod, one_mul]
    · rw [contrib_eq_prod_coordFactor φ hq y, hsign_e21, hprod2, neg_one_mul]
  · intro hm3
    obtain ⟨q, hnq⟩ : ∃ q, n = 4 * q + 3 := ⟨n / 4, by omega⟩
    have hch_odd : Odd (n.choose 2) := by
      rw [hnq, Nat.choose_two_right]
      change Odd ((4 * q + 3) * (4 * q + 2) / 2)
      have hmul : (4 * q + 3) * (4 * q + 2) =
          2 * (2 * ((4 * q + 3) * q + 2 * q + 1) + 1) := by ring
      rw [hmul, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      exact ⟨(4 * q + 3) * q + 2 * q + 1, rfl⟩
    have hsign_e2 : polySignC (polyDeriv (e2 n) y) 0 = -1 := by
      rw [polySignC_apply, polyDeriv_apply, zero_add, e2_eq_choose, e2_eq_choose, hw0, hwy]
      simp only [Nat.choose_zero_succ, Nat.cast_zero, zero_add, zmod2_neg_one_pow_natCast]
      exact hch_odd.neg_one_pow
    have hsign_e21 : polySignC (polyDeriv (e2 n + e1 n) y) 0 = 1 := by
      rw [polySignC_apply, polyDeriv_apply]
      simp only [Pi.add_apply, zero_add, e2_eq_choose, e1_eq_weight, hw0, hwy,
        Nat.choose_zero_succ, Nat.cast_zero, zero_add]
      rw [zmod2_neg_one_pow_add, zmod2_neg_one_pow_natCast, hch_odd.neg_one_pow, hn_zmod]
      simp
    constructor
    · rw [contrib_eq_prod_coordFactor φ (isDegreeLE_esymmPoly n 2) y, hsign_e2, hprod, neg_one_mul]
    · rw [contrib_eq_prod_coordFactor φ hq y, hsign_e21, hprod2, one_mul]

/-- Formalization-note witness for Lemma 17 Item 4 (`corr_may17.tex:974`): at `n = 3`, `φ = π / 3`,
and `y = (true, true, true)`, `c_y(e^2 + e^1) = (cos(π/3))^3 = 1/8 ≠ 1/2 = cos(π/3)` (confirming the
`^n` exponent omitted in the typeset display `+\gamma` on line 974). -/
theorem contrib_e2_add_e1_three_ne_unpowered_cos :
    let y : Cslib.BitString 3 := fun _ ↦ true
    contrib 3 (Real.pi / 3) (e2 3 + e1 3) y = (1 / 8 : ℂ) ∧
      contrib 3 (Real.pi / 3) (e2 3 + e1 3) y ≠ (Real.cos (Real.pi / 3) : ℂ) := by
  dsimp only
  have hwy : weight (fun _ : Fin 3 ↦ true) = 3 := by simp [weight]
  have h := ((contrib_e2_of_weight_eq_odd (Real.pi / 3) hwy ⟨1, by ring⟩).2 rfl).2
  rw [h, Real.cos_pi_div_three]
  constructor <;> norm_num

/-- **Theorem 5, Item 1(a)** (`corr_may17.tex:402`):
for `n` even, `C_φ(e^2) = √(v_φ)` and `C_φ(e^2 + e^1) = √(v_φ)`. -/
theorem modCorr_e2_of_even {n : ℕ} (hn : Even n) (φ : ℝ) :
    modCorr n φ (e2 n) = Real.sqrt (vPhi n φ) ∧
      modCorr n φ (e2 n + e1 n) = Real.sqrt (vPhi n φ) := by
  have hsq : modCorr n φ (e2 n) ^ 2 = vPhi n φ ∧ modCorr n φ (e2 n + e1 n) ^ 2 = vPhi n φ := by
    rw [modCorr_sq_eq_expect_contrib_re, modCorr_sq_eq_expect_contrib_re,
      vPhi_eq_sum_evenWeightStrings]
    have hsplit : ∀ s : BoolPoly n,
        (∀ y : Cslib.BitString n, Even (weight y) → (contrib n φ s y).re = Real.sin φ ^ weight y) →
        (∀ y : Cslib.BitString n, Odd (weight y) → (contrib n φ s y).re = 0) →
        (𝔼 y : Cslib.BitString n, (contrib n φ s y).re) =
          (∑ y ∈ evenWeightStrings n, Real.sin φ ^ weight y) / 2 ^ n := by
      intro s hev hodd
      rw [expect_eq_sum_div_card, card_univ, card_bitString, Nat.cast_pow, Nat.cast_ofNat]
      congr 1
      rw [← sum_filter_add_sum_filter_not univ (fun y : Cslib.BitString n ↦ Even (weight y))]
      have h1 : (∑ y ∈ univ.filter (fun y : Cslib.BitString n ↦ Even (weight y)),
          (contrib n φ s y).re) = ∑ y ∈ evenWeightStrings n, Real.sin φ ^ weight y :=
        sum_congr rfl fun y hy ↦ hev y (mem_filter.mp hy).2
      have h2 : (∑ y ∈ univ.filter (fun y : Cslib.BitString n ↦ ¬Even (weight y)),
          (contrib n φ s y).re) = 0 :=
        sum_eq_zero fun y hy ↦ hodd y (Nat.not_even_iff_odd.mp (mem_filter.mp hy).2)
      rw [h1, h2, add_zero]
    have hodd_lt : ∀ y : Cslib.BitString n, Odd (weight y) → weight y < n := by
      intro y hy
      have hle : weight y ≤ n := weight_le_length y
      have hne : weight y ≠ n := fun heq ↦ by
        rw [heq] at hy
        exact (Nat.not_even_iff_odd.mpr hy) hn
      omega
    constructor
    · refine hsplit (e2 n) (fun y hy ↦ ?_) (fun y hy ↦ ?_)
      · rw [(contrib_e2_of_even φ hy).1, ← Complex.ofReal_pow, Complex.ofReal_re]
      · rw [(contrib_e2_of_odd_lt φ hy (hodd_lt y hy)).1, Complex.zero_re]
    · refine hsplit (e2 n + e1 n) (fun y hy ↦ ?_) (fun y hy ↦ ?_)
      · rw [(contrib_e2_of_even φ hy).2, ← Complex.ofReal_pow, Complex.ofReal_re]
      · rw [(contrib_e2_of_odd_lt φ hy (hodd_lt y hy)).2, Complex.zero_re]
  exact ⟨by rw [← hsq.1, Real.sqrt_sq (modCorrelation_nonneg _ _)],
    by rw [← hsq.2, Real.sqrt_sq (modCorrelation_nonneg _ _)]⟩

private lemma weight_lt_of_ne_allOnes {n : ℕ} {y : Cslib.BitString n}
    (hne : y ≠ fun _ ↦ true) : weight y < n := by
  have hle : weight y ≤ n := weight_le_length y
  by_contra hnot
  apply hne
  funext i
  by_contra hyi
  have hsub : (univ.filter fun j : Fin n ↦ y j = true) ⊆ univ.erase i := fun j hj ↦
    mem_erase.mpr ⟨fun hji ↦ hyi (hji ▸ (mem_filter.mp hj).2), mem_univ j⟩
  have hlt : weight y < n :=
    (card_le_card hsub).trans_lt ((card_erase_lt_of_mem (mem_univ i)).trans_eq (by simp))
  omega

/-- **Theorem 5, Item 1(b)** (`corr_may17.tex:403-404`):
for `n % 4 = 1`, `C_φ(e^2) = √(v_φ + (cos φ / 2)^n)` and
`C_φ(e^2 + e^1) = √(v_φ - (cos φ / 2)^n)`. -/
theorem modCorr_e2_of_mod_four_eq_one {n : ℕ} (hn : n % 4 = 1) (φ : ℝ) :
    modCorr n φ (e2 n) = Real.sqrt (vPhi n φ + (Real.cos φ / 2) ^ n) ∧
      modCorr n φ (e2 n + e1 n) = Real.sqrt (vPhi n φ - (Real.cos φ / 2) ^ n) := by
  have hn_odd : Odd n := ⟨n / 2, by omega⟩
  let allOnes : Cslib.BitString n := fun _ ↦ true
  have hall_w : weight allOnes = n := by simp [allOnes, weight]
  have hall_not_even : ¬ Even (weight allOnes) := by
    rw [hall_w]
    exact Nat.not_even_iff_odd.mpr hn_odd
  have hsq1 : modCorr n φ (e2 n) ^ 2 = vPhi n φ + (Real.cos φ / 2) ^ n := by
    rw [modCorr_sq_eq_expect_contrib_re, vPhi_eq_sum_evenWeightStrings, expect_eq_sum_div_card,
      card_univ, card_bitString, Nat.cast_pow, Nat.cast_ofNat, div_pow]
    rw [← add_div,
      ← sum_filter_add_sum_filter_not univ (fun y : Cslib.BitString n ↦ Even (weight y))]
    congr 1
    congr 1
    · exact sum_congr rfl fun y hy ↦ by
        rw [(contrib_e2_of_even φ (mem_filter.mp hy).2).1, ← Complex.ofReal_pow, Complex.ofReal_re]
    · rw [sum_eq_single allOnes]
      · rw [((contrib_e2_of_weight_eq_odd φ hall_w hn_odd).1 hn).1, ← Complex.ofReal_pow,
          Complex.ofReal_re]
      · intro y hy hne
        have hodd : Odd (weight y) := Nat.not_even_iff_odd.mp (mem_filter.mp hy).2
        rw [(contrib_e2_of_odd_lt φ hodd (weight_lt_of_ne_allOnes hne)).1, Complex.zero_re]
      · intro hnot
        exact (hnot (mem_filter.mpr ⟨mem_univ allOnes, hall_not_even⟩)).elim
  have hsq2 : modCorr n φ (e2 n + e1 n) ^ 2 = vPhi n φ - (Real.cos φ / 2) ^ n := by
    rw [modCorr_sq_eq_expect_contrib_re, vPhi_eq_sum_evenWeightStrings, expect_eq_sum_div_card,
      card_univ, card_bitString, Nat.cast_pow, Nat.cast_ofNat, div_pow, ← sub_div,
      ← sum_filter_add_sum_filter_not univ (fun y : Cslib.BitString n ↦ Even (weight y)),
      sub_eq_add_neg]
    congr 1
    congr 1
    · exact sum_congr rfl fun y hy ↦ by
        rw [(contrib_e2_of_even φ (mem_filter.mp hy).2).2, ← Complex.ofReal_pow, Complex.ofReal_re]
    · rw [sum_eq_single allOnes]
      · rw [((contrib_e2_of_weight_eq_odd φ hall_w hn_odd).1 hn).2, Complex.neg_re,
          ← Complex.ofReal_pow, Complex.ofReal_re]
      · intro y hy hne
        have hodd : Odd (weight y) := Nat.not_even_iff_odd.mp (mem_filter.mp hy).2
        rw [(contrib_e2_of_odd_lt φ hodd (weight_lt_of_ne_allOnes hne)).2, Complex.zero_re]
      · intro hnot
        exact (hnot (mem_filter.mpr ⟨mem_univ allOnes, hall_not_even⟩)).elim
  exact ⟨by rw [← hsq1, Real.sqrt_sq (modCorrelation_nonneg _ _)],
    by rw [← hsq2, Real.sqrt_sq (modCorrelation_nonneg _ _)]⟩

/-- **Theorem 5, Item 1(c)** (`corr_may17.tex:405-406`):
for `n % 4 = 3`, `C_φ(e^2) = √(v_φ - (cos φ / 2)^n)` and
`C_φ(e^2 + e^1) = √(v_φ + (cos φ / 2)^n)`. -/
theorem modCorr_e2_of_mod_four_eq_three {n : ℕ} (hn : n % 4 = 3) (φ : ℝ) :
    modCorr n φ (e2 n) = Real.sqrt (vPhi n φ - (Real.cos φ / 2) ^ n) ∧
      modCorr n φ (e2 n + e1 n) = Real.sqrt (vPhi n φ + (Real.cos φ / 2) ^ n) := by
  have hn_odd : Odd n := ⟨n / 2, by omega⟩
  let allOnes : Cslib.BitString n := fun _ ↦ true
  have hall_w : weight allOnes = n := by simp [allOnes, weight]
  have hall_not_even : ¬ Even (weight allOnes) := by
    rw [hall_w]
    exact Nat.not_even_iff_odd.mpr hn_odd
  have hsq1 : modCorr n φ (e2 n) ^ 2 = vPhi n φ - (Real.cos φ / 2) ^ n := by
    rw [modCorr_sq_eq_expect_contrib_re, vPhi_eq_sum_evenWeightStrings, expect_eq_sum_div_card,
      card_univ, card_bitString, Nat.cast_pow, Nat.cast_ofNat, div_pow, ← sub_div,
      ← sum_filter_add_sum_filter_not univ (fun y : Cslib.BitString n ↦ Even (weight y)),
      sub_eq_add_neg]
    congr 1
    congr 1
    · exact sum_congr rfl fun y hy ↦ by
        rw [(contrib_e2_of_even φ (mem_filter.mp hy).2).1, ← Complex.ofReal_pow, Complex.ofReal_re]
    · rw [sum_eq_single allOnes]
      · rw [((contrib_e2_of_weight_eq_odd φ hall_w hn_odd).2 hn).1, Complex.neg_re,
          ← Complex.ofReal_pow, Complex.ofReal_re]
      · intro y hy hne
        have hodd : Odd (weight y) := Nat.not_even_iff_odd.mp (mem_filter.mp hy).2
        rw [(contrib_e2_of_odd_lt φ hodd (weight_lt_of_ne_allOnes hne)).1, Complex.zero_re]
      · intro hnot
        exact (hnot (mem_filter.mpr ⟨mem_univ allOnes, hall_not_even⟩)).elim
  have hsq2 : modCorr n φ (e2 n + e1 n) ^ 2 = vPhi n φ + (Real.cos φ / 2) ^ n := by
    rw [modCorr_sq_eq_expect_contrib_re, vPhi_eq_sum_evenWeightStrings, expect_eq_sum_div_card,
      card_univ, card_bitString, Nat.cast_pow, Nat.cast_ofNat, div_pow, ← add_div,
      ← sum_filter_add_sum_filter_not univ (fun y : Cslib.BitString n ↦ Even (weight y))]
    congr 1
    congr 1
    · exact sum_congr rfl fun y hy ↦ by
        rw [(contrib_e2_of_even φ (mem_filter.mp hy).2).2, ← Complex.ofReal_pow, Complex.ofReal_re]
    · rw [sum_eq_single allOnes]
      · rw [((contrib_e2_of_weight_eq_odd φ hall_w hn_odd).2 hn).2, ← Complex.ofReal_pow,
          Complex.ofReal_re]
      · intro y hy hne
        have hodd : Odd (weight y) := Nat.not_even_iff_odd.mp (mem_filter.mp hy).2
        rw [(contrib_e2_of_odd_lt φ hodd (weight_lt_of_ne_allOnes hne)).2, Complex.zero_re]
      · intro hnot
        exact (hnot (mem_filter.mpr ⟨mem_univ allOnes, hall_not_even⟩)).elim
  exact ⟨by rw [← hsq1, Real.sqrt_sq (modCorrelation_nonneg _ _)],
    by rw [← hsq2, Real.sqrt_sq (modCorrelation_nonneg _ _)]⟩

/-- Classification of symmetric quadratic polynomials: every symmetric quadratic polynomial on `n`
variables equals `c₀ + c₁ e^1 + c₂ e^2` for `c₀, c₁, c₂ ∈ ZMod 2`, hence has `modCorr` equal to
one of `modCorr n φ 0`, `modCorr n φ (e1 n)`, `modCorr n φ (e2 n)`, or `modCorr n φ (e2 n + e1 n)`.
-/
theorem modCorr_mem_of_isQuadraticPoly_isSymmetricPoly {n : ℕ} (φ : ℝ) {s : BoolPoly n}
    (hs_quad : IsQuadraticPoly n s) (hs_sym : IsSymmetricPoly n s) :
    modCorr n φ s = modCorr n φ 0 ∨ modCorr n φ s = modCorr n φ (e1 n) ∨
      modCorr n φ s = modCorr n φ (e2 n) ∨ modCorr n φ s = modCorr n φ (e2 n + e1 n) := by
  obtain ⟨a, ha⟩ := hs_sym.exists_sum_choose hs_quad
  have hs_decomp : s = a 0 • constPoly n 1 + a 1 • e1 n + a 2 • e2 n := by
    funext x
    rw [ha x, sum_range_succ, sum_range_succ, sum_range_one]
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, constPoly_apply, e1_eq_weight, e2_eq_choose, Nat.choose_one_right]
  rw [hs_decomp]
  have hc0 : a 0 • constPoly n 1 = constPoly n (a 0) := by
    funext x
    simp
  rw [hc0]
  have hshift : constPoly n (a 0) + a 1 • e1 n + a 2 • e2 n =
      (a 1 • e1 n + a 2 • e2 n) + constPoly n (a 0) := by ring
  rw [hshift, modCorr_add_constPoly]
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (a 1) with h1 | h1 <;>
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (a 2) with h2 | h2
  · left; simp [h1, h2]
  · right; right; left; simp [h1, h2]
  · right; left; simp [h1, h2]
  · right; right; right; simp [h1, h2, add_comm]

/-- **Corollary 20** (`corr_may17.tex:1037-1047`, with
general `(cos φ / 2)^n` matching Theorem 5 Items 1(b)–(c)): for `φ ∈ (π/4, π/2]` and all
sufficiently large `n`, the maximum `C_φ(s)` over symmetric quadratic polynomials `s` is `√(v_φ)`
for `n` even (attained by `e^2` and `e^2 + e^1`) and `√(v_φ + (cos φ / 2)^n)` for `n` odd (attained
by `e^2` when `n % 4 = 1` and by `e^2 + e^1` when `n % 4 = 3`). -/
theorem max_symmetric_quadratic_modCorr {φ : ℝ} (hφ1 : Real.pi / 4 < φ) (hφ2 : φ ≤ Real.pi / 2) :
    ∃ N : ℕ, ∀ n ≥ N,
      (Even n →
        modCorr n φ (e2 n) = Real.sqrt (vPhi n φ) ∧
          modCorr n φ (e2 n + e1 n) = Real.sqrt (vPhi n φ) ∧
          ∀ s : BoolPoly n, IsQuadraticPoly n s → IsSymmetricPoly n s →
            modCorr n φ s ≤ Real.sqrt (vPhi n φ)) ∧
      (Odd n →
        max (modCorr n φ (e2 n)) (modCorr n φ (e2 n + e1 n)) =
          Real.sqrt (vPhi n φ + (Real.cos φ / 2) ^ n) ∧
        ∀ s : BoolPoly n, IsQuadraticPoly n s → IsSymmetricPoly n s →
          modCorr n φ s ≤ Real.sqrt (vPhi n φ + (Real.cos φ / 2) ^ n)) := by
  have hcos_nonneg : 0 ≤ Real.cos φ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hφ2⟩
  have hsin_gt_cos : Real.cos φ < Real.sin φ := by
    have hsub : 0 < Real.sin (φ - Real.pi / 4) := by
      refine Real.sin_pos_of_pos_of_lt_pi (by linarith) ?_
      linarith [Real.pi_pos]
    rw [Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four] at hsub
    have hrt : 0 < Real.sqrt 2 / 2 := by positivity
    nlinarith
  -- Choose `N` so that `((1 + cos φ) / (1 + sin φ)) ^ N ≤ 1 / 2`.
  let r : ℝ := (1 + Real.cos φ) / (1 + Real.sin φ)
  have hr_nonneg : 0 ≤ r := div_nonneg (by linarith) (by linarith)
  have hr_lt_one : r < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hr_lt_one
  refine ⟨N, fun n hn ↦ ?_⟩
  have hr_pow : r ^ n ≤ 1 / 2 :=
    (pow_le_pow_of_le_one hr_nonneg hr_lt_one.le hn).trans hN.le
  have h0_le_v : modCorr n φ 0 ≤ Real.sqrt (vPhi n φ) := by
    rw [← Real.sqrt_sq (show 0 ≤ modCorr n φ 0 from modCorrelation_nonneg _ _)]
    refine Real.sqrt_le_sqrt ?_
    rw [modCorr_zero_sq, vPhi_eq_div]
    have h1sin : 0 < 1 + Real.sin φ := by linarith
    have hpos_sin : 0 < (1 + Real.sin φ) ^ n := pow_pos h1sin n
    have h1 : (1 + Real.cos φ) ^ n ≤ (1 + Real.sin φ) ^ n / 2 := by
      have : ((1 + Real.cos φ) / (1 + Real.sin φ)) ^ n ≤ 1 / 2 := hr_pow
      rw [div_pow, div_le_iff₀ hpos_sin] at this
      linarith
    have h2 : 0 ≤ (1 - Real.sin φ) ^ n := pow_nonneg (by linarith [Real.sin_le_one φ]) n
    rw [div_pow, le_div_iff₀ (by positivity)]
    have h2n_ne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
    rw [pow_succ, ← mul_assoc, div_mul_cancel₀ _ h2n_ne]
    linarith
  have he1_le_0 : modCorr n φ (e1 n) ≤ modCorr n φ 0 := by
    rw [← Real.sqrt_sq (show 0 ≤ modCorr n φ (e1 n) from modCorrelation_nonneg _ _),
      ← Real.sqrt_sq (show 0 ≤ modCorr n φ 0 from modCorrelation_nonneg _ _)]
    refine Real.sqrt_le_sqrt ?_
    rw [modCorr_e1_sq, modCorr_zero_sq]
    exact pow_le_pow_left₀ (by linarith [Real.cos_le_one φ]) (by linarith) n
  constructor
  · intro hn_even
    have he2 := modCorr_e2_of_even hn_even φ
    refine ⟨he2.1, he2.2, fun s hs_quad hs_sym ↦ ?_⟩
    rcases modCorr_mem_of_isQuadraticPoly_isSymmetricPoly φ hs_quad hs_sym with h | h | h | h
    · exact h ▸ h0_le_v
    · exact h ▸ (he1_le_0.trans h0_le_v)
    · exact h ▸ he2.1.le
    · exact h ▸ he2.2.le
  · intro hn_odd
    have hcos_pow_nonneg : 0 ≤ (Real.cos φ / 2) ^ n := pow_nonneg (by positivity) n
    have hv_le : Real.sqrt (vPhi n φ) ≤ Real.sqrt (vPhi n φ + (Real.cos φ / 2) ^ n) :=
      Real.sqrt_le_sqrt (by linarith)
    have hmod4 : n % 4 = 1 ∨ n % 4 = 3 := by
      rcases hn_odd with ⟨k, rfl⟩
      omega
    have hmax : max (modCorr n φ (e2 n)) (modCorr n φ (e2 n + e1 n)) =
        Real.sqrt (vPhi n φ + (Real.cos φ / 2) ^ n) := by
      rcases hmod4 with hm1 | hm3
      · rw [(modCorr_e2_of_mod_four_eq_one hm1 φ).1, (modCorr_e2_of_mod_four_eq_one hm1 φ).2]
        exact max_eq_left (Real.sqrt_le_sqrt (by linarith))
      · rw [(modCorr_e2_of_mod_four_eq_three hm3 φ).1, (modCorr_e2_of_mod_four_eq_three hm3 φ).2]
        exact max_eq_right (Real.sqrt_le_sqrt (by linarith))
    refine ⟨hmax, fun s hs_quad hs_sym ↦ ?_⟩
    rcases modCorr_mem_of_isQuadraticPoly_isSymmetricPoly φ hs_quad hs_sym with h | h | h | h
    · exact h ▸ (h0_le_v.trans hv_le)
    · exact h ▸ (he1_le_0.trans (h0_le_v.trans hv_le))
    · rw [h, ← hmax]
      exact le_max_left _ _
    · rw [h, ← hmax]
      exact le_max_right _ _

/-- Formalization-note witness for Corollary 20 (`corr_may17.tex:1045`): at `φ = π / 2` (where
`cos(π/2) = 0`), for every odd `n`, the maximum `C_{π/2}(s)` over symmetric quadratic `s` equals
`√(v_{π/2})` and is strictly smaller than the printed `√(v_{π/2} + 1 / 4^n)` (which specialized to
`|cos φ| = 1/2`, i.e. `φ = π/3`). -/
theorem odd_max_symm_modCorr_pi_div_two_ne_inv_four_pow {n : ℕ} (hn : Odd n) (hn_pos : 1 ≤ n) :
    max (modCorr n (Real.pi / 2) (e2 n)) (modCorr n (Real.pi / 2) (e2 n + e1 n)) =
      Real.sqrt (vPhi n (Real.pi / 2)) ∧
    max (modCorr n (Real.pi / 2) (e2 n)) (modCorr n (Real.pi / 2) (e2 n + e1 n)) ≠
      Real.sqrt (vPhi n (Real.pi / 2) + 1 / (4 : ℝ) ^ n) := by
  have hmod4 : n % 4 = 1 ∨ n % 4 = 3 := by
    rcases hn with ⟨k, rfl⟩
    omega
  have hmax : max (modCorr n (Real.pi / 2) (e2 n)) (modCorr n (Real.pi / 2) (e2 n + e1 n)) =
      Real.sqrt (vPhi n (Real.pi / 2)) := by
    rcases hmod4 with hm1 | hm3
    · rw [(modCorr_e2_of_mod_four_eq_one hm1 (Real.pi / 2)).1,
        (modCorr_e2_of_mod_four_eq_one hm1 (Real.pi / 2)).2, Real.cos_pi_div_two, zero_div,
        zero_pow (by omega)]
      simp
    · rw [(modCorr_e2_of_mod_four_eq_three hm3 (Real.pi / 2)).1,
        (modCorr_e2_of_mod_four_eq_three hm3 (Real.pi / 2)).2, Real.cos_pi_div_two, zero_div,
        zero_pow (by omega)]
      simp
  refine ⟨hmax, ?_⟩
  rw [hmax]
  intro heq
  have hv_pos : 0 ≤ vPhi n (Real.pi / 2) := (vPhi_pos n (Real.pi / 2)).le
  have h4_pos : (0 : ℝ) < 1 / (4 : ℝ) ^ n := by positivity
  have hsq := congrArg (· ^ 2) heq
  rw [Real.sq_sqrt hv_pos, Real.sq_sqrt (by linarith)] at hsq
  linarith

/-! ### Section 5.1: Direction restrictions `{0, 1, *}^n`, `c(p, r)`, and `v_φ(r)` -/

/-- Directional restriction alphabet `{0, 1, *}` (`corr_may17.tex:1132-1139`). -/
inductive DirBit : Type
  /-- Directional bit fixed to `0` (`false`). -/
  | zero : DirBit
  /-- Directional bit fixed to `1` (`true`). -/
  | one : DirBit
  /-- Unrestricted directional bit `*`. -/
  | star : DirBit
  deriving DecidableEq, Repr

instance instFintypeDirBit : Fintype DirBit where
  elems := {.zero, .one, .star}
  complete x := by cases x <;> simp

/-- A direction restriction `r ∈ {0, 1, *}^n` (`corr_may17.tex:1133`). -/
abbrev Restriction (n : ℕ) : Type :=
  Fin n → DirBit

/-- Set of `*` (unrestricted) coordinates of `r`. -/
def starSet {n : ℕ} (r : Restriction n) : Finset (Fin n) :=
  univ.filter fun i ↦ r i = .star

@[simp]
theorem mem_starSet {n : ℕ} {r : Restriction n} {i : Fin n} :
    i ∈ starSet r ↔ r i = .star := by
  simp [starSet]

theorem starSet_eq_filter {n : ℕ} (r : Restriction n) :
    starSet r = univ.filter (fun i ↦ r i = .star) := by
  rfl

/-- Set of `1` coordinates of `r`. -/
def oneSet {n : ℕ} (r : Restriction n) : Finset (Fin n) :=
  univ.filter fun i ↦ r i = .one

@[simp]
theorem mem_oneSet {n : ℕ} {r : Restriction n} {i : Fin n} :
    i ∈ oneSet r ↔ r i = .one := by
  simp [oneSet]

theorem oneSet_eq_filter {n : ℕ} (r : Restriction n) :
    oneSet r = univ.filter (fun i ↦ r i = .one) := by
  rfl

/-- Set of `0` coordinates of `r`. -/
def zeroSet {n : ℕ} (r : Restriction n) : Finset (Fin n) :=
  univ.filter fun i ↦ r i = .zero

@[simp]
theorem mem_zeroSet {n : ℕ} {r : Restriction n} {i : Fin n} :
    i ∈ zeroSet r ↔ r i = .zero := by
  simp [zeroSet]

theorem zeroSet_eq_filter {n : ℕ} (r : Restriction n) :
    zeroSet r = univ.filter (fun i ↦ r i = .zero) := by
  rfl

/-- Number `w(r)` of `1`s in `r` (`corr_may17.tex:1134`). -/
def rWeight {n : ℕ} (r : Restriction n) : ℕ :=
  #(oneSet r)

theorem rWeight_eq_card {n : ℕ} (r : Restriction n) :
    rWeight r = #(oneSet r) := by
  rfl

/-- Number `S(r)` of `*`s in `r` (`corr_may17.tex:1134`). -/
def starCount {n : ℕ} (r : Restriction n) : ℕ :=
  #(starSet r)

theorem starCount_eq_card {n : ℕ} (r : Restriction n) :
    starCount r = #(starSet r) := by
  rfl

/-- All-star restriction `*^n` (`corr_may17.tex:1161`). -/
def allStars (n : ℕ) : Restriction n :=
  fun _ ↦ .star

@[simp]
theorem allStars_apply (n : ℕ) (i : Fin n) :
    allStars n i = .star := by
  rfl

@[simp]
theorem starSet_allStars (n : ℕ) :
    starSet (allStars n) = univ := by
  ext i; simp

@[simp]
theorem oneSet_allStars (n : ℕ) :
    oneSet (allStars n) = ∅ := by
  ext i; simp

@[simp]
theorem zeroSet_allStars (n : ℕ) :
    zeroSet (allStars n) = ∅ := by
  ext i; simp

@[simp]
theorem starCount_allStars (n : ℕ) :
    starCount (allStars n) = n := by
  simp [starCount]

@[simp]
theorem rWeight_allStars (n : ℕ) :
    rWeight (allStars n) = 0 := by
  simp [rWeight]

/-- Canonical prefix restriction `0 *^{n-1}` (`corr_may17.tex:1212`). -/
def zeroThenStars (n : ℕ) : Restriction n :=
  fun i ↦ if i.1 = 0 then .zero else .star

theorem zeroThenStars_apply (n : ℕ) (i : Fin n) :
    zeroThenStars n i = if i.1 = 0 then .zero else .star := by
  rfl

/-- Canonical prefix restriction `1^j *^{n-j}` (`corr_may17.tex:1228, 1237`). -/
def onesThenStars (n j : ℕ) : Restriction n :=
  fun i ↦ if i.1 < j then .one else .star

theorem onesThenStars_apply (n j : ℕ) (i : Fin n) :
    onesThenStars n j i = if i.1 < j then .one else .star := by
  rfl

/-- Application `r y ∈ {0, 1}^n` of a restriction `r` to an assignment `y : starSet r → Bool` on the
`*` coordinates (`corr_may17.tex:1135-1136`). -/
def applyRestriction {n : ℕ} (r : Restriction n) (y : starSet r → Bool) : Cslib.BitString n :=
  fun i ↦
    if h : r i = .star then y ⟨i, mem_filter.mpr ⟨mem_univ i, h⟩⟩
    else r i == .one

theorem applyRestriction_eq_dite {n : ℕ} (r : Restriction n) (y : starSet r → Bool) (i : Fin n) :
    applyRestriction r y i =
      if h : r i = .star then y ⟨i, mem_starSet.mpr h⟩ else r i == .one := by
  rfl

theorem applyRestriction_of_eq_star {n : ℕ} {r : Restriction n} {i : Fin n} (h : r i = .star)
    (y : starSet r → Bool) :
    applyRestriction r y i = y ⟨i, mem_starSet.mpr h⟩ := by
  simp [applyRestriction, h]

theorem applyRestriction_of_ne_star {n : ℕ} {r : Restriction n} {i : Fin n} (h : r i ≠ .star)
    (y : starSet r → Bool) :
    applyRestriction r y i = (r i == .one) := by
  simp [applyRestriction, h]

/-- Weight identity `weight (applyRestriction r y) = rWeight r + weight y`. -/
theorem weight_applyRestriction {n : ℕ} (r : Restriction n) (y : starSet r → Bool) :
    weight (applyRestriction r y) = rWeight r + weight y := by
  rw [weight, rWeight, weight]
  have hpart : (univ.filter fun i : Fin n ↦ applyRestriction r y i = true) =
      oneSet r ∪ (univ.filter (fun s : starSet r ↦ y s = true)).map
        ⟨Subtype.val, Subtype.val_injective⟩ := by
    ext i
    rw [mem_filter]
    simp only [mem_univ, true_and, applyRestriction, oneSet, mem_union, mem_map, mem_filter,
      Function.Embedding.coeFn_mk, Subtype.exists]
    by_cases hs : r i = .star
    · rw [dite_eq_left hs]
      simp [hs, starSet]
    · rw [dite_eq_right hs]
      cases hri : r i <;> simp_all [starSet]
  have hdisj : Disjoint (oneSet r)
      ((univ.filter (fun s : starSet r ↦ y s = true)).map
        ⟨Subtype.val, Subtype.val_injective⟩) := by
    rw [disjoint_left]
    intro i hi1 hi2
    obtain ⟨⟨j, hj_star⟩, _, rfl⟩ := mem_map.mp hi2
    have h1 : r j = .one := (mem_filter.mp hi1).2
    have h2 : r j = .star := (mem_filter.mp hj_star).2
    rw [h1] at h2
    cases h2
  rw [hpart, card_union_of_disjoint hdisj, card_map]

/-- **Restricted contribution `c(p, r)`** (`corr_may17.tex:1149`):
`c(p, r) := 𝔼_{y ∈ {0, 1}^{S(r)}} ‖c_{r y}(p)‖`. -/
noncomputable def restrictedContrib (n : ℕ) (φ : ℝ) (p : BoolPoly n) (r : Restriction n) : ℝ :=
  𝔼 y : starSet r → Bool, ‖contrib n φ p (applyRestriction r y)‖

/-- Expectation formula for `restrictedContrib`. -/
theorem restrictedContrib_eq_expect (n : ℕ) (φ : ℝ) (p : BoolPoly n) (r : Restriction n) :
    restrictedContrib n φ p r =
      𝔼 y : starSet r → Bool, ‖contrib n φ p (applyRestriction r y)‖ := by
  rfl

/-- **Restricted target `v_φ(r)`** (`corr_may17.tex:1154`):
`v_φ(r)` := `2^{-S(r)} ∑_{y : Even(w(r y))} (sin φ)^{w(r y)}`. -/
noncomputable def restrictedVPhi (n : ℕ) (φ : ℝ) (r : Restriction n) : ℝ :=
  (∑ y : starSet r → Bool with Even (weight (applyRestriction r y)),
    Real.sin φ ^ weight (applyRestriction r y)) / 2 ^ starCount r

/-- Sum-ratio formula for `restrictedVPhi`. -/
theorem restrictedVPhi_eq_div (n : ℕ) (φ : ℝ) (r : Restriction n) :
    restrictedVPhi n φ r =
      (∑ y : starSet r → Bool with Even (weight (applyRestriction r y)),
        Real.sin φ ^ weight (applyRestriction r y)) / 2 ^ starCount r := by
  rfl

/-- `c(p, *^n) = 𝔼_y ‖c_y(p)‖` (`corr_may17.tex:1161`). -/
theorem restrictedContrib_allStars (n : ℕ) (φ : ℝ) (p : BoolPoly n) :
    restrictedContrib n φ p (allStars n) = 𝔼 y : Cslib.BitString n, ‖contrib n φ p y‖ := by
  unfold restrictedContrib
  let e : (starSet (allStars n) → Bool) ≃ Cslib.BitString n :=
    { toFun := applyRestriction (allStars n)
      invFun := fun y s ↦ y s.1
      left_inv := fun y ↦ funext fun s ↦ by
        simp [applyRestriction]
      right_inv := fun y ↦ funext fun i ↦ by
        simp [applyRestriction] }
  exact Fintype.expect_equiv e _ _ fun _ ↦ rfl

/-- `v_φ(*^n) = v_φ` (`corr_may17.tex:1162`). -/
theorem restrictedVPhi_allStars (n : ℕ) (φ : ℝ) :
    restrictedVPhi n φ (allStars n) = vPhi n φ := by
  unfold restrictedVPhi
  rw [starCount_allStars, vPhi_eq_sum_evenWeightStrings]
  congr 1
  let e : (starSet (allStars n) → Bool) ≃ Cslib.BitString n :=
    { toFun := applyRestriction (allStars n)
      invFun := fun y s ↦ y s.1
      left_inv := fun y ↦ funext fun s ↦ by simp [applyRestriction]
      right_inv := fun y ↦ funext fun i ↦ by simp [applyRestriction] }
  rw [sum_filter, evenWeightStrings_eq_filter, sum_filter]
  exact Fintype.sum_equiv e _ _ fun y ↦ by rfl

end Papers.arxiv_2311_09370
