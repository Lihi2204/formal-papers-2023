module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastiaan Brand, Tim Coopmans, Alfons
   Laarman, "Quantum Graph-State Synthesis with SAT", arXiv:2309.03593,
   https://arxiv.org/abs/2309.03593. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_03593.GraphOps
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Bouchet's LC Diameter Bound and the LC+VD Completeness Threshold

This module proves Section 3.2 of Sebastiaan Brand, Tim Coopmans, and Alfons Laarman,
*Quantum Graph-State Synthesis with SAT* (`arXiv:2309.03593`),
including an unconditional proof under standard Lean axioms of Bouchet's (1991, §4) upper
bound `M = 3 * (|V| - (|V| mod 2)) / 2` on the number of local complementations needed
between any two LC-equivalent graphs.

## Main definitions

* `Papers.arxiv_2309_03593.LocalSymplectic`: local `SL₂(𝔽₂)` transformations on `V`.
* `Papers.arxiv_2309_03593.GraphSympRel`: symplectic relation `L(G) · Q = L(G')` over
  `ZMod 2`.
* `Papers.arxiv_2309_03593.bouchetBound`: `3 * (n - n % 2) / 2`, the LC diameter bound
  from Section 3.2 Observation 1 (`main.tex:748`).

## Main results

* `Papers.arxiv_2309_03593.lcReachable_iff_exists_localSymplectic`: algebraic
  characterization of LC-equivalence via `LocalSymplectic`.
* `Papers.arxiv_2309_03593.bouchet_lc_length_bound`: Section 3.2 Observation 1
  (`main.tex:748`), proving that any LC-reachable pair on `V` is connected by at most
  `bouchetBound (Fintype.card V)` local complementations.
* `Papers.arxiv_2309_03593.lcvd_completeness_threshold`: Section 3.2 completeness threshold
  (`main.tex:775`), bounding LC+VD synthesis by at most `bouchetBound (Fintype.card V)` local
  complementations followed by at most `Δ = (isolatedFinset Gt).card` vertex deletions.
* `Papers.arxiv_2309_03593.lcvd_completeness_threshold_steps`: bounded-step reachability
  `SynthReachableIn ∅ (bouchetBound (Fintype.card V) + (isolatedFinset Gt).card) Gs Gt`.
* `Papers.arxiv_2309_03593.lcvd_completeness_exact_isolated_vd`: normal form matching
  Figure 3, applying at most `M` local complementations
  followed by deleting every isolated vertex of `Gt`.
-/

public section

namespace Papers.arxiv_2309_03593

universe u

/-! ### Elementary `ZMod 2` arithmetic and alternating matrices -/

private theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl
  · exact (hx rfl).elim
  · rfl

/-- Over `ZMod 2`, any invertible symmetric zero-diagonal matrix has even dimension. -/
private theorem even_card_of_isUnit_alternating {W : Type u} [Fintype W]
    (M : Matrix W W (ZMod 2)) (hsym : ∀ x y, M x y = M y x)
    (hdiag : ∀ x, M x x = 0) (hinj : ∀ z : W → ZMod 2, M.mulVec z = 0 → z = 0) :
    Even (Fintype.card W) := by
  suffices h : ∀ (n : ℕ) (W : Type u) [Fintype W]
      (M : Matrix W W (ZMod 2)), Fintype.card W = n →
      (∀ x y, M x y = M y x) → (∀ x, M x x = 0) →
      (∀ z : W → ZMod 2, M.mulVec z = 0 → z = 0) → Even n by
    exact h (Fintype.card W) W M rfl hsym hdiag hinj
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ M hcard hsym hdiag hinj
    classical
    cases n with
    | zero => exact ⟨0, rfl⟩
    | succ m =>
      have hne : Nonempty W := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨u⟩ := hne
      have hrow_ne : ∃ v : W, M u v ≠ 0 := by
        by_contra hall
        push Not at hall
        have hz : M.mulVec (Pi.single u (1 : ZMod 2)) = 0 := by
          ext x
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Pi.single_apply, mul_ite, mul_one,
            mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [hsym x u]
          exact hall x
        have hzero := congrFun (hinj _ hz) u
        simp at hzero
      obtain ⟨v, huv_ne⟩ := hrow_ne
      have huv_one : M u v = 1 := zmod2_eq_one_of_ne_zero huv_ne
      have hvu_one : M v u = 1 := by rw [hsym, huv_one]
      have huv : u ≠ v := by
        rintro rfl
        exact huv_ne (hdiag u)
      let W' := { w : W // w ≠ u ∧ w ≠ v }
      have hcard' : Fintype.card W' + 2 = m + 1 := by
        have hfilt : (Finset.univ.filter fun w : W ↦ w ≠ u ∧ w ≠ v) =
            (Finset.univ.erase u).erase v := by
          ext w
          simp [and_comm]
        have h1 : Fintype.card W' = ((Finset.univ.erase u).erase v).card := by
          rw [Fintype.card_subtype, hfilt]
        have hv_mem : v ∈ Finset.univ.erase u :=
          Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
        have h2 : ((Finset.univ.erase u).erase v).card + 1 = (Finset.univ.erase u).card :=
          Finset.card_erase_add_one hv_mem
        have h3 : (Finset.univ.erase u).card + 1 = (Finset.univ : Finset W).card :=
          Finset.card_erase_add_one (Finset.mem_univ u)
        have h4 : (Finset.univ : Finset W).card = m + 1 := hcard
        omega
      let M' : Matrix W' W' (ZMod 2) :=
        Matrix.of fun x y ↦ M x.1 y.1 + M x.1 u * M v y.1 + M x.1 v * M u y.1
      have hsym' : ∀ x y : W', M' x y = M' y x := by
        intro x y
        simp only [M', Matrix.of_apply]
        rw [hsym x.1 y.1, hsym x.1 u, hsym v y.1, hsym x.1 v, hsym u y.1]
        ring
      have hdiag' : ∀ x : W', M' x x = 0 := by
        intro x
        simp only [M', Matrix.of_apply, hdiag x.1, zero_add]
        rw [hsym v x.1, hsym u x.1, mul_comm (M x.1 u) (M x.1 v)]
        exact zmod2_add_self _
      have hinj' : ∀ z : W' → ZMod 2, M'.mulVec z = 0 → z = 0 := by
        intro z hz
        let w : W → ZMod 2 := fun t ↦
          if ht : t = u then ∑ y : W', M v y.1 * z y
          else if ht' : t = v then ∑ y : W', M u y.1 * z y
          else z ⟨t, ht, ht'⟩
        have hsum_split : ∀ f : W → ZMod 2,
            (∑ t : W, f t) = f u + f v + ∑ y : W', f y.1 := by
          intro f
          have h1 : (∑ t : W, f t) = f u + ∑ t ∈ Finset.univ.erase u, f t :=
            (Finset.add_sum_erase Finset.univ f (Finset.mem_univ u)).symm
          have hv_mem : v ∈ Finset.univ.erase u :=
            Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
          have h2 : (∑ t ∈ Finset.univ.erase u, f t) =
              f v + ∑ t ∈ (Finset.univ.erase u).erase v, f t :=
            (Finset.add_sum_erase _ f hv_mem).symm
          have h3 : (∑ t ∈ (Finset.univ.erase u).erase v, f t) = ∑ y : W', f y.1 := by
            rw [← Finset.sum_subtype (s := (Finset.univ.erase u).erase v)
              (p := fun t ↦ t ≠ u ∧ t ≠ v) (fun t ↦ by simp [and_comm])]
          rw [h1, h2, h3, add_assoc]
        have hwu : w u = ∑ y : W', M v y.1 * z y := by simp [w]
        have hwv : w v = ∑ y : W', M u y.1 * z y := by simp [w, huv.symm]
        have hwx : ∀ y : W', w y.1 = z y := fun y ↦ by simp [w, y.2.1, y.2.2]
        have hMw : M.mulVec w = 0 := by
          ext t
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
          rw [hsum_split (fun s ↦ M t s * w s)]
          by_cases htu : t = u
          · subst htu
            simp only [hdiag t, zero_mul, zero_add, huv_one, one_mul, hwv, hwx]
            exact zmod2_add_self _
          · by_cases htv : t = v
            · subst htv
              simp only [hvu_one, one_mul, hdiag t, zero_mul, add_zero, hwu, hwx]
              exact zmod2_add_self _
            · let x : W' := ⟨t, htu, htv⟩
              have hzx := congrFun hz x
              simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, M', Matrix.of_apply] at hzx
              have heq : M t u * w u + M t v * w v + ∑ y : W', M t y.1 * w y.1 =
                  ∑ y : W', (M t y.1 + M t u * M v y.1 + M t v * M u y.1) * z y := by
                rw [hwu, hwv, Finset.mul_sum, Finset.mul_sum]
                simp only [hwx, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun y _ ↦ ?_
                ring
              rw [heq]
              exact hzx
        have hw0 : w = 0 := hinj w hMw
        ext y
        rw [← hwx y, hw0]
        rfl
      have heven' : Even (Fintype.card W') :=
        ih (Fintype.card W') (by omega) W' M' rfl hsym' hdiag' hinj'
      obtain ⟨r, hr⟩ := heven'
      refine ⟨r + 1, ?_⟩
      omega

/-! ### Local symplectic matrices and LC-equivalence -/

/-- A local symplectic transformation `Q = ⨁_{v ∈ V} Q_v` with each
`Q_v = [[a_v, b_v], [c_v, d_v]] ∈ SL₂(𝔽₂)`. -/
@[ext]
structure LocalSymplectic (V : Type u) where
  /-- Top-left entry `a_v`. -/
  a : V → ZMod 2
  /-- Top-right entry `b_v`. -/
  b : V → ZMod 2
  /-- Bottom-left entry `c_v`. -/
  c : V → ZMod 2
  /-- Bottom-right entry `d_v`. -/
  d : V → ZMod 2
  /-- Determinant condition `a_v d_v + b_v c_v = 1` over `ZMod 2`. -/
  det_eq_one : ∀ v : V, a v * d v + b v * c v = 1

namespace LocalSymplectic

variable {V : Type u}

/-- Identity local symplectic transformation. -/
def one : LocalSymplectic V where
  a _ := 1
  b _ := 0
  c _ := 0
  d _ := 1
  det_eq_one _ := by decide

/-- Pointwise multiplication of local symplectic transformations. -/
def mul (Q₁ Q₂ : LocalSymplectic V) : LocalSymplectic V where
  a v := Q₁.a v * Q₂.a v + Q₁.b v * Q₂.c v
  b v := Q₁.a v * Q₂.b v + Q₁.b v * Q₂.d v
  c v := Q₁.c v * Q₂.a v + Q₁.d v * Q₂.c v
  d v := Q₁.c v * Q₂.b v + Q₁.d v * Q₂.d v
  det_eq_one v := by
    have h1 := Q₁.det_eq_one v
    have h2 := Q₂.det_eq_one v
    have hmul : (Q₁.a v * Q₂.a v + Q₁.b v * Q₂.c v) * (Q₁.c v * Q₂.b v + Q₁.d v * Q₂.d v) +
        (Q₁.a v * Q₂.b v + Q₁.b v * Q₂.d v) * (Q₁.c v * Q₂.a v + Q₁.d v * Q₂.c v) =
        (Q₁.a v * Q₁.d v + Q₁.b v * Q₁.c v) * (Q₂.a v * Q₂.d v + Q₂.b v * Q₂.c v) +
        ((Q₁.a v * Q₁.c v * Q₂.a v * Q₂.b v + Q₁.a v * Q₁.c v * Q₂.a v * Q₂.b v) +
         (Q₁.b v * Q₁.d v * Q₂.c v * Q₂.d v + Q₁.b v * Q₁.d v * Q₂.c v * Q₂.d v)) := by
      ring
    rw [hmul, h1, h2, zmod2_add_self, zmod2_add_self, add_zero, add_zero, one_mul]

/-- The local symplectic matrix associated with local complementation `LC_k` on graph `G`. -/
def lcStep (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] (k : V) :
    LocalSymplectic V where
  a _ := 1
  b v := if G.Adj k v then 1 else 0
  c v := if v = k then 1 else 0
  d _ := 1
  det_eq_one v := by
    by_cases hvk : v = k
    · subst hvk
      simp
    · simp [hvk]

/-- `a`-entry of `lcStep G k * Q`. -/
@[simp]
theorem mul_lcStep_a (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (k : V) (Q : LocalSymplectic V) (v : V) :
    ((lcStep G k).mul Q).a v = Q.a v + if G.Adj k v then Q.c v else 0 := by
  simp only [mul, lcStep, one_mul]
  split_ifs <;> simp

/-- `c`-entry of `lcStep G k * Q`. -/
@[simp]
theorem mul_lcStep_c (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (k : V) (Q : LocalSymplectic V) (v : V) :
    ((lcStep G k).mul Q).c v = (if v = k then Q.a v else 0) + Q.c v := by
  simp only [mul, lcStep]
  split_ifs <;> simp

/-- Active set `C(Q) = {v ∈ V | c_v = 1}` of vertices whose `c`-entry is nonzero. -/
def activeSet [Fintype V] (Q : LocalSymplectic V) : Finset V :=
  Finset.univ.filter fun v ↦ Q.c v = 1

/-- Membership in `activeSet Q`. -/
@[simp]
theorem mem_activeSet [Fintype V] (Q : LocalSymplectic V) (v : V) :
    v ∈ Q.activeSet ↔ Q.c v = 1 := by
  simp [activeSet]

end LocalSymplectic

section SymplecticRelation

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Left block `P(G, Q) = diag(a) + A_G · diag(c)` of `[I | A_G] · Q`. -/
def pMat (G : SimpleGraph V) [DecidableRel G.Adj] (Q : LocalSymplectic V) :
    Matrix V V (ZMod 2) :=
  Matrix.diagonal Q.a + G.adjMatrix (ZMod 2) * Matrix.diagonal Q.c

/-- Right block `R(G, Q) = diag(b) + A_G · diag(d)` of `[I | A_G] · Q`. -/
def qMat (G : SimpleGraph V) [DecidableRel G.Adj] (Q : LocalSymplectic V) :
    Matrix V V (ZMod 2) :=
  Matrix.diagonal Q.b + G.adjMatrix (ZMod 2) * Matrix.diagonal Q.d

private theorem pMat_apply (G : SimpleGraph V) [DecidableRel G.Adj] (Q : LocalSymplectic V)
    (u v : V) :
    pMat G Q u v = (if u = v then Q.a u else 0) + (if G.Adj u v then Q.c v else 0) := by
  simp only [pMat, Matrix.add_apply, Matrix.diagonal_apply, Matrix.mul_diagonal,
    SimpleGraph.adjMatrix_apply]
  split_ifs <;> simp

private theorem qMat_apply (G : SimpleGraph V) [DecidableRel G.Adj] (Q : LocalSymplectic V)
    (u v : V) :
    qMat G Q u v = (if u = v then Q.b u else 0) + (if G.Adj u v then Q.d v else 0) := by
  simp only [qMat, Matrix.add_apply, Matrix.diagonal_apply, Matrix.mul_diagonal,
    SimpleGraph.adjMatrix_apply]
  split_ifs <;> simp

/-- Symplectic equivalence relation `L(G) · Q = L(G')`: `P(G, Q)` is invertible and
`P(G, Q) · A_{G'} = R(G, Q)`. -/
def GraphSympRel (G G' : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (Q : LocalSymplectic V) : Prop :=
  IsUnit (pMat G Q) ∧ pMat G Q * G'.adjMatrix (ZMod 2) = qMat G Q

/-- Reflexivity: `L(G) · I = L(G)`. -/
theorem graphSympRel_refl (G : SimpleGraph V) [DecidableRel G.Adj] :
    GraphSympRel G G LocalSymplectic.one := by
  have hp : pMat G LocalSymplectic.one = 1 := by
    ext u v
    rw [pMat_apply, Matrix.one_apply]
    simp [LocalSymplectic.one]
  have hq : qMat G LocalSymplectic.one = G.adjMatrix (ZMod 2) := by
    ext u v
    rw [qMat_apply, SimpleGraph.adjMatrix_apply]
    simp [LocalSymplectic.one]
  exact ⟨hp ▸ isUnit_one, by rw [hp, one_mul, hq]⟩

/-- Transitivity: `L(G₁) · Q₁ = L(G₂)` and `L(G₂) · Q₂ = L(G₃)` imply
`L(G₁) · (Q₁ Q₂) = L(G₃)`. -/
theorem graphSympRel_trans {G₁ G₂ G₃ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel G₃.Adj]
    {Q₁ Q₂ : LocalSymplectic V}
    (h₁ : GraphSympRel G₁ G₂ Q₁) (h₂ : GraphSympRel G₂ G₃ Q₂) :
    GraphSympRel G₁ G₃ (Q₁.mul Q₂) := by
  have hmul_p : pMat G₁ Q₁ * pMat G₂ Q₂ = pMat G₁ (Q₁.mul Q₂) := by
    calc pMat G₁ Q₁ * pMat G₂ Q₂
        = pMat G₁ Q₁ * Matrix.diagonal Q₂.a +
          (pMat G₁ Q₁ * G₂.adjMatrix (ZMod 2)) * Matrix.diagonal Q₂.c := by
          simp only [pMat, mul_add, Matrix.mul_assoc]
      _ = (Matrix.diagonal Q₁.a + G₁.adjMatrix (ZMod 2) * Matrix.diagonal Q₁.c) *
            Matrix.diagonal Q₂.a +
          (Matrix.diagonal Q₁.b + G₁.adjMatrix (ZMod 2) * Matrix.diagonal Q₁.d) *
            Matrix.diagonal Q₂.c := by
          rw [h₁.2]; rfl
      _ = Matrix.diagonal (Q₁.mul Q₂).a +
          G₁.adjMatrix (ZMod 2) * Matrix.diagonal (Q₁.mul Q₂).c := by
          ext u v
          simp only [add_mul, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal, Matrix.add_apply,
            Matrix.mul_diagonal, Matrix.diagonal_apply, LocalSymplectic.mul]
          split_ifs <;> ring
  have hmul_q : pMat G₁ Q₁ * qMat G₂ Q₂ = qMat G₁ (Q₁.mul Q₂) := by
    calc pMat G₁ Q₁ * qMat G₂ Q₂
        = pMat G₁ Q₁ * Matrix.diagonal Q₂.b +
          (pMat G₁ Q₁ * G₂.adjMatrix (ZMod 2)) * Matrix.diagonal Q₂.d := by
          simp only [qMat, mul_add, Matrix.mul_assoc]
      _ = (Matrix.diagonal Q₁.a + G₁.adjMatrix (ZMod 2) * Matrix.diagonal Q₁.c) *
            Matrix.diagonal Q₂.b +
          (Matrix.diagonal Q₁.b + G₁.adjMatrix (ZMod 2) * Matrix.diagonal Q₁.d) *
            Matrix.diagonal Q₂.d := by
          rw [h₁.2]; rfl
      _ = Matrix.diagonal (Q₁.mul Q₂).b +
          G₁.adjMatrix (ZMod 2) * Matrix.diagonal (Q₁.mul Q₂).d := by
          ext u v
          simp only [add_mul, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal, Matrix.add_apply,
            Matrix.mul_diagonal, Matrix.diagonal_apply, LocalSymplectic.mul]
          split_ifs <;> ring
  refine ⟨hmul_p ▸ h₁.1.mul h₂.1, ?_⟩
  rw [← hmul_p, Matrix.mul_assoc, h₂.2, hmul_q]

/-- Applying local complementation `LC_k` corresponds to right-multiplying by `lcStep G k`. -/
theorem graphSympRel_lcStep (G : SimpleGraph V) [DecidableRel G.Adj] (k : V) :
    GraphSympRel G (localComp G k) (LocalSymplectic.lcStep G k) := by
  have hp_sq : pMat G (LocalSymplectic.lcStep G k) * pMat G (LocalSymplectic.lcStep G k) = 1 := by
    ext u v
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hterm : ∀ w : V,
        pMat G (LocalSymplectic.lcStep G k) u w * pMat G (LocalSymplectic.lcStep G k) w v =
        (if u = w then 1 else 0) * (if w = v then 1 else 0) +
        (if u = w then 1 else 0) * (if G.Adj w v ∧ v = k then 1 else 0) +
        (if G.Adj u w ∧ w = k then 1 else 0) * (if w = v then 1 else 0) +
        (if G.Adj u w ∧ w = k then 1 else 0) * (if G.Adj w v ∧ v = k then 1 else 0) := by
      intro w
      have h1 : pMat G (LocalSymplectic.lcStep G k) u w =
          (if u = w then (1 : ZMod 2) else 0) + (if G.Adj u w ∧ w = k then 1 else 0) := by
        rw [pMat_apply]
        simp only [LocalSymplectic.lcStep]
        by_cases hA : G.Adj u w <;> by_cases hK : w = k <;> simp [hA, hK]
      have h2 : pMat G (LocalSymplectic.lcStep G k) w v =
          (if w = v then (1 : ZMod 2) else 0) + (if G.Adj w v ∧ v = k then 1 else 0) := by
        rw [pMat_apply]
        simp only [LocalSymplectic.lcStep]
        by_cases hA : G.Adj w v <;> by_cases hK : v = k <;> simp [hA, hK]
      rw [h1, h2]
      ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have hs1 : (∑ w : V, (if u = w then (1 : ZMod 2) else 0) * (if w = v then 1 else 0)) =
        if u = v then 1 else 0 := by
      rw [Finset.sum_eq_single u]
      · simp
      · intro w _ hwu; simp [Ne.symm hwu]
      · intro hu; exact (hu (Finset.mem_univ u)).elim
    have hs2 : (∑ w : V, (if u = w then (1 : ZMod 2) else 0) *
        (if G.Adj w v ∧ v = k then 1 else 0)) = if G.Adj u v ∧ v = k then 1 else 0 := by
      rw [Finset.sum_eq_single u]
      · simp
      · intro w _ hwu; simp [Ne.symm hwu]
      · intro hu; exact (hu (Finset.mem_univ u)).elim
    have hs3 : (∑ w : V, (if G.Adj u w ∧ w = k then (1 : ZMod 2) else 0) *
        (if w = v then 1 else 0)) = if G.Adj u v ∧ v = k then 1 else 0 := by
      rw [Finset.sum_eq_single v]
      · simp
      · intro w _ hwv; simp [hwv]
      · intro hv; exact (hv (Finset.mem_univ v)).elim
    have hs4 : (∑ w : V, (if G.Adj u w ∧ w = k then (1 : ZMod 2) else 0) *
        (if G.Adj w v ∧ v = k then 1 else 0)) = 0 := by
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      by_cases hwk : w = k
      · subst hwk
        by_cases hvk : v = w
        · subst hvk; simp
        · simp [hvk]
      · simp [hwk]
    rw [hs1, hs2, hs3, hs4, add_zero, add_assoc, zmod2_add_self, add_zero]
  have hunit : IsUnit (pMat G (LocalSymplectic.lcStep G k)) :=
    isUnit_iff_exists_inv.mpr ⟨pMat G (LocalSymplectic.lcStep G k), hp_sq⟩
  refine ⟨hunit, ?_⟩
  have hprod : pMat G (LocalSymplectic.lcStep G k) * qMat G (LocalSymplectic.lcStep G k) =
      (localComp G k).adjMatrix (ZMod 2) := by
    ext u v
    rw [Matrix.mul_apply, SimpleGraph.adjMatrix_apply]
    have hterm : ∀ w : V,
        pMat G (LocalSymplectic.lcStep G k) u w * qMat G (LocalSymplectic.lcStep G k) w v =
        (if u = w then 1 else 0) * qMat G (LocalSymplectic.lcStep G k) w v +
        (if G.Adj u w ∧ w = k then 1 else 0) * qMat G (LocalSymplectic.lcStep G k) w v := by
      intro w
      rw [pMat_apply]
      simp only [LocalSymplectic.lcStep]
      by_cases h1 : u = w <;> by_cases h2 : w = k <;> by_cases h3 : G.Adj u w <;>
        simp [h1, h2, h3, add_mul]
    simp_rw [hterm, Finset.sum_add_distrib]
    have hs1 : (∑ w : V, (if u = w then (1 : ZMod 2) else 0) *
        qMat G (LocalSymplectic.lcStep G k) w v) = qMat G (LocalSymplectic.lcStep G k) u v := by
      rw [Finset.sum_eq_single u]
      · simp
      · intro w _ hwu; simp [Ne.symm hwu]
      · intro hu; exact (hu (Finset.mem_univ u)).elim
    have hs2 : (∑ w : V, (if G.Adj u w ∧ w = k then (1 : ZMod 2) else 0) *
        qMat G (LocalSymplectic.lcStep G k) w v) =
        if G.Adj u k then qMat G (LocalSymplectic.lcStep G k) k v else 0 := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro w _ hwk; simp [hwk]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    rw [hs1, hs2, qMat_apply, qMat_apply]
    simp only [LocalSymplectic.lcStep, localComp_adj]
    by_cases huv : u = v
    · subst huv
      by_cases huk : G.Adj u k
      · have hku : G.Adj k u := G.symm.symm _ _ huk
        simp [huk, hku, zmod2_add_self]
      · have hku : ¬G.Adj k u := fun h ↦ huk (G.symm.symm _ _ h)
        simp [huk, hku]
    · by_cases hkv : k = v
      · subst hkv
        by_cases huk : G.Adj u k <;> simp [huv, huk]
      · by_cases huk : G.Adj u k <;> by_cases hvk : G.Adj v k <;>
          by_cases hadj : G.Adj u v
        · have hkv' : G.Adj k v := G.symm.symm _ _ hvk
          simp [huv, hkv, huk, hvk, hkv', hadj, zmod2_add_self]
        · have hkv' : G.Adj k v := G.symm.symm _ _ hvk
          simp [huv, hkv, huk, hvk, hkv', hadj]
        · have hkv' : ¬G.Adj k v := fun h ↦ hvk (G.symm.symm _ _ h)
          simp [huv, hkv, huk, hvk, hkv', hadj]
        · have hkv' : ¬G.Adj k v := fun h ↦ hvk (G.symm.symm _ _ h)
          simp [huv, hkv, huk, hvk, hkv', hadj]
        · simp [huv, huk, hadj]
        · simp [huv, huk, hadj]
        · simp [huv, huk, hadj]
        · simp [huv, huk, hadj]
  calc pMat G (LocalSymplectic.lcStep G k) * (localComp G k).adjMatrix (ZMod 2)
      = (pMat G (LocalSymplectic.lcStep G k) * pMat G (LocalSymplectic.lcStep G k)) *
          qMat G (LocalSymplectic.lcStep G k) := by
        rw [← hprod, Matrix.mul_assoc]
    _ = qMat G (LocalSymplectic.lcStep G k) := by rw [hp_sq, one_mul]

/-- Stepping `G` to `localComp G k` transforms a symplectic witness `Q` into
`(lcStep G k).mul Q`. -/
theorem graphSympRel_localComp_left {G G' : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] {Q : LocalSymplectic V} (k : V)
    (h : GraphSympRel G G' Q) :
    GraphSympRel (localComp G k) G' ((LocalSymplectic.lcStep G k).mul Q) := by
  have hback : GraphSympRel (localComp G k) G (LocalSymplectic.lcStep G k) := by
    have h1 := graphSympRel_lcStep (localComp G k) k
    have hstep_eq : LocalSymplectic.lcStep (localComp G k) k = LocalSymplectic.lcStep G k := by
      ext v <;> simp [LocalSymplectic.lcStep]
    rw [hstep_eq] at h1
    simpa only [localComp_involutive] using h1
  exact graphSympRel_trans hback h

/-- Every LC-reachable pair admits a `LocalSymplectic` witness. -/
theorem exists_localSymplectic_of_lcReachable {Gs Gt : SimpleGraph V}
    [DecidableRel Gs.Adj] [DecidableRel Gt.Adj] (h : LCReachable Gs Gt) :
    ∃ Q : LocalSymplectic V, GraphSympRel Gs Gt Q := by
  rw [lcReachable_iff] at h
  rcases h with ⟨ks, rfl⟩
  suffices hgen : ∀ (l : List V) (G G' : SimpleGraph V) [DecidableRel G.Adj]
      [DecidableRel G'.Adj], applyLCs G l = G' → ∃ Q : LocalSymplectic V, GraphSympRel G G' Q by
    exact hgen ks Gs _ rfl
  intro l
  induction l with
  | nil =>
    intro G G' hG1 hG2 hG'
    rw [applyLCs_nil] at hG'
    subst hG'
    have hsub : hG1 = hG2 := Subsingleton.elim _ _
    subst hsub
    exact ⟨LocalSymplectic.one, graphSympRel_refl G⟩
  | cons k l ih =>
    intro G G' _ _ hG'
    rw [applyLCs_cons] at hG'
    rcases ih (localComp G k) G' hG' with ⟨Q, hQ⟩
    exact ⟨(LocalSymplectic.lcStep G k).mul Q, graphSympRel_trans (graphSympRel_lcStep G k) hQ⟩

/-- If `Q.c = 0`, then `GraphSympRel G G' Q` forces `G = G'`. -/
theorem eq_of_graphSympRel_of_c_eq_zero {G G' : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] {Q : LocalSymplectic V}
    (h : GraphSympRel G G' Q) (hc : ∀ v, Q.c v = 0) : G = G' := by
  have ha : ∀ v, Q.a v = 1 := fun v ↦ by
    have hd := Q.det_eq_one v
    rw [hc v, mul_zero, add_zero] at hd
    rcases zmod2_eq_zero_or_one (Q.a v) with h0 | h1
    · rw [h0, zero_mul] at hd; exact absurd hd (by decide)
    · exact h1
  have hd : ∀ v, Q.d v = 1 := fun v ↦ by
    have hdet := Q.det_eq_one v
    rw [ha v, one_mul, hc v, mul_zero, add_zero] at hdet
    exact hdet
  have hp : pMat G Q = 1 := by
    ext u v
    rw [pMat_apply, Matrix.one_apply, ha u, hc v]
    simp
  have heq := h.2
  rw [hp, one_mul] at heq
  have hb : ∀ v, Q.b v = 0 := fun v ↦ by
    have hv := congrFun (congrFun heq v) v
    rw [SimpleGraph.adjMatrix_apply, qMat_apply] at hv
    simp at hv
    exact hv.symm
  ext u v
  have huv := congrFun (congrFun heq u) v
  rw [SimpleGraph.adjMatrix_apply, qMat_apply, hb u, hd v] at huv
  simp only [ite_self, zero_add] at huv
  by_cases h1 : G.Adj u v <;> by_cases h2 : G'.Adj u v <;> simp [h1, h2] at huv ⊢

/-- For an isolated vertex `v` of `G`, setting `c_v := 0` preserves `GraphSympRel G G' Q`. -/
theorem graphSympRel_clear_c_of_isIsolated {G G' : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] {Q : LocalSymplectic V} {v : V}
    (h : GraphSympRel G G' Q) (hv : IsIsolated G v) :
    ∃ Q' : LocalSymplectic V, GraphSympRel G G' Q' ∧
      Q'.c v = 0 ∧ ∀ w, w ≠ v → Q'.c w = Q.c w := by
  have hrow_zero : ∀ u, ¬G.Adj v u := (isIsolated_iff G v).mp hv
  have hcol_zero : ∀ u, ¬G.Adj u v := fun u hadj ↦ hrow_zero u (G.symm.symm _ _ hadj)
  have hav : Q.a v = 1 := by
    by_contra hne
    have ha0 : Q.a v = 0 := by
      rcases zmod2_eq_zero_or_one (Q.a v) with h0 | h1
      · exact h0
      · exact (hne h1).elim
    have hmul0 : (pMat G Q).mulVec (Pi.single v (1 : ZMod 2)) = 0 := by
      ext u
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, pMat_apply, hcol_zero u,
        add_zero]
      by_cases huv : u = v
      · subst huv; simp [ha0]
      · simp [huv]
    rcases h.1 with ⟨U, hU⟩
    have hinv := congrArg (fun M ↦ M.mulVec (Pi.single v (1 : ZMod 2)))
      (show (U⁻¹ : (Matrix V V (ZMod 2))ˣ).val * pMat G Q = 1 by
        rw [← hU]; exact Units.inv_mul U)
    rw [← Matrix.mulVec_mulVec, hmul0, Matrix.mulVec_zero, Matrix.one_mulVec] at hinv
    have h1 := congrFun hinv v
    simp at h1
  have hbv : Q.b v = 0 := by
    have hvv := congrFun (congrFun h.2 v) v
    rw [Matrix.mul_apply, qMat_apply] at hvv
    simp only [↓reduceIte, hrow_zero v, add_zero] at hvv
    have hlhs : (∑ w : V, pMat G Q v w * G'.adjMatrix (ZMod 2) w v) = 0 := by
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      rw [pMat_apply, SimpleGraph.adjMatrix_apply]
      by_cases hvw : v = w
      · subst hvw; simp
      · simp [hvw, hrow_zero w]
    rw [hlhs] at hvv
    exact hvv.symm
  have hdv : Q.d v = 1 := by
    have hdet := Q.det_eq_one v
    rw [hav, one_mul, hbv, zero_mul, add_zero] at hdet
    exact hdet
  let Q' : LocalSymplectic V :=
    { a := Q.a
      b := Q.b
      c := Function.update Q.c v 0
      d := Q.d
      det_eq_one := fun w ↦ by
        by_cases hwv : w = v
        · subst hwv; simp [hav, hbv, hdv]
        · simpa [hwv] using Q.det_eq_one w }
  have hp_eq : pMat G Q' = pMat G Q := by
    ext u w
    rw [pMat_apply, pMat_apply]
    by_cases hwv : w = v
    · subst hwv; simp [Q', hcol_zero u]
    · simp [Q', hwv]
  have hq_eq : qMat G Q' = qMat G Q := rfl
  refine ⟨Q', ⟨hp_eq ▸ h.1, by rw [hp_eq, hq_eq]; exact h.2⟩, by simp [Q'], fun w hw ↦ ?_⟩
  simp [Q', hw]

/-- When every active vertex has `a_v = 0` (no Type-1 vertex), the active set has even size and
if nonempty contains an edge of `G`. -/
private theorem even_activeSet_and_exists_edge_of_all_type2 {G G' : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] {Q : LocalSymplectic V}
    (h : GraphSympRel G G' Q) (hall : ∀ v ∈ Q.activeSet, Q.a v = 0) :
    Even Q.activeSet.card ∧
      (Q.activeSet.Nonempty → ∃ u ∈ Q.activeSet, ∃ v ∈ Q.activeSet, G.Adj u v) := by
  have ha_inactive : ∀ v, v ∉ Q.activeSet → Q.a v = 1 := by
    intro v hv
    have hc0 : Q.c v = 0 := by
      rcases zmod2_eq_zero_or_one (Q.c v) with h0 | h1
      · exact h0
      · exact (hv (Q.mem_activeSet v |>.mpr h1)).elim
    have hdet := Q.det_eq_one v
    rw [hc0, mul_zero, add_zero] at hdet
    rcases zmod2_eq_zero_or_one (Q.a v) with h0 | h1
    · rw [h0, zero_mul] at hdet; exact absurd hdet (by decide)
    · exact h1
  let W := { v : V // v ∈ Q.activeSet }
  let M : Matrix W W (ZMod 2) := Matrix.of fun x y ↦ if G.Adj x.1 y.1 then 1 else 0
  have hsym : ∀ x y : W, M x y = M y x := fun x y ↦ by
    simp only [M, Matrix.of_apply, SimpleGraph.adj_comm]
  have hdiag : ∀ x : W, M x x = 0 := fun x ↦ by
    simp [M]
  have hinj : ∀ z : W → ZMod 2, M.mulVec z = 0 → z = 0 := by
    intro z hz
    let extZ : V → ZMod 2 := fun v ↦
      if hv : v ∈ Q.activeSet then z ⟨v, hv⟩
      else ∑ y : W, (if G.Adj v y.1 then 1 else 0) * z y
    have hPmul : (pMat G Q).mulVec extZ = 0 := by
      ext u
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      have hterm : ∀ w : V, pMat G Q u w * extZ w =
          (if u = w then Q.a u * extZ w else 0) +
          (if w ∈ Q.activeSet then (if G.Adj u w then 1 else 0) * extZ w else 0) := by
        intro w
        rw [pMat_apply]
        by_cases hw : w ∈ Q.activeSet
        · have hcw : Q.c w = 1 := (Q.mem_activeSet w).mp hw
          by_cases huw : u = w <;> by_cases hadj : G.Adj u w <;>
            simp [hw, hcw, huw, hadj]
        · have hcw : Q.c w = 0 := by
            rcases zmod2_eq_zero_or_one (Q.c w) with h0 | h1
            · exact h0
            · exact (hw ((Q.mem_activeSet w).mpr h1)).elim
          by_cases huw : u = w <;> simp [hw, hcw, huw]
      simp_rw [hterm, Finset.sum_add_distrib]
      have hs1 : (∑ w : V, if u = w then Q.a u * extZ w else 0) = Q.a u * extZ u := by
        rw [Finset.sum_eq_single u]
        · simp
        · intro w _ hwu; simp [Ne.symm hwu]
        · intro hu; exact (hu (Finset.mem_univ u)).elim
      have hs2 : (∑ w : V, if w ∈ Q.activeSet then
            (if G.Adj u w then (1 : ZMod 2) else 0) * extZ w else 0) =
          ∑ y : W, (if G.Adj u y.1 then 1 else 0) * z y := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [← Finset.sum_coe_sort Q.activeSet
          (fun w ↦ (if G.Adj u w then (1 : ZMod 2) else 0) * extZ w)]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        simp only [extZ, y.2, ↓reduceDIte]
      rw [hs1, hs2]
      by_cases hu : u ∈ Q.activeSet
      · rw [hall u hu, zero_mul, zero_add]
        have hzu := congrFun hz ⟨u, hu⟩
        simpa [Matrix.mulVec, dotProduct, M] using hzu
      · rw [ha_inactive u hu, one_mul]
        simp only [extZ, hu, ↓reduceDIte]
        exact zmod2_add_self _
    rcases h.1 with ⟨U, hU⟩
    have hinv := congrArg (fun A ↦ A.mulVec extZ)
      (show (U⁻¹ : (Matrix V V (ZMod 2))ˣ).val * pMat G Q = 1 by
        rw [← hU]; exact Units.inv_mul U)
    rw [← Matrix.mulVec_mulVec, hPmul, Matrix.mulVec_zero, Matrix.one_mulVec] at hinv
    ext x
    have hx := congrFun hinv x.1
    simp only [extZ, x.2, ↓reduceDIte, Pi.zero_apply] at hx
    exact hx.symm
  have heven : Even Q.activeSet.card := by
    have hcard : Fintype.card W = Q.activeSet.card := Fintype.card_coe Q.activeSet
    rw [← hcard]
    exact even_card_of_isUnit_alternating M hsym hdiag hinj
  refine ⟨heven, ?_⟩
  rintro ⟨u, hu⟩
  by_contra hno
  push Not at hno
  have hzero : M.mulVec (Pi.single ⟨u, hu⟩ (1 : ZMod 2)) = 0 := by
    ext x
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, M, Matrix.of_apply]
    have hna : ¬G.Adj x.1 u := fun hadj ↦ hno u hu x.1 x.2 (G.symm.symm _ _ hadj)
    simp [hna]
  have h1 := congrFun (hinj _ hzero) ⟨u, hu⟩
  simp at h1

/-- General inductive bound: any `GraphSympRel G G' Q` can be realized in at most
`3 * Q.activeSet.card / 2` local complementations. -/
private theorem exists_lc_le_three_halves_active {G G' : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] {Q : LocalSymplectic V}
    (h : GraphSympRel G G' Q) :
    ∃ ks : List V, ks.length ≤ 3 * Q.activeSet.card / 2 ∧ applyLCs G ks = G' := by
  suffices hgen : ∀ (k : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (Q : LocalSymplectic V),
      Q.activeSet.card = k → GraphSympRel G G' Q →
      ∃ ks : List V, ks.length ≤ 3 * k / 2 ∧ applyLCs G ks = G' by
    exact hgen Q.activeSet.card G Q rfl h
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro G _ Q hcard hrel
    by_cases h0 : k = 0
    · subst h0
      have hc0 : ∀ v, Q.c v = 0 := fun v ↦ by
        rcases zmod2_eq_zero_or_one (Q.c v) with hzero | hone
        · exact hzero
        · have hmem : v ∈ Q.activeSet := (Q.mem_activeSet v).mpr hone
          have hpos : 0 < Q.activeSet.card := Finset.card_pos.mpr ⟨v, hmem⟩
          omega
      refine ⟨[], by simp, ?_⟩
      rw [applyLCs_nil]
      exact eq_of_graphSympRel_of_c_eq_zero hrel hc0
    · by_cases ht1 : ∃ v ∈ Q.activeSet, Q.a v = 1
      · obtain ⟨v, hv_mem, hv_a⟩ := ht1
        let Q₁ := (LocalSymplectic.lcStep G v).mul Q
        have hrel₁ : GraphSympRel (localComp G v) G' Q₁ := graphSympRel_localComp_left v hrel
        have hact₁ : Q₁.activeSet = Q.activeSet.erase v := by
          ext w
          simp only [LocalSymplectic.mem_activeSet, Finset.mem_erase, Q₁,
            LocalSymplectic.mul_lcStep_c]
          by_cases hwv : w = v
          · subst hwv
            have hcv : Q.c w = 1 := (Q.mem_activeSet w).mp hv_mem
            simp [hv_a, hcv, zmod2_add_self]
          · simp [hwv]
        have hcard₁ : Q₁.activeSet.card = k - 1 := by
          rw [hact₁, Finset.card_erase_of_mem hv_mem, hcard]
        rcases ih (k - 1) (by omega) (localComp G v) Q₁ hcard₁ hrel₁ with ⟨ks, hlen, heq⟩
        refine ⟨v :: ks, ?_, by simpa [applyLCs_cons] using heq⟩
        simp only [List.length_cons]
        omega
      · push Not at ht1
        have hall : ∀ v ∈ Q.activeSet, Q.a v = 0 := fun v hv ↦ by
          rcases zmod2_eq_zero_or_one (Q.a v) with hzero | hone
          · exact hzero
          · exact (ht1 v hv hone).elim
        have hne : Q.activeSet.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨heven, hedge⟩ := even_activeSet_and_exists_edge_of_all_type2 hrel hall
        obtain ⟨u, hu_mem, v, hv_mem, huv_adj⟩ := hedge hne
        have huv_ne : u ≠ v := G.ne_of_adj huv_adj
        have hcu : Q.c u = 1 := (Q.mem_activeSet u).mp hu_mem
        have hcv : Q.c v = 1 := (Q.mem_activeSet v).mp hv_mem
        have hau : Q.a u = 0 := hall u hu_mem
        have hav : Q.a v = 0 := hall v hv_mem
        -- Step 1: LC_v
        let G₁ := localComp G v
        let Q₁ := (LocalSymplectic.lcStep G v).mul Q
        have hrel₁ : GraphSympRel G₁ G' Q₁ := graphSympRel_localComp_left v hrel
        have hQ₁_c : ∀ w, Q₁.c w = Q.c w := fun w ↦ by
          simp only [Q₁, LocalSymplectic.mul_lcStep_c]
          by_cases hwv : w = v
          · subst hwv; simp [hav]
          · simp [hwv]
        have hQ₁_au : Q₁.a u = 1 := by
          simp only [Q₁, LocalSymplectic.mul_lcStep_a, G.symm.symm _ _ huv_adj, ↓reduceIte, hau,
            hcu, zero_add]
        have hQ₁_av : Q₁.a v = 0 := by
          simp [Q₁, LocalSymplectic.mul_lcStep_a, hav]
        have hG₁_adj : G₁.Adj u v := (localComp_adj_self_right G v u).mpr huv_adj
        -- Step 2: LC_u
        let G₂ := localComp G₁ u
        let Q₂ := (LocalSymplectic.lcStep G₁ u).mul Q₁
        have hrel₂ : GraphSympRel G₂ G' Q₂ := graphSympRel_localComp_left u hrel₁
        have hQ₂_c : ∀ w, Q₂.c w = if w = u then 0 else Q.c w := fun w ↦ by
          simp only [Q₂, LocalSymplectic.mul_lcStep_c, hQ₁_c]
          by_cases hwu : w = u
          · subst hwu; simp [hQ₁_au, hcu, zmod2_add_self]
          · simp [hwu]
        have hQ₂_av : Q₂.a v = 1 := by
          simp [Q₂, LocalSymplectic.mul_lcStep_a, hG₁_adj, hQ₁_av, hQ₁_c v, hcv]
        -- Step 3: LC_v
        let G₃ := localComp G₂ v
        let Q₃ := (LocalSymplectic.lcStep G₂ v).mul Q₂
        have hrel₃ : GraphSympRel G₃ G' Q₃ := graphSympRel_localComp_left v hrel₂
        have hact₃ : Q₃.activeSet = (Q.activeSet.erase u).erase v := by
          ext w
          simp only [LocalSymplectic.mem_activeSet, Finset.mem_erase, Q₃,
            LocalSymplectic.mul_lcStep_c, hQ₂_c]
          by_cases hwv : w = v
          · subst hwv
            simp [huv_ne.symm, hQ₂_av, hcv, zmod2_add_self]
          · by_cases hwu : w = u
            · subst hwu; simp [hwv]
            · simp [hwv, hwu]
        have hv_in_erase : v ∈ Q.activeSet.erase u :=
          Finset.mem_erase.mpr ⟨huv_ne.symm, hv_mem⟩
        have hcard₃ : Q₃.activeSet.card = k - 2 := by
          rw [hact₃, Finset.card_erase_of_mem hv_in_erase, Finset.card_erase_of_mem hu_mem, hcard]
          omega
        have hk2 : 2 ≤ k := by
          obtain ⟨r, hr⟩ := heven
          omega
        rcases ih (k - 2) (by omega) G₃ Q₃ hcard₃ hrel₃ with ⟨ks, hlen, heq⟩
        refine ⟨v :: u :: v :: ks, ?_, ?_⟩
        · simp only [List.length_cons]
          omega
        · simpa only [applyLCs_cons, G₁, G₂, G₃] using heq

/-- Van den Nest–Dehaene–De Moor / Bouchet characterization: two graphs on `V` are
LC-equivalent iff they are related by a `LocalSymplectic` transformation. -/
theorem lcReachable_iff_exists_localSymplectic (Gs Gt : SimpleGraph V)
    [DecidableRel Gs.Adj] [DecidableRel Gt.Adj] :
    LCReachable Gs Gt ↔ ∃ Q : LocalSymplectic V, GraphSympRel Gs Gt Q := by
  constructor
  · exact exists_localSymplectic_of_lcReachable
  · rintro ⟨Q, hrel⟩
    rcases exists_lc_le_three_halves_active hrel with ⟨ks, _, heq⟩
    exact (lcReachable_iff Gs Gt).mpr ⟨ks, heq⟩

end SymplecticRelation

/-! ### Bouchet's LC diameter bound and LC+VD completeness threshold (§3.2) -/

/-- **Bouchet's LC diameter bound** (`main.tex:748`): `M = 3 * (n - (n mod 2)) / 2`. -/
def bouchetBound (n : ℕ) : ℕ :=
  3 * (n - n % 2) / 2

/-- Equivalent floor form `bouchetBound n = 3 * (n / 2)`. -/
theorem bouchetBound_eq (n : ℕ) : bouchetBound n = 3 * (n / 2) := by
  simp only [bouchetBound]
  omega

section CompletenessThreshold

variable {V : Type u} [Fintype V]

/-- **Section 3.2 Observation 1 (`main.tex:748`, Bouchet 1991 §4)**: any two LC-equivalent graphs
on `V` are connected by a sequence of at most `bouchetBound (Fintype.card V)` local
complementations. Proved unconditionally under standard Lean axioms. -/
theorem bouchet_lc_length_bound {Gs Gt : SimpleGraph V}
    (h : LCReachable Gs Gt) :
    ∃ ks : List V, ks.length ≤ bouchetBound (Fintype.card V) ∧ applyLCs Gs ks = Gt := by
  classical
  obtain ⟨Q, hrel⟩ := exists_localSymplectic_of_lcReachable h
  have hle_card : Q.activeSet.card ≤ Fintype.card V := Finset.card_le_univ Q.activeSet
  by_cases hlt : Q.activeSet.card < Fintype.card V ∨ Even (Fintype.card V)
  · rcases exists_lc_le_three_halves_active hrel with ⟨ks, hlen, heq⟩
    refine ⟨ks, le_trans hlen ?_, heq⟩
    rw [bouchetBound_eq]
    rcases hlt with hlt' | ⟨r, hr⟩
    · omega
    · omega
  · push Not at hlt
    have hcard_eq : Q.activeSet.card = Fintype.card V := le_antisymm hle_card hlt.1
    have hact_univ : Q.activeSet = Finset.univ :=
      Finset.eq_univ_of_card Q.activeSet hcard_eq
    have hall_c : ∀ v : V, Q.c v = 1 := fun v ↦
      (Q.mem_activeSet v).mp (hact_univ ▸ Finset.mem_univ v)
    have hnot_even : ¬Even (Fintype.card V) := Nat.not_even_iff_odd.mpr hlt.2
    have hodd : Fintype.card V % 2 = 1 := by
      rw [Nat.even_iff] at hnot_even
      omega
    have hex_t1 : ∃ v : V, Q.a v = 1 := by
      by_contra hno
      push Not at hno
      have hall0 : ∀ v ∈ Q.activeSet, Q.a v = 0 := fun v _ ↦ by
        rcases zmod2_eq_zero_or_one (Q.a v) with h0 | h1
        · exact h0
        · exact (hno v h1).elim
      have hev := (even_activeSet_and_exists_edge_of_all_type2 hrel hall0).1
      rw [hcard_eq] at hev
      exact hnot_even hev
    by_cases hgood : ∃ v : V, Q.a v = 1 ∧ ∃ u : V, u ≠ v ∧
        ((LocalSymplectic.lcStep Gs v).mul Q).a u = 1
    · obtain ⟨v, hv_a, u, huv, hu_a⟩ := hgood
      let G₁ := localComp Gs v
      let Q₁ := (LocalSymplectic.lcStep Gs v).mul Q
      have hrel₁ : GraphSympRel G₁ Gt Q₁ := graphSympRel_localComp_left v hrel
      have hQ₁_c : ∀ w, Q₁.c w = if w = v then 0 else 1 := fun w ↦ by
        simp only [Q₁, LocalSymplectic.mul_lcStep_c, hall_c]
        by_cases hwv : w = v
        · subst hwv; simp [hv_a, zmod2_add_self]
        · simp [hwv]
      let G₂ := localComp G₁ u
      let Q₂ := (LocalSymplectic.lcStep G₁ u).mul Q₁
      have hrel₂ : GraphSympRel G₂ Gt Q₂ := graphSympRel_localComp_left u hrel₁
      have hact₂ : Q₂.activeSet = (Finset.univ.erase v).erase u := by
        ext w
        simp only [LocalSymplectic.mem_activeSet, Finset.mem_erase, Finset.mem_univ, and_true,
          Q₂, LocalSymplectic.mul_lcStep_c, hQ₁_c]
        by_cases hwu : w = u
        · subst hwu
          have hQ₁u : Q₁.a w = 1 := hu_a
          simp only [↓reduceIte, hQ₁u, huv, zmod2_add_self, ne_eq, not_true_eq_false, false_and,
            iff_false]
          decide
        · by_cases hwv : w = v
          · subst hwv
            simp only [hwu, ↓reduceIte, add_zero, ne_eq, not_true_eq_false, and_false, iff_false]
            decide
          · simp [hwu, hwv]
      have hu_in : u ∈ (Finset.univ : Finset V).erase v :=
        Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩
      have hcard₂ : Q₂.activeSet.card = Fintype.card V - 2 := by
        rw [hact₂, Finset.card_erase_of_mem hu_in, Finset.card_erase_of_mem (Finset.mem_univ v),
          Finset.card_univ]
        omega
      have hcard_ge2 : 2 ≤ Fintype.card V := by
        have h2 : ({u, v} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
        rw [Finset.card_pair huv] at h2
        exact h2
      rcases exists_lc_le_three_halves_active hrel₂ with ⟨ks, hlen, heq⟩
      rw [hcard₂] at hlen
      refine ⟨v :: u :: ks, ?_, by simpa only [applyLCs_cons, G₁, G₂] using heq⟩
      simp only [List.length_cons, bouchetBound_eq]
      omega
    · push Not at hgood
      obtain ⟨v, hv_a⟩ := hex_t1
      have hT1_unique : ∀ w : V, Q.a w = 1 → w = v := by
        intro w hw_a
        by_contra hwv
        have hrow_eq : ∀ z : V, pMat Gs Q v z = pMat Gs Q w z := by
          intro z
          rw [pMat_apply, pMat_apply, hall_c z]
          have hstep_v := hgood v hv_a z
          have hstep_w := hgood w hw_a z
          simp only [LocalSymplectic.mul_lcStep_a, hall_c z] at hstep_v hstep_w
          by_cases hzv : z = v
          · subst hzv
            have hvw_adj : Gs.Adj w z := by
              by_contra hna
              have := hstep_w (Ne.symm hwv)
              simp [hna, hv_a] at this
            simp [hv_a, hwv, hvw_adj]
          · by_cases hzw : z = w
            · subst hzw
              have hvw_adj : Gs.Adj v z := by
                by_contra hna
                have := hstep_v hwv
                simp [hna, hw_a] at this
              simp [hw_a, Ne.symm hwv, hvw_adj]
            · by_cases haz : Q.a z = 1
              · have hvz : Gs.Adj v z := by
                  by_contra hna
                  have := hstep_v hzv
                  simp [hna, haz] at this
                have hwz : Gs.Adj w z := by
                  by_contra hna
                  have := hstep_w hzw
                  simp [hna, haz] at this
                simp [Ne.symm hzv, Ne.symm hzw, hvz, hwz]
              · have haz0 : Q.a z = 0 := by
                  rcases zmod2_eq_zero_or_one (Q.a z) with h0 | h1
                  · exact h0
                  · exact (haz h1).elim
                have hvz : ¬Gs.Adj v z := by
                  intro hadj
                  have := hstep_v hzv
                  simp [hadj, haz0] at this
                have hwz : ¬Gs.Adj w z := by
                  intro hadj
                  have := hstep_w hzw
                  simp [hadj, haz0] at this
                simp [Ne.symm hzv, Ne.symm hzw, hvz, hwz]
        let vec : V → ZMod 2 := Pi.single v 1 + Pi.single w 1
        have hvecMul : Matrix.vecMul vec (pMat Gs Q) = 0 := by
          ext z
          simp only [Matrix.vecMul, dotProduct, vec, Pi.add_apply, Pi.zero_apply, add_mul,
            Finset.sum_add_distrib, Pi.single_apply, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hrow_eq z]
          exact zmod2_add_self _
        rcases hrel.1 with ⟨U, hU⟩
        have hinv := congrArg (fun A ↦ Matrix.vecMul vec A)
          (show pMat Gs Q * (U⁻¹ : (Matrix V V (ZMod 2))ˣ).val = 1 by
            rw [← hU]; exact Units.mul_inv U)
        rw [← Matrix.vecMul_vecMul, hvecMul, Matrix.zero_vecMul, Matrix.vecMul_one] at hinv
        have hv1 := congrFun hinv v
        simp [vec, hwv] at hv1
      have hv_iso : IsIsolated Gs v := by
        rw [isIsolated_iff]
        intro u hadj
        have huv : u ≠ v := (Gs.ne_of_adj hadj).symm
        have hau0 : Q.a u = 0 := by
          rcases zmod2_eq_zero_or_one (Q.a u) with h0 | h1
          · exact h0
          · exact (huv (hT1_unique u h1)).elim
        have := hgood v hv_a u huv
        simp [LocalSymplectic.mul_lcStep_a, hadj, hall_c u, hau0] at this
      obtain ⟨Q', hrel', hQ'v, hQ'other⟩ := graphSympRel_clear_c_of_isIsolated hrel hv_iso
      have hact' : Q'.activeSet = Finset.univ.erase v := by
        ext w
        simp only [LocalSymplectic.mem_activeSet, Finset.mem_erase, Finset.mem_univ, and_true]
        by_cases hwv : w = v
        · subst hwv; simp [hQ'v]
        · simp [hwv, hQ'other w hwv, hall_c w]
      have hcard' : Q'.activeSet.card = Fintype.card V - 1 := by
        rw [hact', Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
      rcases exists_lc_le_three_halves_active hrel' with ⟨ks, hlen, heq⟩
      rw [hcard'] at hlen
      refine ⟨ks, le_trans hlen ?_, heq⟩
      rw [bouchetBound_eq]
      omega

/-- **Section 3.2 Completeness Threshold (`main.tex:775`)**: if `Gs` can be transformed into `Gt`
under LC+VD, then there exist a list `lcs` of at most `bouchetBound (Fintype.card V)` local
complementations and a duplicate-free list `vds` of at most `(isolatedFinset Gt).card` vertex
deletions (all isolated in `Gt`) such that `applyVDs (applyLCs Gs lcs) vds = Gt`. -/
theorem lcvd_completeness_threshold {Gs Gt : SimpleGraph V} [DecidableRel Gt.Adj]
    (h : LCVDReachable Gs Gt) :
    ∃ (lcs vds : List V),
      lcs.length ≤ bouchetBound (Fintype.card V) ∧
      vds.length ≤ (isolatedFinset Gt).card ∧
      vds.Nodup ∧
      (∀ k ∈ vds, IsIsolated Gt k) ∧
      applyVDs (applyLCs Gs lcs) vds = Gt := by
  classical
  obtain ⟨lcs₀, vds, hnodup, hiso, heq⟩ := lcvd_postpone_vertexDelete h
  obtain ⟨lcs, hlc_len, hlc_eq⟩ := bouchet_lc_length_bound ((lcReachable_iff _ _).mpr ⟨lcs₀, rfl⟩)
  have hvd_len : vds.length ≤ (isolatedFinset Gt).card := by
    have hsub : vds.toFinset ⊆ isolatedFinset Gt := by
      intro k hk
      rw [mem_isolatedFinset]
      exact hiso k (List.mem_toFinset.mp hk)
    calc vds.length = vds.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
      _ ≤ (isolatedFinset Gt).card := Finset.card_le_card hsub
  exact ⟨lcs, vds, hlc_len, hvd_len, hnodup, hiso, by rw [hlc_eq, heq]⟩

/-- **Section 3.2 Completeness Threshold (total step bound, `main.tex:775`)**: LC+VD
reachability implies bounded synthesis reachability in at most
`bouchetBound (Fintype.card V) + (isolatedFinset Gt).card` steps. -/
theorem lcvd_completeness_threshold_steps {Gs Gt : SimpleGraph V} [DecidableRel Gt.Adj]
    (h : LCVDReachable Gs Gt) :
    SynthReachableIn (∅ : Set (V × V))
      (bouchetBound (Fintype.card V) + (isolatedFinset Gt).card) Gs Gt := by
  obtain ⟨lcs, vds, hlc_len, hvd_len, _, _, heq⟩ := lcvd_completeness_threshold h
  rw [synthReachableIn_iff]
  refine ⟨lcs.map GraphOp.lc ++ vds.map GraphOp.vd, ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_map]
    omega
  · intro op hop
    rcases List.mem_append.mp hop with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨k, _, rfl⟩
      simp
    · rcases List.mem_map.mp h2 with ⟨k, _, rfl⟩
      simp
  · rw [applyOps_append, applyOps_map_lc, applyOps_map_vd, heq]

/-- **Section 3.2 Figure 3 Normal Form (`\label{fig:gs-transform-circ}`, `main.tex:755-775`)**:
if `Gs` can be transformed into `Gt` under LC+VD, then there exists a sequence of at most
`bouchetBound (Fintype.card V)` local complementations such that subsequently deleting every
vertex isolated in `Gt` produces `Gt`. -/
theorem lcvd_completeness_exact_isolated_vd {Gs Gt : SimpleGraph V} [DecidableRel Gt.Adj]
    (h : LCVDReachable Gs Gt) :
    ∃ lcs : List V,
      lcs.length ≤ bouchetBound (Fintype.card V) ∧
      applyVDs (applyLCs Gs lcs) (isolatedFinset Gt).toList = Gt := by
  obtain ⟨lcs, vds, hlc_len, _, _, hiso, heq⟩ := lcvd_completeness_threshold h
  refine ⟨lcs, hlc_len, ?_⟩
  have hsub := applyVDs_eq_of_subset_isolated (G := applyLCs Gs lcs)
    (vds₁ := vds) (vds₂ := (isolatedFinset Gt).toList)
    (fun k hk ↦ Finset.mem_toList.mpr ((mem_isolatedFinset Gt k).mpr (hiso k hk)))
    (fun k hk ↦ heq ▸ (mem_isolatedFinset Gt k).mp (Finset.mem_toList.mp hk))
  exact hsub.trans heq

/-- Converse direction of the completeness threshold: LC+VD reachability holds if and only if
bounded LC+VD synthesis succeeds within `bouchetBound (Fintype.card V) + (isolatedFinset Gt).card`
steps. -/
theorem lcvdReachable_iff_synthReachableIn_threshold (Gs Gt : SimpleGraph V)
    [DecidableRel Gt.Adj] :
    LCVDReachable Gs Gt ↔
      SynthReachableIn (∅ : Set (V × V))
        (bouchetBound (Fintype.card V) + (isolatedFinset Gt).card) Gs Gt := by
  constructor
  · exact lcvd_completeness_threshold_steps
  · intro h
    rw [synthReachableIn_iff] at h
    rcases h with ⟨ops, _, hall, heq⟩
    exact (synthReachable_empty_iff Gs Gt).mp ((synthReachable_iff _ _ _).mpr ⟨ops, hall, heq⟩)

end CompletenessThreshold

end Papers.arxiv_2309_03593
