module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claude Crépeau, John Stuart,
   "Zero-Knowledge MIPs using Homomorphic Commitment Schemes", arXiv:2304.09784,
   https://arxiv.org/abs/2304.09784. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Computability.PCP.TwoProverGame
public import CslibFrontier.Computability.PCP.TwoProverGame.Quantum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.PCP.TwoProverGame.Naimark
import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Prover Games, Coupled Games, Projectivity, and Soundness Bounds

Formalization of Section 3 (`Tools`) of Claude Crépeau and John Stuart,
*Zero-Knowledge MIPs using Homomorphic Commitment Schemes* (`arXiv:2304.09784`), built directly on
the canonical `Cslib.PCP.TwoProverGame` and `Cslib.PCP.QuantumStrategy` carriers from
`CslibFrontier`.

## Main definitions

* `Papers.arxiv_2304_09784.DistinctPair`: ordered pairs `(y, y')` of distinct elements `y ≠ y'`.
* `Papers.arxiv_2304_09784.uniformGame`: a two-prover game on the uniform question distribution
  (Definition 1, ).
* `Papers.arxiv_2304_09784.coupledGame`: the coupled game $G_{\mathrm{coup}}$ where Bob answers
  two distinct questions simultaneously (Definition 2, ).
* `Papers.arxiv_2304_09784.IsProjectiveGame`: $S$-projectivity of a two-prover game
  (Definition 3, ).

## Main results

* `Papers.arxiv_2304_09784.quantumValue_le_inv_card_of_bob_determines_alice`: quantum
  no-signalling upper bound $\omega^*(H) \le 1 / |I_A|$ when Bob's input and output determine
  Alice's uniform input.
* `Papers.arxiv_2304_09784.coupledGame_quantumValue_ge_sharp` and
  `Papers.arxiv_2304_09784.prop_bound1`: unconditional proof under standard Lean axioms of
  Proposition 1:
  $\omega^*(G_{\mathrm{coup}}) \ge \frac{1}{64 S}(\omega^*(G) - \frac{1}{|I_B|})^3$ for every
  $S$-projective uniform game $G$ ($S > 0$).
* `Papers.arxiv_2304_09784.prop_bound`: Proposition 2:
  $2 \omega(G) - 1 \le \omega(G_{\mathrm{coup}})$ for every uniform game with $|I_B| = 2$.
-/

public section

namespace Papers.arxiv_2304_09784

open Cslib.PCP Cslib.Probability.PMF Cslib.Quantum Finset Matrix
open scoped BigOperators Kronecker ComplexOrder MatrixOrder

/-! ### Distinct pairs and game constructions -/

/-- An ordered pair of distinct elements of `α`, modeling Bob's input `(y, y')` with `y ≠ y'`
in the coupled game $G_{\mathrm{coup}}$ (`main.tex`, Definition 2, ). -/
@[ext]
structure DistinctPair (α : Type*) where
  /-- First coordinate. -/
  fst : α
  /-- Second coordinate. -/
  snd : α
  /-- The two coordinates are distinct. -/
  ne : fst ≠ snd

instance instDecidableEqDistinctPair {α : Type*} [DecidableEq α] :
    DecidableEq (DistinctPair α) :=
  fun p q =>
    if h1 : p.fst = q.fst then
      if h2 : p.snd = q.snd then
        isTrue (DistinctPair.ext h1 h2)
      else
        isFalse fun h => h2 (congrArg DistinctPair.snd h)
    else
      isFalse fun h => h1 (congrArg DistinctPair.fst h)

/-- Equivalence between `DistinctPair α` and `{ p : α × α // p.1 ≠ p.2 }`. -/
def distinctPairEquivSubtype {α : Type*} : DistinctPair α ≃ { p : α × α // p.1 ≠ p.2 } where
  toFun p := ⟨(p.fst, p.snd), p.ne⟩
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv p := by cases p; rfl
  right_inv p := by rcases p with ⟨⟨_, _⟩, _⟩; rfl

instance instFintypeDistinctPair {α : Type*} [Fintype α] [DecidableEq α] :
    Fintype (DistinctPair α) :=
  Fintype.ofEquiv { p : α × α // p.1 ≠ p.2 } distinctPairEquivSubtype.symm

instance instNonemptyDistinctPair {α : Type*} [Nontrivial α] :
    Nonempty (DistinctPair α) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  exact ⟨⟨x, y, hxy⟩⟩

/-- There are `|α| * (|α| - 1)` ordered pairs of distinct elements of a finite type `α`. -/
theorem card_distinctPair (α : Type*) [Fintype α] [DecidableEq α] :
    Fintype.card (DistinctPair α) = Fintype.card α * (Fintype.card α - 1) := by
  rw [Fintype.card_congr (distinctPairEquivSubtype (α := α)), Fintype.card_subtype]
  have hpart : (univ.filter fun p : α × α => p.1 ≠ p.2).card +
      (univ.filter fun p : α × α => p.1 = p.2).card = Fintype.card (α × α) := by
    have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (α × α)))
      (p := fun p : α × α => p.1 = p.2)
    rw [add_comm, card_univ] at h
    exact h
  have hdiag : (univ.filter fun p : α × α => p.1 = p.2).card = Fintype.card α := by
    have heq : (univ.filter fun p : α × α => p.1 = p.2) =
        univ.image (fun x : α => (x, x)) := by
      ext ⟨x, y⟩
      simp [eq_comm]
    rw [heq, card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), card_univ]
  rw [hdiag, Fintype.card_prod] at hpart
  cases h : Fintype.card α with
  | zero =>
    rw [h] at hpart
    omega
  | succ k =>
    rw [h] at hpart
    simp only [Nat.add_sub_cancel]
    have hmul : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
    omega

/-- Sum over `DistinctPair α` rewritten as a nested sum over `y : α` and `y' ≠ y`. -/
theorem sum_distinctPair {α β : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid β]
    (f : α → α → β) :
    ∑ p : DistinctPair α, f p.fst p.snd =
      ∑ y : α, ∑ y' ∈ univ.filter (fun y' => y ≠ y'), f y y' := by
  have heq : ∑ p : DistinctPair α, f p.fst p.snd =
      ∑ p : { p : α × α // p.1 ≠ p.2 }, f p.1.1 p.1.2 :=
    Fintype.sum_equiv (distinctPairEquivSubtype (α := α)) _ _ (fun _ => rfl)
  rw [heq, ← Finset.sum_subtype (univ.filter fun p : α × α => p.1 ≠ p.2) (by simp)
    (fun p => f p.1 p.2)]
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_filter]

/-- A two-prover game on the uniform distribution (`main.tex`, Definition 1, ).
Alice receives uniform `x : I_A`, Bob receives uniform `y : I_B`, and their answers `(a, b)` win
iff `accepts x y a b`. -/
@[expose] noncomputable def uniformGame {I_A I_B O_A O_B : Type*}
    [Fintype I_A] [Nonempty I_A] [Fintype I_B] [Nonempty I_B]
    (accepts : I_A → I_B → O_A → O_B → Prop) :
    TwoProverGame I_A I_B O_A O_B where
  questions := uniformOfFintype (I_A × I_B)
  accepts := accepts

@[simp]
theorem uniformGame_questions {I_A I_B O_A O_B : Type*}
    [Fintype I_A] [Nonempty I_A] [Fintype I_B] [Nonempty I_B]
    (accepts : I_A → I_B → O_A → O_B → Prop) :
    (uniformGame accepts).questions = uniformOfFintype (I_A × I_B) := rfl

@[simp]
theorem uniformGame_accepts {I_A I_B O_A O_B : Type*}
    [Fintype I_A] [Nonempty I_A] [Fintype I_B] [Nonempty I_B]
    (accepts : I_A → I_B → O_A → O_B → Prop) :
    (uniformGame accepts).accepts = accepts := rfl

/-- The coupled game $G_{\mathrm{coup}}$ associated to a two-prover game $G$ (`main.tex`,
Definition 2, ): Alice receives a uniform $x \in I_A$, Bob receives a
uniform pair of distinct inputs $(y, y') \in I_B \times I_B$ ($y \ne y'$), Alice outputs $a$,
Bob outputs $(b, b')$, and they win iff both $(x, y, a, b)$ and $(x, y', a, b')$ win $G$. -/
@[expose] noncomputable def coupledGame {I_A I_B O_A O_B : Type*}
    [Fintype I_A] [Nonempty I_A] [Fintype I_B] [Nontrivial I_B] [DecidableEq I_B]
    (G : TwoProverGame I_A I_B O_A O_B) :
    TwoProverGame I_A (DistinctPair I_B) O_A (O_B × O_B) where
  questions := uniformOfFintype (I_A × DistinctPair I_B)
  accepts x yy' a bb' := G.accepts x yy'.fst a bb'.1 ∧ G.accepts x yy'.snd a bb'.2

@[simp]
theorem coupledGame_accepts {I_A I_B O_A O_B : Type*}
    [Fintype I_A] [Nonempty I_A] [Fintype I_B] [Nontrivial I_B] [DecidableEq I_B]
    (G : TwoProverGame I_A I_B O_A O_B) (x : I_A) (yy' : DistinctPair I_B)
    (a : O_A) (bb' : O_B × O_B) :
    (coupledGame G).accepts x yy' a bb' =
      (G.accepts x yy'.fst a bb'.1 ∧ G.accepts x yy'.snd a bb'.2) := rfl

/-- A game $G$ is **$S$-projective** (`main.tex`, Definition 3, ) if for
every $(x, y, a)$, Bob has at most $S$ winning outputs $b$. -/
@[expose] def IsProjectiveGame {I_A I_B O_A O_B : Type*}
    (G : TwoProverGame I_A I_B O_A O_B) (S : ℕ) : Prop :=
  ∀ (x : I_A) (y : I_B) (a : O_A), Nat.card { b : O_B // G.accepts x y a b } ≤ S

/-- Characterization of $S$-projectivity in terms of `Finset.filter` cardinality. -/
theorem IsProjectiveGame.card_filter_le {I_A I_B O_A O_B : Type*} [Fintype O_B]
    {G : TwoProverGame I_A I_B O_A O_B} {S : ℕ} (hG : IsProjectiveGame G S)
    (x : I_A) (y : I_B) (a : O_A) [DecidablePred (G.accepts x y a)] :
    (univ.filter fun b : O_B => G.accepts x y a b).card ≤ S := by
  have h := hG x y a
  rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at h

/-- Construct `IsProjectiveGame` from a `Finset.filter` cardinality bound. -/
theorem isProjectiveGame_of_card_filter_le {I_A I_B O_A O_B : Type*} [Fintype O_B]
    (G : TwoProverGame I_A I_B O_A O_B) {S : ℕ}
    [∀ x y a, DecidablePred (G.accepts x y a)]
    (h : ∀ x y a, (univ.filter fun b : O_B => G.accepts x y a b).card ≤ S) :
    IsProjectiveGame G S := by
  intro x y a
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact h x y a

/-! ### Quantum no-signalling bound -/

/-- Uniform-question winning probability of a quantum strategy written as an explicit average. -/
theorem uniform_quantumWinProb_eq {X Y A B ι κ : Type*}
    [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [Fintype A] [Fintype B]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (G : TwoProverGame X Y A B) (hQ : G.questions = uniformOfFintype (X × Y))
    [∀ x y a b, Decidable (G.accepts x y a b)] (S : QuantumStrategy X Y A B ι κ) :
    G.quantumWinProb S =
      ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))⁻¹ *
        ∑ x : X, ∑ y : Y, ∑ a : A, ∑ b : B,
          if G.accepts x y a b then S.prob x y a b else 0 := by
  rw [G.quantumWinProb_eq_sum S, mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hxy : (G.questions (x, y)).toReal =
      ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))⁻¹ := by
    rw [hQ, uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Fintype.card_prod, Nat.cast_mul]
  rw [hxy]
  rfl

/-- **Quantum no-signalling bound**: in any two-prover game $H$ with uniformly random questions
`(x, y)`, if whenever `(x, y, a, b)` wins Bob's input `y` and output `b` uniquely determine Alice's
input `x` via a function `g : Y → B → X`, then $\omega^*(H) \le 1 / |X|$. -/
theorem quantumValue_le_inv_card_of_bob_determines_alice {X Y A B : Type*}
    [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [Fintype A] [Fintype B]
    (H : TwoProverGame X Y A B) (hQ : H.questions = uniformOfFintype (X × Y))
    (g : Y → B → X) (hg : ∀ x y a b, H.accepts x y a b → g y b = x) :
    H.quantumValue ≤ ((Fintype.card X : ℝ))⁻¹ := by
  classical
  have hXpos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hYpos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  refine H.quantumValue_le (by positivity) fun {ι κ} _ _ _ _ S => ?_
  rw [uniform_quantumWinProb_eq H hQ S]
  have hstep1 :
      ∑ x : X, ∑ y : Y, ∑ a : A, ∑ b : B, (if H.accepts x y a b then S.prob x y a b else 0) ≤
        ∑ x : X, ∑ y : Y, ∑ a : A, ∑ b : B, (if g y b = x then S.prob x y a b else 0) := by
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (hg x y a b h1) h2
    · exact S.prob_nonneg x y a b
    · exact le_rfl
  have hmarg (x : X) (y : Y) (b : B) :
      ∑ a : A, S.prob x y a b =
        (star S.state.ofLp ⬝ᵥ (((1 : Matrix ι ι ℂ) ⊗ₖ (S.bob y).effect b) *ᵥ S.state.ofLp)).re := by
    simp only [QuantumStrategy.prob_eq, ← Complex.re_sum, ← dotProduct_sum, ← sum_mulVec]
    congr 3
    have hsum : ∑ a : A, (S.alice x).effect a ⊗ₖ (S.bob y).effect b =
        (∑ a : A, (S.alice x).effect a) ⊗ₖ (S.bob y).effect b := by
      ext ⟨i, k⟩ ⟨j, l⟩
      simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]
    rw [hsum, (S.alice x).sum_effect]
  have hstep2 :
      ∑ x : X, ∑ y : Y, ∑ a : A, ∑ b : B, (if g y b = x then S.prob x y a b else 0) =
        (Fintype.card Y : ℝ) := by
    have hswap : ∀ x : X, ∀ y : Y,
        ∑ a : A, ∑ b : B, (if g y b = x then S.prob x y a b else 0) =
          ∑ b : B, if g y b = x then
            (star S.state.ofLp ⬝ᵥ
              (((1 : Matrix ι ι ℂ) ⊗ₖ (S.bob y).effect b) *ᵥ S.state.ofLp)).re else 0 := by
      intro x y
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hgb : g y b = x
      · simp [hgb, hmarg]
      · simp [hgb]
    simp_rw [hswap]
    rw [Finset.sum_comm]
    have hy : ∀ y : Y,
        ∑ x : X, ∑ b : B, (if g y b = x then
          (star S.state.ofLp ⬝ᵥ
            (((1 : Matrix ι ι ℂ) ⊗ₖ (S.bob y).effect b) *ᵥ S.state.ofLp)).re else 0) = 1 := by
      intro y
      rw [Finset.sum_comm]
      have hb : ∀ b : B,
          ∑ x : X, (if g y b = x then
            (star S.state.ofLp ⬝ᵥ
              (((1 : Matrix ι ι ℂ) ⊗ₖ (S.bob y).effect b) *ᵥ S.state.ofLp)).re else 0) =
            (star S.state.ofLp ⬝ᵥ
              (((1 : Matrix ι ι ℂ) ⊗ₖ (S.bob y).effect b) *ᵥ S.state.ofLp)).re := by
        intro b
        simp [Finset.sum_ite_eq]
      simp_rw [hb, ← Complex.re_sum, ← dotProduct_sum, ← sum_mulVec]
      have hsumB : ∑ b : B, (1 : Matrix ι ι ℂ) ⊗ₖ (S.bob y).effect b = 1 := by
        have h1 : ∑ b : B, (1 : Matrix ι ι ℂ) ⊗ₖ (S.bob y).effect b =
            (1 : Matrix ι ι ℂ) ⊗ₖ ∑ b : B, (S.bob y).effect b := by
          ext ⟨i, k⟩ ⟨j, l⟩
          simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.mul_sum]
        rw [h1, (S.bob y).sum_effect, one_kronecker_one]
      rw [hsumB, one_mulVec, EuclideanSpace.star_dotProduct_self_eq_norm_sq, S.norm_state]
      simp
    simp [hy]
  have hinv_nn : (0 : ℝ) ≤ ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))⁻¹ := by positivity
  calc
    ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))⁻¹ *
        ∑ x : X, ∑ y : Y, ∑ a : A, ∑ b : B, (if H.accepts x y a b then S.prob x y a b else 0)
      ≤ ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))⁻¹ *
          ∑ x : X, ∑ y : Y, ∑ a : A, ∑ b : B, (if g y b = x then S.prob x y a b else 0) :=
          mul_le_mul_of_nonneg_left hstep1 hinv_nn
    _ = ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))⁻¹ * (Fintype.card Y : ℝ) := by
          rw [hstep2]
    _ = ((Fintype.card X : ℝ))⁻¹ := by
          field_simp [hXpos.ne', hYpos.ne']

/-! ### Projective POVM orthogonality and sequential measurements -/

section ProjectivePOVM

variable {B κ : Type*} [Fintype B] [Fintype κ] [DecidableEq κ]

/-- Distinct effects of a projective POVM are pairwise orthogonal (`P_b * P_{b'} = 0`). -/
private theorem projective_effect_mul_eq_zero {P : POVM B κ} (hP : P.toMeasurement.IsProjective)
    {b₁ b₂ : B} (hne : b₁ ≠ b₂) : P.effect b₁ * P.effect b₂ = 0 := by
  classical
  have hH (b : B) : (P.effect b)ᴴ = P.effect b := (P.posSemidef b).isHermitian.eq
  have hIdem (b : B) : P.effect b * P.effect b = P.effect b := hP b
  have hsum0 : ∑ b ∈ univ.erase b₁, P.effect b₁ * P.effect b * P.effect b₁ = 0 := by
    have hcompl : ∑ b ∈ univ.erase b₁, P.effect b = 1 - P.effect b₁ := by
      have h1 := P.sum_effect
      rw [← Finset.add_sum_erase _ _ (mem_univ b₁)] at h1
      exact eq_sub_of_add_eq' h1
    rw [← Finset.sum_mul, ← Finset.mul_sum, hcompl, Matrix.mul_sub, Matrix.mul_one, hIdem,
      sub_mul, hIdem, sub_self]
  have hvec (v : κ → ℂ) : (P.effect b₂ * P.effect b₁) *ᵥ v = 0 := by
    have hnonneg (b : B) :
        0 ≤ (star v ⬝ᵥ ((P.effect b₁ * P.effect b * P.effect b₁) *ᵥ v)).re := by
      have hpsd : (P.effect b₁ * P.effect b * P.effect b₁).PosSemidef := by
        simpa only [hH b₁] using (P.posSemidef b).conjTranspose_mul_mul_same (P.effect b₁)
      exact (Complex.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg v)).1
    have hsum_re :
        ∑ b ∈ univ.erase b₁,
          (star v ⬝ᵥ ((P.effect b₁ * P.effect b * P.effect b₁) *ᵥ v)).re = 0 := by
      rw [← Complex.re_sum, ← dotProduct_sum, ← sum_mulVec, hsum0, zero_mulVec, dotProduct_zero,
        Complex.zero_re]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hnonneg b)).mp hsum_re b₂
      (Finset.mem_erase.mpr ⟨hne.symm, mem_univ b₂⟩)
    set w : EuclideanSpace ℂ κ := WithLp.toLp 2 ((P.effect b₂ * P.effect b₁) *ᵥ v)
    have hnorm : ‖w‖ ^ 2 = 0 := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_pow, ← EuclideanSpace.star_dotProduct_self_eq_norm_sq]
      simp only [w, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
        conjTranspose_mul, hH b₁, hH b₂, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (P.effect b₂) (P.effect b₂), hIdem b₂, ← Matrix.mul_assoc]
      have hpsd : (P.effect b₁ * P.effect b₂ * P.effect b₁).PosSemidef := by
        simpa only [hH b₁] using (P.posSemidef b₂).conjTranspose_mul_mul_same (P.effect b₁)
      have hnn := Complex.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg v)
      exact Complex.ext (by simp [hzero]) (by simp [hnn.2])
    have hw0 : w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
    exact congrArg WithLp.ofLp hw0
  have h21 : P.effect b₂ * P.effect b₁ = 0 := by
    ext i j
    have hcol := congrFun (hvec (Pi.single j 1)) i
    simpa [mulVec_single, Matrix.mul_apply] using hcol
  have := congrArg Matrix.conjTranspose h21
  simpa [conjTranspose_mul, hH b₁, hH b₂] using this

/-- The sum of effects of a projective POVM over any subset `W` is Hermitian. -/
private theorem sum_projective_conjTranspose (P : POVM B κ) (W : Finset B) :
    (∑ b ∈ W, P.effect b)ᴴ = ∑ b ∈ W, P.effect b := by
  rw [conjTranspose_sum]
  exact Finset.sum_congr rfl fun b _ => (P.posSemidef b).isHermitian.eq

/-- The sum of effects of a projective POVM over any subset `W` is idempotent. -/
private theorem sum_projective_mul_self (P : POVM B κ) (hP : P.toMeasurement.IsProjective)
    (W : Finset B) : (∑ b ∈ W, P.effect b) * (∑ b ∈ W, P.effect b) = ∑ b ∈ W, P.effect b := by
  classical
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single b]
  · exact hP b
  · intro b' _ hne
    exact projective_effect_mul_eq_zero hP hne.symm
  · intro hnot
    exact absurd hb hnot

/-- The sequential POVM obtained by first performing a projective measurement `M` and then
performing `N` on the post-measurement state, with effects `M_b N_{b'} M_b`. -/
private noncomputable def seqPOVM (M N : POVM B κ) (hM : M.toMeasurement.IsProjective) :
    POVM (B × B) κ where
  effect bb' := M.effect bb'.1 * N.effect bb'.2 * M.effect bb'.1
  posSemidef bb' := by
    simpa only [(M.posSemidef bb'.1).isHermitian.eq] using
      (N.posSemidef bb'.2).conjTranspose_mul_mul_same (M.effect bb'.1)
  sum_effect := by
    rw [Fintype.sum_prod_type]
    have hinner (b : B) :
        ∑ b' : B, M.effect b * N.effect b' * M.effect b = M.effect b := by
      have hMid : M.effect b * M.effect b = M.effect b := hM b
      rw [← Finset.sum_mul, ← Finset.mul_sum, N.sum_effect, Matrix.mul_one, hMid]
    simp_rw [hinner, M.sum_effect]

end ProjectivePOVM

/-! ### Core Hilbert-space projection lemma and convexity helper -/

section ProjectionBound

/-- Convexity of `t ↦ (max (t - c) 0) ^ 3` on `ℝ`. -/
private theorem convexOn_max_sub_cube (c : ℝ) :
    ConvexOn ℝ Set.univ (fun t : ℝ => (max (t - c) 0) ^ 3) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have h1 : max (a * x + b * y - c) 0 ≤ a * max (x - c) 0 + b * max (y - c) 0 := by
    refine max_le ?_ (add_nonneg (mul_nonneg ha (le_max_right _ _))
      (mul_nonneg hb (le_max_right _ _)))
    have hxc : x - c ≤ max (x - c) 0 := le_max_left _ _
    have hyc : y - c ≤ max (y - c) 0 := le_max_left _ _
    have hlin : a * x + b * y - c = a * (x - c) + b * (y - c) := by
      calc a * x + b * y - c = a * x + b * y - (a + b) * c := by rw [hab, one_mul]
        _ = a * (x - c) + b * (y - c) := by ring
    rw [hlin]
    exact add_le_add (mul_le_mul_of_nonneg_left hxc ha) (mul_le_mul_of_nonneg_left hyc hb)
  have hpow : (max (a * x + b * y - c) 0) ^ 3 ≤ (a * max (x - c) 0 + b * max (y - c) 0) ^ 3 :=
    pow_le_pow_left₀ (le_max_right _ _) h1 3
  have hconv := (convexOn_pow 3).2 (Set.mem_Ici.mpr (le_max_right (x - c) 0))
    (Set.mem_Ici.mpr (le_max_right (y - c) 0)) ha hb hab
  simpa only [smul_eq_mul] using hpow.trans hconv

/-- **Core Hilbert-space consecutive-projection lower bound**: for a family of orthogonal
projections `proj : I_B → Matrix H H ℂ` (`|I_B| ≥ 2`) and a unit vector `ϕ ∈ ℂ^H`, letting
`qbar = (1 / |I_B|) ∑_y ‖proj_y ϕ‖²`, we have
`(max (qbar - 1 / |I_B|) 0) ^ 3 ≤ (1 / (|I_B| (|I_B| - 1))) ∑_{y ≠ y'} ‖proj_{y'} proj_y ϕ‖²`. -/
private theorem max_sub_cube_le_avg_proj_mul_proj_sq {I_B H : Type*}
    [Fintype I_B] [Nontrivial I_B] [DecidableEq I_B] [Fintype H]
    (proj : I_B → Matrix H H ℂ) (hHerm : ∀ y, (proj y)ᴴ = proj y)
    (hIdem : ∀ y, proj y * proj y = proj y)
    (ϕ : EuclideanSpace ℂ H) (hϕ : ‖ϕ‖ = 1) :
    let m : ℝ := Fintype.card I_B
    let qbar : ℝ := (∑ y : I_B, ‖WithLp.toLp 2 (proj y *ᵥ ϕ.ofLp)‖ ^ 2) / m
    (max (qbar - 1 / m) 0) ^ 3 ≤
      (∑ p : DistinctPair I_B,
        ‖WithLp.toLp 2 ((proj p.snd * proj p.fst) *ᵥ ϕ.ofLp)‖ ^ 2) / (m * (m - 1)) := by
  intro m qbar
  have hm_nat : 2 ≤ Fintype.card I_B := Fintype.one_lt_card
  have hm_ge2 : (2 : ℝ) ≤ m := by
    have : ((2 : ℕ) : ℝ) ≤ (Fintype.card I_B : ℝ) := Nat.cast_le.mpr hm_nat
    simpa [m] using this
  have hm_pos : (0 : ℝ) < m := by linarith
  have hm1_pos : (0 : ℝ) < m - 1 := by linarith
  have hden_pos : 0 < m * (m - 1) := mul_pos hm_pos hm1_pos
  by_cases hq : qbar ≤ 1 / m
  · have hmax : max (qbar - 1 / m) 0 = 0 := max_eq_right (sub_nonpos.mpr hq)
    rw [hmax, zero_pow (by norm_num)]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hden_pos.le
  · push Not at hq
    have hq_pos : 0 < qbar := lt_trans (by positivity) hq
    have hdiff_pos : 0 < qbar - 1 / m := sub_pos.mpr hq
    rw [max_eq_left hdiff_pos.le]
    let v : I_B → EuclideanSpace ℂ H := fun y => WithLp.toLp 2 (proj y *ᵥ ϕ.ofLp)
    let w : DistinctPair I_B → EuclideanSpace ℂ H :=
      fun p => WithLp.toLp 2 ((proj p.snd * proj p.fst) *ᵥ ϕ.ofLp)
    have hsum_q : ∑ y : I_B, ‖v y‖ ^ 2 = m * qbar := by
      simp only [qbar, v]
      field_simp [hm_pos.ne']
    have hinner_self (y : I_B) : inner ℂ ϕ (v y) = ((‖v y‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow, ← EuclideanSpace.star_dotProduct_self_eq_norm_sq,
        EuclideanSpace.inner_eq_star_dotProduct]
      simp only [v, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
        hHerm y, hIdem y]
      rw [dotProduct_comm]
    have hcs_sum : (m * qbar) ^ 2 ≤ ‖∑ y : I_B, v y‖ ^ 2 := by
      have hre : m * qbar = (inner ℂ ϕ (∑ y : I_B, v y)).re := by
        rw [inner_sum]
        simp_rw [hinner_self]
        rw [← Complex.ofReal_sum, Complex.ofReal_re, hsum_q]
      have hle : m * qbar ≤ ‖∑ y : I_B, v y‖ := by
        calc m * qbar = (inner ℂ ϕ (∑ y : I_B, v y)).re := hre
          _ ≤ ‖inner ℂ ϕ (∑ y : I_B, v y)‖ := Complex.re_le_norm _
          _ ≤ ‖ϕ‖ * ‖∑ y : I_B, v y‖ := norm_inner_le_norm _ _
          _ = ‖∑ y : I_B, v y‖ := by rw [hϕ, one_mul]
      exact pow_le_pow_left₀ (mul_nonneg hm_pos.le hq_pos.le) hle 2
    have hexpand : ‖∑ y : I_B, v y‖ ^ 2 =
        (∑ y : I_B, ‖v y‖ ^ 2) + ∑ p : DistinctPair I_B, (inner ℂ (v p.fst) (v p.snd)).re := by
      have hc : ((‖∑ y : I_B, v y‖ ^ 2 : ℝ) : ℂ) =
          ∑ y : I_B, ∑ y' : I_B, inner ℂ (v y) (v y') := by
        have hself : ((‖∑ y : I_B, v y‖ ^ 2 : ℝ) : ℂ) =
            inner ℂ (∑ y : I_B, v y) (∑ y : I_B, v y) := by
          rw [inner_self_eq_norm_sq_to_K]; simp
        rw [hself, sum_inner]
        exact Finset.sum_congr rfl fun y _ => inner_sum _ _ _
      have hre := congrArg Complex.re hc
      simp only [Complex.ofReal_re, Complex.re_sum] at hre
      rw [hre, sum_distinctPair (fun y y' => (inner ℂ (v y) (v y')).re), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.add_sum_erase _ _ (mem_univ y)]
      congr 1
      · rw [inner_self_eq_norm_sq_to_K]
        change ((‖v y‖ : ℂ) ^ 2).re = ‖v y‖ ^ 2
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext y'
        simp [ne_comm]
    have hinner_pair (p : DistinctPair I_B) :
        inner ℂ (v p.fst) (v p.snd) = inner ℂ (w p) (v p.snd) := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, v, w]
      symm
      rw [← mulVec_mulVec, star_mulVec, dotProduct_comm, ← dotProduct_mulVec,
        hHerm p.snd, mulVec_mulVec, hIdem p.snd, dotProduct_comm]
    have hpair_le : m ^ 2 * qbar * (qbar - 1 / m) ≤
        ∑ p : DistinctPair I_B, ‖w p‖ * ‖v p.snd‖ := by
      have h1 : m ^ 2 * qbar * (qbar - 1 / m) = (m * qbar) ^ 2 - m * qbar := by
        field_simp [hm_pos.ne']
      rw [h1]
      have h2 : (m * qbar) ^ 2 - m * qbar ≤
          ∑ p : DistinctPair I_B, (inner ℂ (v p.fst) (v p.snd)).re := by
        linarith [hcs_sum, hexpand, hsum_q]
      refine h2.trans (Finset.sum_le_sum fun p _ => ?_)
      rw [hinner_pair p]
      exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    have hsum_vsnd : ∑ p : DistinctPair I_B, ‖v p.snd‖ ^ 2 = m * (m - 1) * qbar := by
      rw [sum_distinctPair (fun _ y' => ‖v y'‖ ^ 2)]
      have hswap : ∑ y : I_B, ∑ y' ∈ univ.filter (fun y' => y ≠ y'), ‖v y'‖ ^ 2 =
          ∑ y' : I_B, ∑ y ∈ univ.filter (fun y => y ≠ y'), ‖v y'‖ ^ 2 := by
        simp only [Finset.sum_filter]
        exact Finset.sum_comm
      rw [hswap]
      have hcard (y' : I_B) : (univ.filter fun y : I_B => y ≠ y').card = Fintype.card I_B - 1 := by
        have : univ.filter (fun y : I_B => y ≠ y') = univ.erase y' := by
          ext y; simp
        rw [this, Finset.card_erase_of_mem (mem_univ y'), card_univ]
      simp_rw [Finset.sum_const, hcard, nsmul_eq_mul, ← Finset.mul_sum, hsum_q]
      have hcast : ((Fintype.card I_B - 1 : ℕ) : ℝ) = m - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast]
      ring
    have hcs_pairs : (∑ p : DistinctPair I_B, ‖w p‖ * ‖v p.snd‖) ^ 2 ≤
        (∑ p : DistinctPair I_B, ‖w p‖ ^ 2) * (∑ p : DistinctPair I_B, ‖v p.snd‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq univ (fun p => ‖w p‖) (fun p => ‖v p.snd‖)
    have hsq_bound :
        (m ^ 2 * qbar * (qbar - 1 / m)) ^ 2 ≤
          (∑ p : DistinctPair I_B, ‖w p‖ ^ 2) * (m * (m - 1) * qbar) := by
      rw [← hsum_vsnd]
      exact (pow_le_pow_left₀ (by positivity) hpair_le 2).trans hcs_pairs
    have hfrac : (m / (m - 1)) ^ 2 * qbar * (qbar - 1 / m) ^ 2 ≤
        (∑ p : DistinctPair I_B, ‖w p‖ ^ 2) / (m * (m - 1)) := by
      rw [le_div_iff₀ hden_pos]
      have hfactor :
          (m / (m - 1)) ^ 2 * qbar * (qbar - 1 / m) ^ 2 * (m * (m - 1)) * (m * (m - 1) * qbar) =
            (m ^ 2 * qbar * (qbar - 1 / m)) ^ 2 := by
        field_simp [hm_pos.ne', hm1_pos.ne']
      have hpos_fac : 0 < m * (m - 1) * qbar := mul_pos hden_pos hq_pos
      nlinarith [hsq_bound, hfactor]
    have hratio : 1 ≤ (m / (m - 1)) ^ 2 := by
      have : 1 ≤ m / (m - 1) := (one_le_div hm1_pos).mpr (by linarith)
      nlinarith
    have hq_ge_diff : qbar - 1 / m ≤ qbar := by linarith [show (0 : ℝ) < 1 / m by positivity]
    calc
      (qbar - 1 / m) ^ 3 = (qbar - 1 / m) * (qbar - 1 / m) ^ 2 := by ring
      _ ≤ 1 * qbar * (qbar - 1 / m) ^ 2 := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_right hq_ge_diff (sq_nonneg _)
      _ ≤ (m / (m - 1)) ^ 2 * qbar * (qbar - 1 / m) ^ 2 := by
          have := mul_le_mul_of_nonneg_right hratio hq_pos.le
          exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
      _ ≤ (∑ p : DistinctPair I_B, ‖w p‖ ^ 2) / (m * (m - 1)) := hfrac

end ProjectionBound

/-! ### Proposition 1: quantum coupled-game lower bound -/

/-- For a projective strategy `strat` of an `S_proj`-projective uniform game `G`, the sequential
coupled strategy wins `coupledGame G` with probability at least
`(1 / S_proj) * (max (G.quantumWinProb strat - 1 / |I_B|) 0) ^ 3`. -/
private theorem coupledGame_winProb_ge_of_projective {I_A I_B O_A O_B ι κ : Type*}
    [Fintype I_A] [Nonempty I_A] [Fintype I_B] [Nontrivial I_B] [DecidableEq I_B]
    [Fintype O_A] [Fintype O_B] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (G : TwoProverGame I_A I_B O_A O_B) (hQ : G.questions = uniformOfFintype (I_A × I_B))
    {S_proj : ℕ} (hSpos : 0 < S_proj) (hProj : IsProjectiveGame G S_proj)
    (strat : QuantumStrategy I_A I_B O_A O_B ι κ)
    (hAlice : ∀ x, (strat.alice x).toMeasurement.IsProjective)
    (hBob : ∀ y, (strat.bob y).toMeasurement.IsProjective) :
    (1 / (S_proj : ℝ)) * (max (G.quantumWinProb strat - 1 / (Fintype.card I_B : ℝ)) 0) ^ 3 ≤
      (coupledGame G).quantumValue := by
  classical
  let m : ℝ := Fintype.card I_B
  let n : ℝ := Fintype.card I_A
  have hm_nat : 2 ≤ Fintype.card I_B := Fintype.one_lt_card
  have hm_ge2 : (2 : ℝ) ≤ m := by
    have : ((2 : ℕ) : ℝ) ≤ (Fintype.card I_B : ℝ) := Nat.cast_le.mpr hm_nat
    simpa [m] using this
  have hm_pos : 0 < m := by linarith
  have hm1_pos : 0 < m - 1 := by linarith
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hS_pos : (0 : ℝ) < S_proj := Nat.cast_pos.mpr hSpos
  let stratCoup : QuantumStrategy I_A (DistinctPair I_B) O_A (O_B × O_B) ι κ :=
    { state := strat.state
      norm_state := strat.norm_state
      alice := strat.alice
      bob := fun yy' => seqPOVM (strat.bob yy'.fst) (strat.bob yy'.snd) (hBob yy'.fst) }
  suffices hstrat : (1 / (S_proj : ℝ)) * (max (G.quantumWinProb strat - 1 / m) 0) ^ 3 ≤
      (coupledGame G).quantumWinProb stratCoup from
    hstrat.trans ((coupledGame G).quantumWinProb_le_quantumValue stratCoup)
  let ϕ (x : I_A) (a : O_A) : EuclideanSpace ℂ (ι × κ) :=
    WithLp.toLp 2 ((((strat.alice x).effect a) ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ strat.state.ofLp)
  let p (x : I_A) (a : O_A) : ℝ := ‖ϕ x a‖ ^ 2
  have hp_nonneg (x : I_A) (a : O_A) : 0 ≤ p x a := sq_nonneg _
  have hsum_p (x : I_A) : ∑ a : O_A, p x a = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_one]
    have hterm (a : O_A) : ((p x a : ℝ) : ℂ) =
        star strat.state.ofLp ⬝ᵥ
          ((((strat.alice x).effect a) ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ strat.state.ofLp) := by
      have hAid : (strat.alice x).effect a * (strat.alice x).effect a = (strat.alice x).effect a :=
        hAlice x a
      simp only [p, ϕ, Complex.ofReal_pow, ← EuclideanSpace.star_dotProduct_self_eq_norm_sq,
        star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
        conjTranspose_kronecker, conjTranspose_one, ((strat.alice x).posSemidef a).isHermitian.eq,
        ← mul_kronecker_mul, Matrix.one_mul, hAid]
    simp_rw [hterm, ← dotProduct_sum, ← sum_mulVec]
    have hA : ∑ a : O_A, (strat.alice x).effect a ⊗ₖ (1 : Matrix κ κ ℂ) = 1 := by
      have : ∑ a : O_A, (strat.alice x).effect a ⊗ₖ (1 : Matrix κ κ ℂ) =
          (∑ a : O_A, (strat.alice x).effect a) ⊗ₖ (1 : Matrix κ κ ℂ) := by
        ext ⟨i, k⟩ ⟨j, l⟩; simp [Matrix.sum_apply, Finset.sum_mul]
      rw [this, (strat.alice x).sum_effect, one_kronecker_one]
    rw [hA, one_mulVec, EuclideanSpace.star_dotProduct_self_eq_norm_sq, strat.norm_state]
    simp
  let W (x : I_A) (y : I_B) (a : O_A) : Finset O_B :=
    univ.filter fun b => G.accepts x y a b
  let proj (x : I_A) (a : O_A) (y : I_B) : Matrix (ι × κ) (ι × κ) ℂ :=
    (1 : Matrix ι ι ℂ) ⊗ₖ (∑ b ∈ W x y a, (strat.bob y).effect b)
  have hproj_herm (x : I_A) (a : O_A) (y : I_B) : (proj x a y)ᴴ = proj x a y := by
    simp only [proj, conjTranspose_kronecker, conjTranspose_one, sum_projective_conjTranspose]
  have hproj_idem (x : I_A) (a : O_A) (y : I_B) : proj x a y * proj x a y = proj x a y := by
    simp only [proj, ← mul_kronecker_mul, Matrix.mul_one, sum_projective_mul_self _ (hBob y)]
  have hG_branch (x : I_A) (a : O_A) (y : I_B) :
      (∑ b : O_B, if G.accepts x y a b then strat.prob x y a b else 0) =
        ‖WithLp.toLp 2 (proj x a y *ᵥ (ϕ x a).ofLp)‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow, ← EuclideanSpace.star_dotProduct_self_eq_norm_sq,
      ← Finset.sum_filter, Complex.ofReal_sum]
    have hL : ∑ b ∈ W x y a, ((strat.prob x y a b : ℝ) : ℂ) =
        star strat.state.ofLp ⬝ᵥ
          ((((strat.alice x).effect a) ⊗ₖ (∑ b ∈ W x y a, (strat.bob y).effect b)) *ᵥ
            strat.state.ofLp) := by
      simp_rw [show ∀ b, ((strat.prob x y a b : ℝ) : ℂ) =
          star strat.state.ofLp ⬝ᵥ
            (((strat.alice x).effect a ⊗ₖ (strat.bob y).effect b) *ᵥ strat.state.ofLp) from
        fun b => ((strat.alice x).kronecker (strat.bob y)).ofReal_prob strat.state (a, b)]
      rw [← dotProduct_sum, ← sum_mulVec]
      congr 2
      ext ⟨i, k⟩ ⟨j, l⟩
      simp [Matrix.sum_apply, Finset.mul_sum]
    rw [hL]
    have hAid : (strat.alice x).effect a * (strat.alice x).effect a = (strat.alice x).effect a :=
      hAlice x a
    simp only [ϕ, proj, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
    rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, conjTranspose_kronecker,
      ((strat.alice x).posSemidef a).isHermitian.eq, sum_projective_conjTranspose,
      ← mul_kronecker_mul, hAid, sum_projective_mul_self _ (hBob y)]
  have hCoup_branch (x : I_A) (a : O_A) (yy' : DistinctPair I_B) :
      (∑ bb' : O_B × O_B,
        if (coupledGame G).accepts x yy' a bb' then stratCoup.prob x yy' a bb' else 0) =
        ∑ b ∈ W x yy'.fst a,
          ‖WithLp.toLp 2 (proj x a yy'.snd *ᵥ
            (((1 : Matrix ι ι ℂ) ⊗ₖ (strat.bob yy'.fst).effect b) *ᵥ (ϕ x a).ofLp))‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    have hite : ∀ b : O_B,
        (∑ b' : O_B, if (coupledGame G).accepts x yy' a (b, b')
          then stratCoup.prob x yy' a (b, b') else 0) =
        if G.accepts x yy'.fst a b then
          ∑ b' ∈ W x yy'.snd a, stratCoup.prob x yy' a (b, b') else 0 := by
      intro b
      by_cases hb : G.accepts x yy'.fst a b
      · simp only [hb, ↓reduceIte, W, Finset.sum_filter]
        refine Finset.sum_congr rfl fun b' _ => ?_
        by_cases hb' : G.accepts x yy'.snd a b' <;>
          simp [coupledGame_accepts, hb, hb']
      · simp only [hb, ↓reduceIte]
        refine Finset.sum_eq_zero fun b' _ => ?_
        simp [coupledGame_accepts, hb]
    simp_rw [hite, ← Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow, ← EuclideanSpace.star_dotProduct_self_eq_norm_sq, Complex.ofReal_sum]
    have hL : ∑ b' ∈ W x yy'.snd a, ((stratCoup.prob x yy' a (b, b') : ℝ) : ℂ) =
        star strat.state.ofLp ⬝ᵥ
          ((((strat.alice x).effect a) ⊗ₖ
            ((strat.bob yy'.fst).effect b * (∑ b' ∈ W x yy'.snd a, (strat.bob yy'.snd).effect b') *
              (strat.bob yy'.fst).effect b)) *ᵥ strat.state.ofLp) := by
      simp_rw [show ∀ b', ((stratCoup.prob x yy' a (b, b') : ℝ) : ℂ) =
          star strat.state.ofLp ⬝ᵥ
            (((strat.alice x).effect a ⊗ₖ
              ((strat.bob yy'.fst).effect b * (strat.bob yy'.snd).effect b' *
                (strat.bob yy'.fst).effect b)) *ᵥ strat.state.ofLp) from
        fun b' => ((stratCoup.alice x).kronecker (stratCoup.bob yy')).ofReal_prob
          stratCoup.state (a, (b, b'))]
      rw [← dotProduct_sum, ← sum_mulVec]
      congr 2
      rw [Finset.mul_sum, Finset.sum_mul]
      ext ⟨i, k⟩ ⟨j, l⟩
      simp [Matrix.sum_apply, Finset.mul_sum]
    rw [hL]
    have hAid : (strat.alice x).effect a * (strat.alice x).effect a = (strat.alice x).effect a :=
      hAlice x a
    simp only [ϕ, proj, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
    rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      ← mul_kronecker_mul, Matrix.one_mul,
      conjTranspose_kronecker, ((strat.alice x).posSemidef a).isHermitian.eq,
      conjTranspose_mul, ((strat.bob yy'.fst).posSemidef b).isHermitian.eq,
      sum_projective_conjTranspose, ← mul_kronecker_mul, hAid]
    have hmid :
        (strat.bob yy'.fst).effect b * (∑ b' ∈ W x yy'.snd a, (strat.bob yy'.snd).effect b') *
            ((∑ b' ∈ W x yy'.snd a, (strat.bob yy'.snd).effect b') *
              (strat.bob yy'.fst).effect b) =
          (strat.bob yy'.fst).effect b * (∑ b' ∈ W x yy'.snd a, (strat.bob yy'.snd).effect b') *
            (strat.bob yy'.fst).effect b := by
      rw [Matrix.mul_assoc,
        ← Matrix.mul_assoc (∑ b' ∈ W x yy'.snd a, (strat.bob yy'.snd).effect b'),
        sum_projective_mul_self _ (hBob yy'.snd), ← Matrix.mul_assoc]
    rw [hmid]
  have hCoup_branch_ge (x : I_A) (a : O_A) (yy' : DistinctPair I_B) :
      (1 / (S_proj : ℝ)) *
        ‖WithLp.toLp 2 ((proj x a yy'.snd * proj x a yy'.fst) *ᵥ (ϕ x a).ofLp)‖ ^ 2 ≤
        ∑ bb' : O_B × O_B,
          if (coupledGame G).accepts x yy' a bb' then stratCoup.prob x yy' a bb' else 0 := by
    rw [hCoup_branch]
    let u (b : O_B) : EuclideanSpace ℂ (ι × κ) :=
      WithLp.toLp 2 (proj x a yy'.snd *ᵥ
        (((1 : Matrix ι ι ℂ) ⊗ₖ (strat.bob yy'.fst).effect b) *ᵥ (ϕ x a).ofLp))
    have hsum_u : WithLp.toLp 2 ((proj x a yy'.snd * proj x a yy'.fst) *ᵥ (ϕ x a).ofLp) =
        ∑ b ∈ W x yy'.fst a, u b := by
      have hkron : proj x a yy'.fst =
          ∑ b ∈ W x yy'.fst a, (1 : Matrix ι ι ℂ) ⊗ₖ (strat.bob yy'.fst).effect b := by
        ext ⟨i, k⟩ ⟨j, l⟩
        simp [proj, Matrix.sum_apply, Finset.mul_sum]
      apply WithLp.ofLp_injective
      ext ⟨i, k⟩
      simp only [u, hkron, Matrix.mul_sum, sum_mulVec, ← mulVec_mulVec, WithLp.ofLp_sum,
        Finset.sum_apply]
    have hcard_le : ((W x yy'.fst a).card : ℝ) ≤ S_proj := by
      exact_mod_cast hProj.card_filter_le x yy'.fst a
    have hcs : ‖∑ b ∈ W x yy'.fst a, u b‖ ^ 2 ≤
        (S_proj : ℝ) * ∑ b ∈ W x yy'.fst a, ‖u b‖ ^ 2 := by
      have hcs1 : (∑ b ∈ W x yy'.fst a, ‖u b‖) ^ 2 ≤
          ((W x yy'.fst a).card : ℝ) * ∑ b ∈ W x yy'.fst a, ‖u b‖ ^ 2 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (W x yy'.fst a) (fun _ => (1 : ℝ)) (fun b => ‖u b‖)
        simpa [Finset.sum_const, nsmul_eq_mul] using h
      calc
        ‖∑ b ∈ W x yy'.fst a, u b‖ ^ 2
          ≤ (∑ b ∈ W x yy'.fst a, ‖u b‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        _ ≤ ((W x yy'.fst a).card : ℝ) * ∑ b ∈ W x yy'.fst a, ‖u b‖ ^ 2 := hcs1
        _ ≤ (S_proj : ℝ) * ∑ b ∈ W x yy'.fst a, ‖u b‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hcard_le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [hsum_u, one_div, inv_mul_le_iff₀ hS_pos]
    exact hcs
  let wt (xa : I_A × O_A) : ℝ := p xa.1 xa.2 / n
  let qbar (xa : I_A × O_A) : ℝ :=
    if p xa.1 xa.2 = 0 then 0
    else (∑ y : I_B, ‖WithLp.toLp 2 (proj xa.1 xa.2 y *ᵥ (ϕ xa.1 xa.2).ofLp)‖ ^ 2) /
      (m * p xa.1 xa.2)
  have hwt_nonneg (xa : I_A × O_A) : 0 ≤ wt xa := div_nonneg (hp_nonneg _ _) hn_pos.le
  have hwt_sum : ∑ xa : I_A × O_A, wt xa = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [wt, ← Finset.sum_div, hsum_p, Finset.sum_const, card_univ, nsmul_eq_mul, mul_one]
    exact div_self hn_pos.ne'
  have hG_eq : G.quantumWinProb strat = ∑ xa : I_A × O_A, wt xa * qbar xa := by
    rw [uniform_quantumWinProb_eq G hQ strat, Fintype.sum_prod_type]
    have hswap1 :
        ∑ x : I_A, ∑ y : I_B, ∑ a : O_A,
            (∑ b : O_B, if G.accepts x y a b then strat.prob x y a b else 0) =
          ∑ x : I_A, ∑ a : O_A, ∑ y : I_B,
            ‖WithLp.toLp 2 (proj x a y *ᵥ (ϕ x a).ofLp)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ => hG_branch x a y
    rw [hswap1, mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hp0 : p x a = 0
    · have hϕ0 : ϕ x a = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hp0)
      have hzero : ∑ y : I_B, ‖WithLp.toLp 2 (proj x a y *ᵥ (ϕ x a).ofLp)‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun y _ => ?_
        simp [hϕ0]
      simp [wt, qbar, hp0, hzero]
    · simp only [wt, qbar, hp0, ↓reduceIte]
      dsimp only [m, n]
      field_simp [hn_pos.ne', hm_pos.ne', hp0]
  have hper_xa (xa : I_A × O_A) :
      wt xa * ((1 / (S_proj : ℝ)) * (max (qbar xa - 1 / m) 0) ^ 3) ≤
        (n * (m * (m - 1)))⁻¹ *
          ∑ yy' : DistinctPair I_B, ∑ bb' : O_B × O_B,
            if (coupledGame G).accepts xa.1 yy' xa.2 bb' then
              stratCoup.prob xa.1 yy' xa.2 bb' else 0 := by
    by_cases hp0 : p xa.1 xa.2 = 0
    · simp only [wt, hp0, zero_div, zero_mul]
      exact mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
          split_ifs
          · exact stratCoup.prob_nonneg _ _ _ _
          · exact le_rfl)
    · have hnorm_pos : 0 < ‖ϕ xa.1 xa.2‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm fun h => hp0 (by simp [p, h]))
      have hp_pos : 0 < p xa.1 xa.2 := by positivity
      let u : EuclideanSpace ℂ (ι × κ) := (‖ϕ xa.1 xa.2‖⁻¹ : ℂ) • ϕ xa.1 xa.2
      have hu_norm : ‖u‖ = 1 := by
        simp [u, norm_smul, hnorm_pos.ne']
      have hscale (M : Matrix (ι × κ) (ι × κ) ℂ) :
          ‖WithLp.toLp 2 (M *ᵥ u.ofLp)‖ ^ 2 =
            ‖WithLp.toLp 2 (M *ᵥ (ϕ xa.1 xa.2).ofLp)‖ ^ 2 / p xa.1 xa.2 := by
        have hv : WithLp.toLp 2 (M *ᵥ u.ofLp) =
            (‖ϕ xa.1 xa.2‖⁻¹ : ℂ) • WithLp.toLp 2 (M *ᵥ (ϕ xa.1 xa.2).ofLp) := by
          apply WithLp.ofLp_injective
          simp [u, Matrix.mulVec_smul]
        rw [hv, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le,
          mul_pow, inv_pow, inv_mul_eq_div]
      have hqbar_eq : qbar xa =
          (∑ y : I_B, ‖WithLp.toLp 2 (proj xa.1 xa.2 y *ᵥ u.ofLp)‖ ^ 2) / m := by
        simp only [qbar, hp0, ↓reduceIte, hscale, ← Finset.sum_div, div_div, mul_comm m]
      have hcore := max_sub_cube_le_avg_proj_mul_proj_sq (proj xa.1 xa.2)
        (hproj_herm xa.1 xa.2) (hproj_idem xa.1 xa.2) u hu_norm
      dsimp only at hcore
      rw [← hqbar_eq] at hcore
      have hsum_scale :
          (∑ yy' : DistinctPair I_B,
            ‖WithLp.toLp 2 ((proj xa.1 xa.2 yy'.snd * proj xa.1 xa.2 yy'.fst) *ᵥ u.ofLp)‖ ^ 2) /
            (m * (m - 1)) =
          (∑ yy' : DistinctPair I_B,
            ‖WithLp.toLp 2
              ((proj xa.1 xa.2 yy'.snd * proj xa.1 xa.2 yy'.fst) *ᵥ (ϕ xa.1 xa.2).ofLp)‖ ^ 2) /
            (m * (m - 1) * p xa.1 xa.2) := by
        simp_rw [hscale, ← Finset.sum_div, div_div]
        ring
      rw [hsum_scale] at hcore
      have hS_step :
          (1 / (S_proj : ℝ)) *
            ∑ yy' : DistinctPair I_B,
              ‖WithLp.toLp 2
                ((proj xa.1 xa.2 yy'.snd * proj xa.1 xa.2 yy'.fst) *ᵥ (ϕ xa.1 xa.2).ofLp)‖ ^ 2 ≤
            ∑ yy' : DistinctPair I_B, ∑ bb' : O_B × O_B,
              if (coupledGame G).accepts xa.1 yy' xa.2 bb' then
                stratCoup.prob xa.1 yy' xa.2 bb' else 0 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun yy' _ => hCoup_branch_ge xa.1 xa.2 yy'
      calc
        wt xa * ((1 / (S_proj : ℝ)) * (max (qbar xa - 1 / m) 0) ^ 3)
          ≤ wt xa * ((1 / (S_proj : ℝ)) *
              ((∑ yy' : DistinctPair I_B,
                ‖WithLp.toLp 2
                  ((proj xa.1 xa.2 yy'.snd * proj xa.1 xa.2 yy'.fst) *ᵥ
                    (ϕ xa.1 xa.2).ofLp)‖ ^ 2) /
                (m * (m - 1) * p xa.1 xa.2))) := by
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hcore (by positivity)) (hwt_nonneg xa)
        _ = (n * (m * (m - 1)))⁻¹ *
              ((1 / (S_proj : ℝ)) *
                ∑ yy' : DistinctPair I_B,
                  ‖WithLp.toLp 2
                    ((proj xa.1 xa.2 yy'.snd * proj xa.1 xa.2 yy'.fst) *ᵥ
                      (ϕ xa.1 xa.2).ofLp)‖ ^ 2) := by
              simp only [wt]
              field_simp [hn_pos.ne', hm_pos.ne', hm1_pos.ne', hp0, hS_pos.ne']
        _ ≤ (n * (m * (m - 1)))⁻¹ *
              ∑ yy' : DistinctPair I_B, ∑ bb' : O_B × O_B,
                if (coupledGame G).accepts xa.1 yy' xa.2 bb' then
                  stratCoup.prob xa.1 yy' xa.2 bb' else 0 :=
              mul_le_mul_of_nonneg_left hS_step (by positivity)
  have hjensen :
      (max (G.quantumWinProb strat - 1 / m) 0) ^ 3 ≤
        ∑ xa : I_A × O_A, wt xa * (max (qbar xa - 1 / m) 0) ^ 3 := by
    rw [hG_eq]
    simpa only [smul_eq_mul] using (convexOn_max_sub_cube (1 / m)).map_sum_le
      (t := univ) (w := wt) (p := qbar) (fun xa _ => hwt_nonneg xa) hwt_sum (fun _ _ => trivial)
  have hCoup_eq : (coupledGame G).quantumWinProb stratCoup =
      ∑ xa : I_A × O_A, (n * (m * (m - 1)))⁻¹ *
        ∑ yy' : DistinctPair I_B, ∑ bb' : O_B × O_B,
          if (coupledGame G).accepts xa.1 yy' xa.2 bb' then
            stratCoup.prob xa.1 yy' xa.2 bb' else 0 := by
    rw [uniform_quantumWinProb_eq (coupledGame G) rfl stratCoup]
    have hcard_dp : (Fintype.card (DistinctPair I_B) : ℝ) = m * (m - 1) := by
      rw [card_distinctPair, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcard_dp, Fintype.sum_prod_type]
    dsimp only [n]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hswap : ∑ yy' : DistinctPair I_B, ∑ a : O_A,
          (∑ bb' : O_B × O_B, if (coupledGame G).accepts x yy' a bb' then
            stratCoup.prob x yy' a bb' else 0) =
        ∑ a : O_A, ∑ yy' : DistinctPair I_B,
          (∑ bb' : O_B × O_B, if (coupledGame G).accepts x yy' a bb' then
            stratCoup.prob x yy' a bb' else 0) := Finset.sum_comm
    rw [hswap, Finset.mul_sum]
  calc
    (1 / (S_proj : ℝ)) * (max (G.quantumWinProb strat - 1 / m) 0) ^ 3
      ≤ (1 / (S_proj : ℝ)) * ∑ xa : I_A × O_A, wt xa * (max (qbar xa - 1 / m) 0) ^ 3 :=
          mul_le_mul_of_nonneg_left hjensen (by positivity)
    _ = ∑ xa : I_A × O_A, wt xa * ((1 / (S_proj : ℝ)) * (max (qbar xa - 1 / m) 0) ^ 3) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun xa _ => by ring
    _ ≤ ∑ xa : I_A × O_A, (n * (m * (m - 1)))⁻¹ *
          ∑ yy' : DistinctPair I_B, ∑ bb' : O_B × O_B,
            if (coupledGame G).accepts xa.1 yy' xa.2 bb' then
              stratCoup.prob xa.1 yy' xa.2 bb' else 0 :=
          Finset.sum_le_sum fun xa _ => hper_xa xa
    _ = (coupledGame G).quantumWinProb stratCoup := hCoup_eq.symm

/-- Sharp version of Proposition 1: for every $S$-projective uniform
two-prover game $G$ ($S > 0$, $|I_A| \ge 1$, $|I_B| \ge 2$),
$$\omega^*(G_{\mathrm{coup}}) \ge \frac{1}{S}\left(\omega^*(G) - \frac{1}{|I_B|}\right)^3.$$
Proved unconditionally under standard Lean axioms via Naimark dilation, sequential projective
measurements, Hilbert-space Cauchy–Schwarz, and Jensen's inequality. -/
theorem coupledGame_quantumValue_ge_sharp {I_A I_B O_A O_B : Type*}
    [Fintype I_A] [Nonempty I_A] [Fintype I_B] [Nontrivial I_B] [DecidableEq I_B]
    [Fintype O_A] [Fintype O_B]
    (G : TwoProverGame I_A I_B O_A O_B) (hQ : G.questions = uniformOfFintype (I_A × I_B))
    {S : ℕ} (hS : 0 < S) (hProj : IsProjectiveGame G S) :
    (1 / (S : ℝ)) * (G.quantumValue - 1 / (Fintype.card I_B : ℝ)) ^ 3 ≤
      (coupledGame G).quantumValue := by
  classical
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hm_pos : (0 : ℝ) < Fintype.card I_B := Nat.cast_pos.mpr Fintype.card_pos
  have hval_nonneg : 0 ≤ (coupledGame G).quantumValue := (coupledGame G).quantumValue_nonneg
  let c : ℝ := 1 / (Fintype.card I_B : ℝ) +
    ((S : ℝ) * (coupledGame G).quantumValue) ^ ((1 : ℝ) / 3)
  have hc_nonneg : 0 ≤ c := by positivity
  have hle : G.quantumValue ≤ c := by
    refine G.quantumValue_le hc_nonneg fun {ι κ} _ _ _ _ strat => ?_
    have hι : Nonempty ι := by
      by_contra h
      rw [not_nonempty_iff] at h
      have hst : strat.state = 0 := Subsingleton.elim _ _
      exact absurd strat.norm_state (by simp [hst])
    have hκ : Nonempty κ := by
      by_contra h
      rw [not_nonempty_iff] at h
      have hst : strat.state = 0 := Subsingleton.elim _ _
      exact absurd strat.norm_state (by simp [hst])
    have hOA : Nonempty O_A := by
      by_contra h
      rw [not_nonempty_iff] at h
      obtain ⟨x₀⟩ := ‹Nonempty I_A›
      obtain ⟨i₀⟩ := hι
      have hsum := congrFun (congrFun (strat.alice x₀).sum_effect i₀) i₀
      simp at hsum
    have hOB : Nonempty O_B := by
      by_contra h
      rw [not_nonempty_iff] at h
      obtain ⟨y₀⟩ := (inferInstance : Nonempty I_B)
      obtain ⟨k₀⟩ := hκ
      have hsum := congrFun (congrFun (strat.bob y₀).sum_effect k₀) k₀
      simp at hsum
    obtain ⟨a₀⟩ := hOA
    obtain ⟨b₀⟩ := hOB
    let dil := strat.dilate a₀ b₀
    have hbd := coupledGame_winProb_ge_of_projective G hQ hS hProj dil
      (strat.isProjective_alice_dilate a₀ b₀) (strat.isProjective_bob_dilate a₀ b₀)
    rw [G.quantumWinProb_dilate strat a₀ b₀] at hbd
    have hcube : (max (G.quantumWinProb strat - 1 / (Fintype.card I_B : ℝ)) 0) ^ 3 ≤
        (S : ℝ) * (coupledGame G).quantumValue := by
      rwa [one_div, inv_mul_le_iff₀ hS_pos] at hbd
    have hrpow : max (G.quantumWinProb strat - 1 / (Fintype.card I_B : ℝ)) 0 ≤
        ((S : ℝ) * (coupledGame G).quantumValue) ^ ((1 : ℝ) / 3) := by
      have h3 : (((max (G.quantumWinProb strat - 1 / (Fintype.card I_B : ℝ)) 0) ^ 3 : ℝ) ^
          ((1 : ℝ) / 3)) = max (G.quantumWinProb strat - 1 / (Fintype.card I_B : ℝ)) 0 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_max_right _ _)]
        norm_num
      rw [← h3]
      exact Real.rpow_le_rpow (pow_nonneg (le_max_right _ _) 3) hcube (by norm_num)
    have hlin := (le_max_left (G.quantumWinProb strat - 1 / (Fintype.card I_B : ℝ)) 0).trans hrpow
    linarith
  by_cases hdiff : G.quantumValue - 1 / (Fintype.card I_B : ℝ) ≤ 0
  · have hneg : (G.quantumValue - 1 / (Fintype.card I_B : ℝ)) ^ 3 ≤ 0 := by
      have hsq : 0 ≤ (G.quantumValue - 1 / (Fintype.card I_B : ℝ)) ^ 2 := sq_nonneg _
      have : (G.quantumValue - 1 / (Fintype.card I_B : ℝ)) ^ 3 =
          (G.quantumValue - 1 / (Fintype.card I_B : ℝ)) *
            (G.quantumValue - 1 / (Fintype.card I_B : ℝ)) ^ 2 := by ring
      rw [this]
      exact mul_nonpos_of_nonpos_of_nonneg hdiff hsq
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg).trans hval_nonneg
  · push Not at hdiff
    have hsub : G.quantumValue - 1 / (Fintype.card I_B : ℝ) ≤
        ((S : ℝ) * (coupledGame G).quantumValue) ^ ((1 : ℝ) / 3) := by
      dsimp only [c] at hle
      linarith
    have hcube : (G.quantumValue - 1 / (Fintype.card I_B : ℝ)) ^ 3 ≤
        (S : ℝ) * (coupledGame G).quantumValue := by
      have hpow := pow_le_pow_left₀ hdiff.le hsub 3
      have hcancel : (((S : ℝ) * (coupledGame G).quantumValue) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) =
          (S : ℝ) * (coupledGame G).quantumValue := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg hS_pos.le hval_nonneg)]
        norm_num
      rwa [hcancel] at hpow
    rw [one_div, inv_mul_le_iff₀ hS_pos]
    exact hcube

/-- **Proposition 1 (`main.tex:192-194`, )**: for any $S$-projective game $G$
on the uniform distribution ($S > 0$, $|I_A| \ge 1$, $|I_B| \ge 2$),
$$\omega^*(G_{\mathrm{coup}}) \ge \frac{1}{64 S}\left(\omega^*(G) - \frac{1}{|I_B|}\right)^3.$$ -/
theorem prop_bound1 {I_A I_B O_A O_B : Type*}
    [Fintype I_A] [Nonempty I_A] [Fintype I_B] [Nontrivial I_B] [DecidableEq I_B]
    [Fintype O_A] [Fintype O_B]
    (G : TwoProverGame I_A I_B O_A O_B) (hQ : G.questions = uniformOfFintype (I_A × I_B))
    {S : ℕ} (hS : 0 < S) (hProj : IsProjectiveGame G S) :
    (1 / (64 * (S : ℝ))) * (G.quantumValue - 1 / (Fintype.card I_B : ℝ)) ^ 3 ≤
      (coupledGame G).quantumValue := by
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hsharp := coupledGame_quantumValue_ge_sharp G hQ hS hProj
  by_cases hdiff : 0 ≤ G.quantumValue - 1 / (Fintype.card I_B : ℝ)
  · have hle : (1 / (64 * (S : ℝ))) ≤ 1 / (S : ℝ) :=
      one_div_le_one_div_of_le hS_pos (by linarith)
    exact (mul_le_mul_of_nonneg_right hle (pow_nonneg hdiff 3)).trans hsharp
  · push Not at hdiff
    have hneg : (G.quantumValue - 1 / (Fintype.card I_B : ℝ)) ^ 3 ≤ 0 := by
      have : (G.quantumValue - 1 / (Fintype.card I_B : ℝ)) ^ 3 =
          (G.quantumValue - 1 / (Fintype.card I_B : ℝ)) *
            (G.quantumValue - 1 / (Fintype.card I_B : ℝ)) ^ 2 := by ring
      rw [this]
      exact mul_nonpos_of_nonpos_of_nonneg hdiff.le (sq_nonneg _)
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg).trans
      (coupledGame G).quantumValue_nonneg

/-- Soundness corollary of Proposition 1 (`main.tex:408`, `main.tex:760`): if an $S$-projective
uniform game satisfies $\omega^*(G_{\mathrm{coup}}) \le \varepsilon$ ($\varepsilon \ge 0$), then
$$\omega^*(G) \le \frac{1}{|I_B|} + (64 S \varepsilon)^{1/3}.$$ -/
theorem quantumValue_le_of_coupled_le {I_A I_B O_A O_B : Type*}
    [Fintype I_A] [Nonempty I_A] [Fintype I_B] [Nontrivial I_B] [DecidableEq I_B]
    [Fintype O_A] [Fintype O_B]
    (G : TwoProverGame I_A I_B O_A O_B) (hQ : G.questions = uniformOfFintype (I_A × I_B))
    {S : ℕ} (hS : 0 < S) (hProj : IsProjectiveGame G S)
    {ε : ℝ} (hε : 0 ≤ ε) (hcoup : (coupledGame G).quantumValue ≤ ε) :
    G.quantumValue ≤ 1 / (Fintype.card I_B : ℝ) + (64 * (S : ℝ) * ε) ^ ((1 : ℝ) / 3) := by
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have h1 := (prop_bound1 G hQ hS hProj).trans hcoup
  have hcube : (G.quantumValue - 1 / (Fintype.card I_B : ℝ)) ^ 3 ≤ 64 * (S : ℝ) * ε := by
    have h64 : (0 : ℝ) < 64 * (S : ℝ) := by positivity
    rw [one_div, inv_mul_le_iff₀ h64] at h1
    linarith
  by_cases hdiff : 0 ≤ G.quantumValue - 1 / (Fintype.card I_B : ℝ)
  · have hrpow : G.quantumValue - 1 / (Fintype.card I_B : ℝ) ≤
        (64 * (S : ℝ) * ε) ^ ((1 : ℝ) / 3) := by
      have hcancel : ((G.quantumValue - 1 / (Fintype.card I_B : ℝ)) ^ 3) ^ ((1 : ℝ) / 3) =
          G.quantumValue - 1 / (Fintype.card I_B : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hdiff]
        norm_num
      rw [← hcancel]
      exact Real.rpow_le_rpow (pow_nonneg hdiff 3) hcube (by norm_num)
    linarith
  · push Not at hdiff
    have : 0 ≤ (64 * (S : ℝ) * ε) ^ ((1 : ℝ) / 3) := by positivity
    linarith

/-! ### Proposition 2: classical coupled-game lower bound -/

/-- Explicit sum formula for the classical winning probability of deterministic strategies on a
uniform game. -/
theorem uniform_winProb_eq {X Y A B : Type*}
    [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (G : TwoProverGame X Y A B) (hQ : G.questions = uniformOfFintype (X × Y))
    [∀ x y a b, Decidable (G.accepts x y a b)] (ha : X → A) (hb : Y → B) :
    G.winProb ha hb =
      ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))⁻¹ *
        ∑ x : X, ∑ y : Y, if G.accepts x y (ha x) (hb y) then (1 : ℝ) else 0 := by
  classical
  rw [TwoProverGame.winProb, hQ]
  have houter :
      ((uniformOfFintype (X × Y)).toOuterMeasure
        {q : X × Y | G.accepts q.1 q.2 (ha q.1) (hb q.2)}).toReal =
      ∑ q : X × Y, if G.accepts q.1 q.2 (ha q.1) (hb q.2) then
        ((uniformOfFintype (X × Y)) q).toReal else 0 := by
    rw [PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum (fun q _ => by
      rw [Set.indicator_apply]
      split_ifs
      · exact PMF.apply_ne_top _ _
      · exact ENNReal.zero_ne_top)]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Set.indicator_apply]
    by_cases hq : G.accepts q.1 q.2 (ha q.1) (hb q.2) <;> simp [hq]
  rw [houter, Fintype.sum_prod_type]
  have hu (x : X) (y : Y) :
      ((uniformOfFintype (X × Y)) (x, y)).toReal =
        ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))⁻¹ := by
    rw [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Fintype.card_prod, Nat.cast_mul]
  simp_rw [hu, mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> ring

/-- **Proposition 2 (`main.tex:206-243`, )**: for any two-prover game $G$ with
questions asked uniformly at random and $|I_B| = 2$ (in particular $I_B = \{0, 1\}$), the classical
winning probabilities satisfy
$$2 \omega(G) - 1 \le \omega(G_{\mathrm{coup}}).$$ -/
theorem prop_bound {I_A I_B O_A O_B : Type*}
    [Fintype I_A] [Nonempty I_A] [Fintype I_B] [Nontrivial I_B] [DecidableEq I_B]
    [Finite O_A] [Finite O_B]
    (G : TwoProverGame I_A I_B O_A O_B) (hQ : G.questions = uniformOfFintype (I_A × I_B))
    (hcardB : Fintype.card I_B = 2) :
    2 * G.value - 1 ≤ (coupledGame G).value := by
  classical
  by_cases hOA : Nonempty O_A
  · by_cases hOB : Nonempty O_B
    · obtain ⟨ha, hb, hopt⟩ := G.exists_winProb_eq_value
      obtain ⟨y₀, y₁, hne⟩ := exists_pair_ne I_B
      have hunivB : (univ : Finset I_B) = {y₀, y₁} :=
        (Finset.eq_of_subset_of_card_le (Finset.subset_univ {y₀, y₁})
          (by rw [Finset.card_pair hne, Finset.card_univ, hcardB])).symm
      have hcard_dp : Fintype.card (DistinctPair I_B) = 2 := by
        rw [card_distinctPair, hcardB]
      let hbCoup : DistinctPair I_B → O_B × O_B := fun yy' => (hb yy'.fst, hb yy'.snd)
      have hle_coup : (coupledGame G).winProb ha hbCoup ≤ (coupledGame G).value :=
        (coupledGame G).winProb_le_value ha hbCoup
      let v (x : I_A) : ℝ := if G.accepts x y₀ (ha x) (hb y₀) then 1 else 0
      let w (x : I_A) : ℝ := if G.accepts x y₁ (ha x) (hb y₁) then 1 else 0
      have hn_pos : (0 : ℝ) < Fintype.card I_A := Nat.cast_pos.mpr Fintype.card_pos
      have hG_val : G.value =
          ((Fintype.card I_A : ℝ) * 2)⁻¹ * ∑ x : I_A, (v x + w x) := by
        rw [← hopt, uniform_winProb_eq G hQ ha hb, hcardB, Nat.cast_ofNat]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hunivB, Finset.sum_pair hne]
      have hCoup_val : (coupledGame G).winProb ha hbCoup =
          ((Fintype.card I_A : ℝ))⁻¹ * ∑ x : I_A, v x * w x := by
        rw [uniform_winProb_eq (coupledGame G) rfl ha hbCoup, hcard_dp, Nat.cast_ofNat]
        have hsum_dp (x : I_A) :
            (∑ p : DistinctPair I_B,
              if (coupledGame G).accepts x p (ha x) (hbCoup p) then (1 : ℝ) else 0) =
              2 * (v x * w x) := by
          have hne_p : (⟨y₀, y₁, hne⟩ : DistinctPair I_B) ≠ ⟨y₁, y₀, hne.symm⟩ := by
            intro heq; exact hne (congrArg DistinctPair.fst heq)
          have hp01 : (univ : Finset (DistinctPair I_B)) =
              {⟨y₀, y₁, hne⟩, ⟨y₁, y₀, hne.symm⟩} :=
            (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
              (by rw [Finset.card_pair hne_p, Finset.card_univ, hcard_dp])).symm
          rw [hp01, Finset.sum_pair hne_p]
          simp only [coupledGame_accepts, hbCoup, v, w]
          by_cases h0 : G.accepts x y₀ (ha x) (hb y₀) <;>
            by_cases h1 : G.accepts x y₁ (ha x) (hb y₁) <;>
            simp [h0, h1]
          ring
        simp_rw [hsum_dp, ← Finset.mul_sum]
        field_simp [hn_pos.ne']
      have hpt (x : I_A) : v x + w x - 1 ≤ v x * w x := by
        have h1 : 0 ≤ (1 - v x) * (1 - w x) := by
          simp only [v, w]
          split_ifs <;> norm_num
        linarith
      have hsum_ineq :
          ∑ x : I_A, (v x + w x) - (Fintype.card I_A : ℝ) ≤ ∑ x : I_A, v x * w x := by
        have := Finset.sum_le_sum fun x (_ : x ∈ univ) => hpt x
        simp only [Finset.sum_sub_distrib, Finset.sum_const, card_univ, nsmul_eq_mul,
          mul_one] at this
        exact this
      have h2w : 2 * G.value - 1 ≤ (coupledGame G).winProb ha hbCoup := by
        rw [hG_val, hCoup_val]
        have h1 : 2 * (((Fintype.card I_A : ℝ) * 2)⁻¹ * ∑ x : I_A, (v x + w x)) - 1 =
            ((Fintype.card I_A : ℝ))⁻¹ * (∑ x : I_A, (v x + w x) - (Fintype.card I_A : ℝ)) := by
          field_simp [hn_pos.ne']
        rw [h1]
        exact mul_le_mul_of_nonneg_left hsum_ineq (by positivity)
      exact h2w.trans hle_coup
    · rw [not_nonempty_iff] at hOB
      have hv0 : G.value = 0 := by
        simp only [TwoProverGame.value]
        have : IsEmpty (I_B → O_B) := by
          obtain ⟨y₀⟩ := (inferInstance : Nonempty I_B)
          exact ⟨fun f => isEmptyElim (f y₀)⟩
        simp
      have hc0 : (coupledGame G).value = 0 := by
        simp only [TwoProverGame.value]
        have : IsEmpty (DistinctPair I_B → O_B × O_B) := by
          obtain ⟨p₀⟩ := (inferInstance : Nonempty (DistinctPair I_B))
          exact ⟨fun f => isEmptyElim (f p₀).1⟩
        simp
      rw [hv0, hc0]; norm_num
  · rw [not_nonempty_iff] at hOA
    have hv0 : G.value = 0 := by
      simp only [TwoProverGame.value]
      have : IsEmpty (I_A → O_A) := by
        obtain ⟨x₀⟩ := ‹Nonempty I_A›
        exact ⟨fun f => isEmptyElim (f x₀)⟩
      simp
    have hc0 : (coupledGame G).value = 0 := by
      simp only [TwoProverGame.value]
      have : IsEmpty (I_A → O_A) := by
        obtain ⟨x₀⟩ := ‹Nonempty I_A›
        exact ⟨fun f => isEmptyElim (f x₀)⟩
      simp
    rw [hv0, hc0]; norm_num

/-- Specialization of Proposition 2 to `I_B = Bool` ($\{0, 1\}$). -/
theorem prop_bound_bool {I_A O_A O_B : Type*}
    [Fintype I_A] [Nonempty I_A] [Finite O_A] [Finite O_B]
    (G : TwoProverGame I_A Bool O_A O_B) (hQ : G.questions = uniformOfFintype (I_A × Bool)) :
    2 * G.value - 1 ≤ (coupledGame G).value :=
  prop_bound G hQ Fintype.card_bool

end Papers.arxiv_2304_09784
