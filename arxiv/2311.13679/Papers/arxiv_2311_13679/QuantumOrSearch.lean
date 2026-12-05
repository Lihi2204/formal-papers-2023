module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Slote, "Parity vs. AC0 with simple
   quantum preprocessing", arXiv:2311.13679, https://arxiv.org/abs/2311.13679. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.UnknownSearch
public import Papers.arxiv_2311_13679.QuantumQueryComposition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Amplified Quantum `OR` / `AND` Search and Subroutine Uniformization

Amplified 1-sided quantum `OR` and `AND` query algorithms built on `Cslib.Quantum.orStage` and
`Cslib.Quantum.twice`, literal remapping (`liftLitAlg`), query-budget padding (`padQueriesAlg`),
and uniform workspace/initial-state bundling (`exists_uniform_subroutines`) for coherent oracle
composition.
-/

public section

namespace Papers.arxiv_2311_13679

open Finset Cslib Cslib.BitString Cslib.Quantum Cslib.QueryComplexity
open scoped BigOperators

/-! ### Amplified 1-sided `OR` search -/

/-- Workspace type of `k`-fold repeated `orStage s` via `Cslib.Quantum.twice`. -/
@[expose] def iterOrWork (s : ℕ) : ℕ → Type
  | 0 => Unit × Fin (orRange s)
  | k + 1 => iterOrWork s k × QueryBasis s (iterOrWork s k)

instance instFintypeIterOrWork (s : ℕ) (k : ℕ) : Fintype (iterOrWork s k) := by
  induction k with
  | zero => exact inferInstanceAs (Fintype (Unit × Fin (orRange s)))
  | succ k ih => exact inferInstanceAs (Fintype (iterOrWork s k × QueryBasis s (iterOrWork s k)))

instance instDecidableEqIterOrWork (s : ℕ) (k : ℕ) : DecidableEq (iterOrWork s k) := by
  induction k with
  | zero => exact inferInstanceAs (DecidableEq (Unit × Fin (orRange s)))
  | succ k ih =>
    exact inferInstanceAs (DecidableEq (iterOrWork s k × QueryBasis s (iterOrWork s k)))

/-- `2^k`-copy amplified `OR_s` algorithm obtained by iterating `Cslib.Quantum.twice` on
`Cslib.Quantum.orStage s`, making `2^k * orRange s` queries. -/
noncomputable def iterOrAlg (s : ℕ) :
    ∀ k, ℕ → State s (iterOrWork s k) →ₗᵢ[ℂ] State s (iterOrWork s k)
  | 0 => orStage s
  | k + 1 => twice (2 ^ k * orRange s) (iterOrAlg s k)

/-- Initial state of `iterOrAlg s k`. -/
noncomputable def iterOrInit (s : ℕ) : ∀ k, State s (iterOrWork s k)
  | 0 => randomGroverInit s (orRange s)
  | k + 1 => twiceInit (iterOrInit s k)

/-- Accepting outcomes of `iterOrAlg s k`. -/
def iterOrAccept (s : ℕ) : (k : ℕ) → Finset (Fin s × Bool × iterOrWork s k)
  | 0 => univ.filter fun x => x.2.1 = true
  | k + 1 =>
    (univ : Finset (Fin s × Bool × iterOrWork s k × QueryBasis s (iterOrWork s k))).filter fun x =>
      (x.1, x.2.1, x.2.2.1) ∈ iterOrAccept s k ∨ QueryBasis.equiv x.2.2.2 ∈ iterOrAccept s k

theorem norm_iterOrInit {s : ℕ} (hs : 0 < s) : ∀ k, ‖iterOrInit s k‖ = 1
  | 0 => norm_randomGroverInit hs (Nat.mul_pos (by decide) (Nat.succ_pos _))
  | k + 1 => norm_twiceInit (norm_iterOrInit hs k)

/-- Exact 1-sided error specification of `iterOrAlg s k`: accepts all-false with probability `0`,
and accepts any weight-`≥ 1` input with probability at least `1 - (9 / 16) ^ (2 ^ k)`. -/
theorem iterOrAlg_spec {s : ℕ} (hs : 0 < s) (k : ℕ) (z : Fin s → Bool) :
    |measureProb (run (iterOrAlg s k) (iterOrInit s k) z (2 ^ k * orRange s)) (iterOrAccept s k) -
      bitVal ℝ (decide (∃ i, z i = true))| ≤ (9 / 16 : ℝ) ^ (2 ^ k) := by
  have hprob : ∀ r,
      measureProb (run (iterOrAlg s r) (iterOrInit s r) z (2 ^ r * orRange s))
          (iterOrAccept s r) =
        (1 : ℝ) - ((1 : ℝ) - measureProb (run (orStage s) (randomGroverInit s (orRange s)) z
          (orRange s)) (univ.filter fun x => x.2.1 = true)) ^ (2 ^ r) := by
    intro r
    induction r with
    | zero =>
      simp only [pow_zero, one_mul, pow_one, iterOrAlg, iterOrInit, iterOrAccept, sub_sub_cancel]
      rfl
    | succ r ih =>
      have hpow : 2 ^ (r + 1) * orRange s = 2 ^ r * orRange s + 2 ^ r * orRange s := by ring
      have htwice := measureProb_run_twice (T := 2 ^ r * orRange s) (U := iterOrAlg s r)
        (norm_iterOrInit hs r) z (iterOrAccept s r)
      have hstep : measureProb (run (iterOrAlg s (r + 1)) (iterOrInit s (r + 1)) z
            (2 ^ (r + 1) * orRange s)) (iterOrAccept s (r + 1)) =
          1 - (1 - measureProb (run (iterOrAlg s r) (iterOrInit s r) z (2 ^ r * orRange s))
            (iterOrAccept s r)) ^ 2 := by
        rw [hpow, iterOrAlg, iterOrInit]
        rw [← htwice]
        congr 1
      rw [hstep, ih]
      set a₀ := measureProb (run (orStage s) (randomGroverInit s (orRange s)) z (orRange s))
        (univ.filter fun x => x.2.1 = true)
      rw [show (1 - (1 - (1 - a₀) ^ (2 ^ r))) ^ 2 = (1 - a₀) ^ (2 ^ r * 2) by
        rw [sub_sub_cancel, pow_mul]]
      rw [pow_succ]
  rw [hprob k]
  set a := measureProb (run (orStage s) (randomGroverInit s (orRange s)) z (orRange s))
    (univ.filter fun x => x.2.1 = true)
  have ha0 : 0 ≤ a := measureProb_nonneg _ _
  have horPos : 0 < orRange s := Nat.mul_pos (by decide) (Nat.succ_pos _)
  have ha1 : a ≤ 1 := by
    have h := measureProb_le_measureProb_univ
      (run (orStage s) (randomGroverInit s (orRange s)) z (orRange s))
      (univ.filter fun x => x.2.1 = true)
    rwa [measureProb_univ, norm_run, norm_randomGroverInit hs horPos, one_pow] at h
  have ha_eq : a = ∑ i with z i = true,
      regProb (run (randomGrover s (orRange s)) (randomGroverInit s (orRange s)) z
        (orRange s - 1)) i := measureProb_run_orStage hs z
  by_cases hz : ∃ i, z i = true
  · have h7 : 7 / 16 ≤ a := by
      rw [ha_eq]
      refine (by norm_num : (7 / 16 : ℝ) ≤ 1 / 2 - 1 / (4 * 4)).trans ?_
      refine le_sum_regProb_run_randomGrover hs (m := orRange s) (by norm_num) ?_ z hz
      have h' : (s : ℝ) ≤ ((Nat.sqrt s + 1 : ℕ) : ℝ) ^ 2 := by
        exact_mod_cast (Nat.lt_succ_sqrt' s).le
      calc
        (4 : ℝ) ^ 2 * s ≤ 4 ^ 2 * ((Nat.sqrt s + 1 : ℕ) : ℝ) ^ 2 := by gcongr
        _ = (orRange s : ℝ) ^ 2 := by simp only [orRange, Nat.cast_mul, Nat.cast_ofNat]; ring
    simp only [hz, decide_true, bitVal_true]
    have hpow_le : (1 - a) ^ (2 ^ k) ≤ (9 / 16 : ℝ) ^ (2 ^ k) :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    rw [show (1 : ℝ) - (1 - a) ^ 2 ^ k - 1 = -((1 - a) ^ 2 ^ k) by ring, abs_neg,
      abs_of_nonneg (pow_nonneg (by linarith) _)]
    exact hpow_le
  · have ha_zero : a = 0 := by
      rw [ha_eq]
      exact sum_eq_zero fun i hi => absurd ⟨i, (mem_filter.mp hi).2⟩ hz
    simp only [hz, decide_false, bitVal_false, ha_zero, sub_zero, one_pow, sub_self, abs_zero]
    positivity

/-! ### Literal remapping (`litEmbed`, `liftLitAlg`) and literal `OR` / `AND` -/

/-- Embed `State s W` into `State N (Fin s × W)` via a literal list `lits : Fin s → Fin N × Bool`
by mapping `|j, b, w⟩ ↦ |(lits j).1, b, (j, w)⟩`. -/
noncomputable def litEmbed {N s : ℕ} {W : Type*} [Fintype W] (lits : Fin s → Fin N × Bool) :
    State s W →ₗᵢ[ℂ] State N (Fin s × W) where
  toFun ψ := WithLp.toLp 2 fun (i, b, j, w) => if i = (lits j).1 then ψ.ofLp (j, b, w) else 0
  map_add' ψ φ := by
    ext ⟨i, b, j, w⟩
    simp only [PiLp.add_apply]
    split_ifs <;> simp
  map_smul' c ψ := by
    ext ⟨i, b, j, w⟩
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp
  norm_map' ψ := by
    have hsq : ‖(WithLp.toLp 2 fun (i, b, j, w) =>
        if i = (lits j).1 then ψ.ofLp (j, b, w) else 0 : State N (Fin s × W))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      rw [sum_comm]
      conv_lhs =>
        arg 2; ext b
        rw [sum_comm]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_comm]
      rw [sum_eq_single (lits j).1]
      · simp
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (mem_univ _) h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Lift an isometry `U : State s W →ₗᵢ[ℂ] State s W` to `State N (Fin s × W)` along `litEmbed`:
acts as `U` on the image `{ i = (lits j).1 }` and as the identity on its orthogonal complement. -/
noncomputable def liftLitIso {N s : ℕ} {W : Type*} [Fintype W] (lits : Fin s → Fin N × Bool)
    (U : State s W →ₗᵢ[ℂ] State s W) : State N (Fin s × W) →ₗᵢ[ℂ] State N (Fin s × W) where
  toFun ψ := WithLp.toLp 2 fun (i, b, j, w) =>
    if i = (lits j).1 then
      (U (WithLp.toLp 2 fun (j', b', w') => ψ.ofLp ((lits j').1, b', j', w'))).ofLp (j, b, w)
    else ψ.ofLp (i, b, j, w)
  map_add' ψ φ := by
    ext ⟨i, b, j, w⟩
    simp only [PiLp.add_apply]
    split_ifs with h
    · have hsum : (WithLp.toLp 2 fun x : Fin s × Bool × W =>
          ψ.ofLp ((lits x.1).1, x.2.1, x.1, x.2.2) + φ.ofLp ((lits x.1).1, x.2.1, x.1, x.2.2)) =
          (WithLp.toLp 2 fun x => ψ.ofLp ((lits x.1).1, x.2.1, x.1, x.2.2)) +
          (WithLp.toLp 2 fun x => φ.ofLp ((lits x.1).1, x.2.1, x.1, x.2.2)) := rfl
      rw [hsum, map_add, PiLp.add_apply]
    · rfl
  map_smul' c ψ := by
    ext ⟨i, b, j, w⟩
    simp only [PiLp.smul_apply, RingHom.id_apply]
    split_ifs with h
    · have hsmul : (WithLp.toLp 2 fun x : Fin s × Bool × W =>
          c • ψ.ofLp ((lits x.1).1, x.2.1, x.1, x.2.2)) =
          c • (WithLp.toLp 2 fun x => ψ.ofLp ((lits x.1).1, x.2.1, x.1, x.2.2)) := rfl
      rw [hsmul, map_smul, PiLp.smul_apply]
    · rfl
  norm_map' ψ := by
    have hsplit (f : Fin N × Bool × Fin s × W → ℝ) :
        ∑ p : Fin N × Bool × Fin s × W, f p =
          (∑ q : Fin s × Bool × W, f ((lits q.1).1, q.2.1, q.1, q.2.2)) +
          ∑ p ∈ univ.filter (fun p : Fin N × Bool × Fin s × W => p.1 ≠ (lits p.2.2.1).1), f p := by
      rw [← sum_filter_add_sum_filter_not univ
        (fun p : Fin N × Bool × Fin s × W => p.1 = (lits p.2.2.1).1)]
      congr 1
      refine sum_nbij' (fun p => (p.2.2.1, p.2.1, p.2.2.2))
        (fun q => ((lits q.1).1, q.2.1, q.1, q.2.2))
        (fun _ _ => mem_univ _)
        (fun q _ => mem_filter.mpr ⟨mem_univ _, rfl⟩)
        (fun p hp => by
          rcases p with ⟨i, b, j, w⟩
          have h : i = (lits j).1 := (mem_filter.mp hp).2
          subst h; rfl)
        (fun _ _ => rfl)
        (fun p hp => by
          rcases p with ⟨i, b, j, w⟩
          have h : i = (lits j).1 := (mem_filter.mp hp).2
          subst h; rfl)
    have hsq : ‖(WithLp.toLp 2 fun (i, b, j, w) =>
        if i = (lits j).1 then
          (U (WithLp.toLp 2 fun (j', b', w') => ψ.ofLp ((lits j').1, b', j', w'))).ofLp (j, b, w)
        else ψ.ofLp (i, b, j, w) : State N (Fin s × W))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, hsplit, hsplit]
      congr 1
      · simp only [↓reduceIte]
        have hU := congrArg (· ^ 2)
          (U.norm_map (WithLp.toLp 2 fun (j', b', w') => ψ.ofLp ((lits j').1, b', j', w')))
        simpa only [EuclideanSpace.norm_sq_eq] using hU
      · refine sum_congr rfl fun ⟨i, b, j, w⟩ hp => ?_
        have hne : i ≠ (lits j).1 := (mem_filter.mp hp).2
        simp [hne]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Phase correction for negated literals: multiplies `|i, b, (j, w)⟩` by `-1` when
`b = true ∧ (lits j).2 = true`. -/
noncomputable def litPhase {N s : ℕ} {W : Type*} [Fintype W] (lits : Fin s → Fin N × Bool) :
    State N (Fin s × W) →ₗᵢ[ℂ] State N (Fin s × W) where
  toFun ψ := WithLp.toLp 2 fun (i, b, j, w) =>
    (if b && (lits j).2 then (-1 : ℂ) else 1) * ψ.ofLp (i, b, j, w)
  map_add' ψ φ := by ext ⟨i, b, j, w⟩; simp [mul_add]
  map_smul' c ψ := by
    ext ⟨i, b, j, w⟩
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  norm_map' ψ := by
    have hsq : ‖(WithLp.toLp 2 fun (i, b, j, w) =>
        (if b && (lits j).2 then (-1 : ℂ) else 1) * ψ.ofLp (i, b, j, w) :
          State N (Fin s × W))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine sum_congr rfl fun ⟨i, b, j, w⟩ _ => ?_
      rw [norm_mul]; split_ifs <;> simp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Lift a query algorithm `U` on `s` virtual literal bits to `State N (Fin s × W)` querying `x`
with literal mapping `lits : Fin s → Fin N × Bool` (`(wire, negated)`). -/
noncomputable def liftLitAlg {N s : ℕ} {W : Type*} [Fintype W] (lits : Fin s → Fin N × Bool)
    (U : ℕ → State s W →ₗᵢ[ℂ] State s W) : ℕ → State N (Fin s × W) →ₗᵢ[ℂ] State N (Fin s × W) :=
  fun t =>
    if t = 0 then liftLitIso lits (U 0)
    else (liftLitIso lits (U t)).comp (litPhase lits)

theorem run_liftLitAlg {N s : ℕ} {W : Type*} [Fintype W] (lits : Fin s → Fin N × Bool)
    (U : ℕ → State s W →ₗᵢ[ℂ] State s W) (ψ₀ : State s W) (x : Fin N → Bool) (t : ℕ) :
    run (liftLitAlg lits U) (litEmbed lits ψ₀) x t =
      litEmbed lits (run U ψ₀ (fun j => x (lits j).1 ^^ (lits j).2) t) := by
  have hlift_emb (L : State s W →ₗᵢ[ℂ] State s W) (φ : State s W) :
      liftLitIso lits L (litEmbed lits φ) = litEmbed lits (L φ) := by
    ext ⟨i, b, j, w⟩
    change (if i = (lits j).1 then
        (L (WithLp.toLp 2 fun (j', b', w') =>
          if (lits j').1 = (lits j').1 then φ.ofLp (j', b', w') else 0)).ofLp (j, b, w)
      else (if i = (lits j).1 then φ.ofLp (j, b, w) else 0)) =
      if i = (lits j).1 then (L φ).ofLp (j, b, w) else 0
    split_ifs with h
    · exact congrArg (fun ξ => (L ξ).ofLp (j, b, w)) (by ext ⟨j', b', w'⟩; simp)
    · rfl
  induction t with
  | zero =>
    simp only [run, liftLitAlg, ↓reduceIte, hlift_emb]
  | succ t ih =>
    rw [run, run, ih, liftLitAlg, ite_eq_right (Nat.succ_ne_zero t)]
    change liftLitIso lits (U (t + 1)) (litPhase lits (phaseOracle x
      (litEmbed lits (run U ψ₀ (fun j => x (lits j).1 ^^ (lits j).2) t)))) = _
    have hpo : litPhase lits (phaseOracle x (litEmbed lits
          (run U ψ₀ (fun j => x (lits j).1 ^^ (lits j).2) t))) =
        litEmbed lits (phaseOracle (fun j => x (lits j).1 ^^ (lits j).2)
          (run U ψ₀ (fun j => x (lits j).1 ^^ (lits j).2) t)) := by
      ext ⟨i, b, j, w⟩
      change (if b && (lits j).2 then (-1 : ℂ) else 1) *
          ((if b && x i then (-1 : ℂ) else 1) *
            (if i = (lits j).1 then
              (run U ψ₀ (fun j => x (lits j).1 ^^ (lits j).2) t).ofLp (j, b, w) else 0)) =
        if i = (lits j).1 then
          (if b && (x (lits j).1 ^^ (lits j).2) then (-1 : ℂ) else 1) *
            (run U ψ₀ (fun j => x (lits j).1 ^^ (lits j).2) t).ofLp (j, b, w)
        else 0
      by_cases hi : i = (lits j).1
      · subst hi
        cases b <;> cases x (lits j).1 <;> cases (lits j).2 <;> simp
      · simp [hi]
    rw [hpo, hlift_emb]

theorem measureProb_litEmbed {N s : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (lits : Fin s → Fin N × Bool) (ψ : State s W) (S : Finset (Fin s × Bool × W)) :
    measureProb (litEmbed lits ψ)
        (univ.filter fun (i, b, j, w) => i = (lits j).1 ∧ (j, b, w) ∈ S) =
      measureProb ψ S := by
  rw [measureProb, measureProb]
  refine sum_nbij' (fun p => (p.2.2.1, p.2.1, p.2.2.2))
    (fun q => ((lits q.1).1, q.2.1, q.1, q.2.2))
    (fun p hp => (mem_filter.mp hp).2.2)
    (fun q hq => mem_filter.mpr ⟨mem_univ _, rfl, hq⟩)
    (fun p hp => by
      rcases p with ⟨i, b, j, w⟩
      have h : i = (lits j).1 := (mem_filter.mp hp).2.1
      subst h; rfl)
    (fun _ _ => rfl)
    (fun p hp => by
      rcases p with ⟨i, b, j, w⟩
      have h : i = (lits j).1 := (mem_filter.mp hp).2.1
      subst h; simp [litEmbed])

/-- Existence of a quantum query algorithm for the disjunction of `s` literals on `x : Fin N → Bool`
(`0 < N`) with query count `if s = 0 then 0 else 2 ^ k * orRange s` and error at most
`(9 / 16) ^ (2 ^ k)`. -/
theorem exists_litOr_alg {N s : ℕ} (hN : 0 < N) (lits : Fin s → Fin N × Bool) (k : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (ψ₀ : State N W)
      (S : Finset (Fin N × Bool × W)),
      ‖ψ₀‖ = 1 ∧
      ∀ x : Fin N → Bool,
        |measureProb (run U ψ₀ x (if s = 0 then 0 else 2 ^ k * orRange s)) S -
          bitVal ℝ (decide (∃ j : Fin s, (x (lits j).1 ^^ (lits j).2) = true))| ≤
          (9 / 16 : ℝ) ^ (2 ^ k) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · refine ⟨Unit, inferInstance, inferInstance, fun _ => LinearIsometry.id,
      ket (⟨0, hN⟩, false, ()), ∅, norm_ket _, fun x => ?_⟩
    simp only [↓reduceIte, run, LinearIsometry.id_apply, measureProb, sum_empty, IsEmpty.exists_iff,
      decide_false, bitVal_false, sub_self, abs_zero]
    positivity
  · refine ⟨Fin s × iterOrWork s k, inferInstance, inferInstance,
      liftLitAlg lits (iterOrAlg s k), litEmbed lits (iterOrInit s k),
      univ.filter fun (i, b, j, w) => i = (lits j).1 ∧ (j, b, w) ∈ iterOrAccept s k,
      by rw [LinearIsometry.norm_map, norm_iterOrInit hs k], fun x => ?_⟩
    rw [ite_eq_right hs.ne', run_liftLitAlg, measureProb_litEmbed]
    exact iterOrAlg_spec hs k (fun j => x (lits j).1 ^^ (lits j).2)

/-- Existence of a quantum query algorithm for the conjunction of `s` literals on
`x : Fin N → Bool` (`0 < N`) with query count `if s = 0 then 0 else 2 ^ k * orRange s` and error
at most `(9 / 16) ^ (2 ^ k)`. -/
theorem exists_litAnd_alg {N s : ℕ} (hN : 0 < N) (lits : Fin s → Fin N × Bool) (k : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (ψ₀ : State N W)
      (S : Finset (Fin N × Bool × W)),
      ‖ψ₀‖ = 1 ∧
      ∀ x : Fin N → Bool,
        |measureProb (run U ψ₀ x (if s = 0 then 0 else 2 ^ k * orRange s)) S -
          bitVal ℝ (decide (∀ j : Fin s, (x (lits j).1 ^^ (lits j).2) = true))| ≤
          (9 / 16 : ℝ) ^ (2 ^ k) := by
  obtain ⟨W, hF, hD, U, ψ₀, S, hψ₀, hspec⟩ :=
    exists_litOr_alg hN (fun j => ((lits j).1, !(lits j).2)) k
  refine ⟨W, hF, hD, U, ψ₀, Sᶜ, hψ₀, fun x => ?_⟩
  have hcompl := measureProb_compl (run U ψ₀ x (if s = 0 then 0 else 2 ^ k * orRange s)) S
  rw [norm_run, hψ₀, one_pow] at hcompl
  rw [hcompl]
  have hdeMorgan : decide (∀ j : Fin s, (x (lits j).1 ^^ (lits j).2) = true) =
      !decide (∃ j : Fin s, (x (lits j).1 ^^ !(lits j).2) = true) := by
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_exists]
    refine forall_congr' fun j => ?_
    cases x (lits j).1 <;> cases (lits j).2 <;> simp
  rw [hdeMorgan]
  have hbv (b : Bool) : bitVal ℝ (!b) = 1 - bitVal ℝ b := by cases b <;> norm_num [bitVal]
  rw [hbv, show 1 - measureProb _ S - (1 - bitVal ℝ _) = -(measureProb _ S - bitVal ℝ _) by ring,
    abs_neg]
  exact hspec x

/-! ### Query-budget padding and uniform subroutine bundling -/

/-- Basis swap exchanging the control bit `b` with a flag bit `c` in `W × Bool`. -/
def swapCtrlFlag {N : ℕ} {W : Type*} : Equiv.Perm (Fin N × Bool × W × Bool) where
  toFun := fun (i, b, w, c) => (i, c, w, b)
  invFun := fun (i, b, w, c) => (i, c, w, b)
  left_inv := fun ⟨_, _, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _, _⟩ => rfl

/-- Pad a `T`-query algorithm to any larger query budget `T' ≥ T` without changing its final
measurement probabilities, by parking via control bit `c = false`. -/
noncomputable def padQueriesAlg {N : ℕ} {W : Type*} [Fintype W] (T : ℕ)
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) :
    ℕ → State N (W × Bool) →ₗᵢ[ℂ] State N (W × Bool) := fun t =>
  if t < T then controlled fun _ => U t
  else if t = T then (permute swapCtrlFlag).toLinearIsometry.comp (controlled fun _ => U T)
  else LinearIsometry.id

/-- Initial state for `padQueriesAlg`: `ψ₀` in the `c = false` slice and `0` in `c = true`. -/
noncomputable def padQueriesInit {N : ℕ} {W : Type*} (ψ₀ : State N W) : State N (W × Bool) :=
  WithLp.toLp 2 fun (i, b, w, c) => if c then 0 else ψ₀.ofLp (i, b, w)

theorem norm_padQueriesInit {N : ℕ} {W : Type*} [Fintype W] {ψ₀ : State N W} (hψ₀ : ‖ψ₀‖ = 1) :
    ‖padQueriesInit ψ₀‖ = 1 := by
  have hsq : ‖padQueriesInit ψ₀‖ ^ 2 = 1 := by
    rw [norm_sq_eq_sum_slice, Fintype.sum_bool]
    have ht : slice true (padQueriesInit ψ₀) = 0 := by ext ⟨i, b, w⟩; simp [padQueriesInit]
    have hf : slice false (padQueriesInit ψ₀) = ψ₀ := by ext ⟨i, b, w⟩; simp [padQueriesInit]
    rw [ht, hf, norm_zero, zero_pow two_ne_zero, zero_add, hψ₀, one_pow]
  nlinarith [norm_nonneg (padQueriesInit ψ₀)]

theorem measureProb_run_padQueriesAlg {N : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    {T T' : ℕ} (hTT' : T ≤ T') (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (ψ₀ : State N W)
    (x : Fin N → Bool) (S : Finset (Fin N × Bool × W)) :
    measureProb (run (padQueriesAlg T U) (padQueriesInit ψ₀) x T')
        (univ.filter fun (i, b, w, c) => b = false ∧ (i, c, w) ∈ S) =
      measureProb (run U ψ₀ x T) S := by
  have hAtT : run (padQueriesAlg T U) (padQueriesInit ψ₀) x T =
      permute swapCtrlFlag
        (run (fun s => controlled fun _ : Bool => U s) (padQueriesInit ψ₀) x T) := by
    cases T with
    | zero => simp [run, padQueriesAlg]
    | succ T =>
      rw [run, run, run_congr (U' := fun s => controlled fun _ => U s)
        (fun s _ => by simp [padQueriesAlg, show s < T + 1 by omega])]
      simp [padQueriesAlg]
  have hAtT_val (i : Fin N) (b : Bool) (w : W) (c : Bool) :
      (run (padQueriesAlg T U) (padQueriesInit ψ₀) x T).ofLp (i, b, w, c) =
        if b = false then (run U ψ₀ x T).ofLp (i, c, w) else 0 := by
    rw [hAtT, permute_apply]
    have hinv : swapCtrlFlag.symm (i, b, w, c) = (i, c, w, b) := rfl
    rw [hinv]
    have hsl := congrArg (fun ξ => ξ.ofLp (i, c, w))
      (slice_run (fun (_ : Bool) s => U s) (padQueriesInit ψ₀) x b T)
    rw [← slice_apply b, hsl]
    cases b with
    | false =>
      have hf : slice false (padQueriesInit ψ₀) = ψ₀ := by ext ⟨_, _, _⟩; simp [padQueriesInit]
      simp [hf]
    | true =>
      have ht : slice true (padQueriesInit ψ₀) = 0 := by ext ⟨_, _, _⟩; simp [padQueriesInit]
      have hz : run U 0 x T = 0 := by simpa using run_smul U 0 0 x T
      simp [ht, hz]
  have hstay : run (padQueriesAlg T U) (padQueriesInit ψ₀) x T' =
      run (padQueriesAlg T U) (padQueriesInit ψ₀) x T := by
    induction T', hTT' using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [run, ih, padQueriesAlg, ite_eq_right (by omega), ite_eq_right (by omega),
        LinearIsometry.id_apply]
      exact phaseOracle_eq_self fun i wc => by simpa using hAtT_val i true wc.1 wc.2
  rw [hstay, measureProb, measureProb]
  refine sum_nbij' (fun p => (p.1, p.2.2.2, p.2.2.1))
    (fun q => (q.1, false, q.2.2, q.2.1))
    (fun p hp => (mem_filter.mp hp).2.2)
    (fun q hq => mem_filter.mpr ⟨mem_univ _, rfl, hq⟩)
    (fun p hp => by
      rcases p with ⟨i, b, w, c⟩
      have hb : b = false := (mem_filter.mp hp).2.1
      subst hb; rfl)
    (fun _ _ => rfl)
    (fun p hp => by
      rcases p with ⟨i, b, w, c⟩
      have hb : b = false := (mem_filter.mp hp).2.1
      subst hb; simp [hAtT_val])

/-- Uniformize a finite family of algorithms `(W j, T j, U j, ψ₀ j, S j)` with `T j ≤ T_max` onto
a single shared workspace `W_uni`, single query count `T_max`, and single fixed unit initial state
`φ₀` (`0 < N`). -/
theorem exists_uniform_subroutines {N M : ℕ} (hN : 0 < N) (T_max : ℕ)
    (y : (Fin N → Bool) → Fin M → Bool) (η : ℝ)
    (hsub : ∀ j : Fin M, ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (T : ℕ)
      (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (ψ₀ : State N W)
      (S : Finset (Fin N × Bool × W)),
      T ≤ T_max ∧ ‖ψ₀‖ = 1 ∧
      ∀ x : Fin N → Bool, |measureProb (run U ψ₀ x T) S - bitVal ℝ (y x j)| ≤ η) :
    ∃ (W_uni : Type) (_ : Fintype W_uni) (_ : DecidableEq W_uni)
      (φ₀ : State N W_uni)
      (V : Fin M → ℕ → State N W_uni →ₗᵢ[ℂ] State N W_uni)
      (S_uni : Fin M → Finset (Fin N × Bool × W_uni)),
      ‖φ₀‖ = 1 ∧
      ∀ (j : Fin M) (x : Fin N → Bool),
        |measureProb (run (V j) φ₀ x T_max) (S_uni j) - bitVal ℝ (y x j)| ≤ η := by
  choose W hF hD T U ψ₀ S hT hψ₀ hspec using hsub
  let _ : ∀ j, Fintype (W j) := hF
  let _ : ∀ j, DecidableEq (W j) := hD
  let W_uni := Option (Σ j : Fin M, W j × Bool)
  let φ₀ : State N W_uni := ket (⟨0, hN⟩, false, (none : W_uni))
  have hφ₀ : ‖φ₀‖ = 1 := norm_ket _
  let emb (j : Fin M) : State N (W j × Bool) →ₗᵢ[ℂ] State N W_uni :=
    { toFun := fun ψ => WithLp.toLp 2 fun (i, b, w) => match w with
        | some ⟨j', wb⟩ => if h : j' = j then ψ.ofLp (i, b, h ▸ wb) else 0
        | none => 0
      map_add' := fun ψ φ => by
        ext ⟨i, b, w⟩
        simp only [PiLp.add_apply]
        cases w with
        | none => simp
        | some s =>
          rcases s with ⟨j', wb⟩
          dsimp only
          split_ifs <;> simp
      map_smul' := fun c ψ => by
        ext ⟨i, b, w⟩
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        cases w with
        | none => simp
        | some s =>
          rcases s with ⟨j', wb⟩
          dsimp only
          split_ifs <;> simp
      norm_map' := fun ψ => by
        have hsq : ‖(WithLp.toLp 2 fun (i, b, w) => match w with
            | some ⟨j', wb⟩ => if h : j' = j then ψ.ofLp (i, b, h ▸ wb) else 0
            | none => 0 : State N W_uni)‖ ^ 2 = ‖ψ‖ ^ 2 := by
          simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, W_uni, Fintype.sum_option,
            norm_zero, zero_pow two_ne_zero, zero_add, Fintype.sum_sigma]
          refine sum_congr rfl fun i _ => sum_congr rfl fun b _ => ?_
          rw [sum_eq_single j]
          · simp
          · intro j' _ hj'; refine sum_eq_zero fun wb _ => by simp [hj']
          · intro h; exact absurd (mem_univ _) h
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  let lift (j : Fin M) (L : State N (W j × Bool) →ₗᵢ[ℂ] State N (W j × Bool)) :
      State N W_uni →ₗᵢ[ℂ] State N W_uni :=
    { toFun := fun ψ => WithLp.toLp 2 fun (i, b, w) => match w with
        | some ⟨j', wb⟩ =>
          if h : j' = j then
            (L (WithLp.toLp 2 fun (i', b', wb') => ψ.ofLp (i', b', some ⟨j, wb'⟩))).ofLp
              (i, b, h ▸ wb)
          else ψ.ofLp (i, b, some ⟨j', wb⟩)
        | none => ψ.ofLp (i, b, none)
      map_add' := fun ψ φ => by
        ext ⟨i, b, w⟩
        simp only [PiLp.add_apply]
        cases w with
        | none => rfl
        | some s =>
          rcases s with ⟨j', wb⟩
          dsimp only
          split_ifs with h
          · have hsum : (WithLp.toLp 2 fun x : Fin N × Bool × W j × Bool =>
                ψ.ofLp (x.1, x.2.1, some ⟨j, x.2.2⟩) + φ.ofLp (x.1, x.2.1, some ⟨j, x.2.2⟩)) =
                (WithLp.toLp 2 fun x => ψ.ofLp (x.1, x.2.1, some ⟨j, x.2.2⟩)) +
                (WithLp.toLp 2 fun x => φ.ofLp (x.1, x.2.1, some ⟨j, x.2.2⟩)) := rfl
            rw [hsum, map_add, PiLp.add_apply]
          · rfl
      map_smul' := fun c ψ => by
        ext ⟨i, b, w⟩
        simp only [PiLp.smul_apply, RingHom.id_apply]
        cases w with
        | none => rfl
        | some s =>
          rcases s with ⟨j', wb⟩
          dsimp only
          split_ifs with h
          · have hsmul : (WithLp.toLp 2 fun x : Fin N × Bool × W j × Bool =>
                c • ψ.ofLp (x.1, x.2.1, some ⟨j, x.2.2⟩)) =
                c • (WithLp.toLp 2 fun x => ψ.ofLp (x.1, x.2.1, some ⟨j, x.2.2⟩)) := rfl
            rw [hsmul, map_smul, PiLp.smul_apply]
          · rfl
      norm_map' := fun ψ => by
        have hsq : ‖(WithLp.toLp 2 fun (i, b, w) => match w with
            | some ⟨j', wb⟩ =>
              if h : j' = j then
                (L (WithLp.toLp 2 fun (i', b', wb') => ψ.ofLp (i', b', some ⟨j, wb'⟩))).ofLp
                  (i, b, h ▸ wb)
              else ψ.ofLp (i, b, some ⟨j', wb⟩)
            | none => ψ.ofLp (i, b, none) : State N W_uni)‖ ^ 2 = ‖ψ‖ ^ 2 := by
          simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, W_uni, Fintype.sum_option,
            Fintype.sum_sigma, sum_add_distrib]
          congr 1
          have hswap3 (F : Fin N → Bool → Fin M → ℝ) :
              ∑ i, ∑ b, ∑ j', F i b j' = ∑ j', ∑ i, ∑ b, F i b j' := by
            rw [sum_comm]
            conv_lhs =>
              arg 2; ext b
              rw [sum_comm]
            rw [sum_comm]
            refine sum_congr rfl fun j' _ => sum_comm
          rw [hswap3, hswap3]
          refine sum_congr rfl fun j' _ => ?_
          by_cases hj' : j' = j
          · subst hj'
            simp only [↓reduceDIte]
            have hL := congrArg (· ^ 2)
              (L.norm_map (WithLp.toLp 2 fun (i', b', wb') => ψ.ofLp (i', b', some ⟨j', wb'⟩)))
            simpa only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type] using hL
          · simp [hj']
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  have hlift_emb (j : Fin M) (L : State N (W j × Bool) →ₗᵢ[ℂ] State N (W j × Bool))
      (ξ : State N (W j × Bool)) : lift j L (emb j ξ) = emb j (L ξ) := by
    ext ⟨i, b, w⟩
    cases w with
    | none => rfl
    | some s =>
      rcases s with ⟨j', wb⟩
      change (if h : j' = j then
          (L (WithLp.toLp 2 fun (i', b', wb') =>
            if h' : j = j then ξ.ofLp (i', b', h' ▸ wb') else 0)).ofLp (i, b, h ▸ wb)
        else (if h : j' = j then ξ.ofLp (i, b, h ▸ wb) else 0)) =
        if h : j' = j then (L ξ).ofLp (i, b, h ▸ wb) else 0
      by_cases h : j' = j <;> simp [h]
  have hrun_lift (j : Fin M) (A : ℕ → State N (W j × Bool) →ₗᵢ[ℂ] State N (W j × Bool))
      (ξ : State N (W j × Bool)) (x : Fin N → Bool) (t : ℕ) :
      run (fun s => lift j (A s)) (emb j ξ) x t = emb j (run A ξ x t) := by
    induction t with
    | zero => exact hlift_emb j (A 0) ξ
    | succ t ih =>
      rw [run, run, ih]
      have hpo : phaseOracle x (emb j (run A ξ x t)) = emb j (phaseOracle x (run A ξ x t)) := by
        ext ⟨i, b, w⟩
        cases w with
        | none => simp [emb]
        | some s =>
          rcases s with ⟨j', wb⟩
          change (if b && x i then (-1 : ℂ) else 1) *
              (if h : j' = j then (run A ξ x t).ofLp (i, b, h ▸ wb) else 0) =
            if h : j' = j then
              (if b && x i then (-1 : ℂ) else 1) * (run A ξ x t).ofLp (i, b, h ▸ wb) else 0
          split_ifs <;> simp
      rw [hpo, hlift_emb]
  let V (j : Fin M) : ℕ → State N W_uni →ₗᵢ[ℂ] State N W_uni :=
    rebaseAlg φ₀ (emb j (padQueriesInit (ψ₀ j))) hφ₀
      (by rw [LinearIsometry.norm_map, norm_padQueriesInit (hψ₀ j)])
      (fun s => lift j (padQueriesAlg (T j) (U j) s))
  let S_uni (j : Fin M) : Finset (Fin N × Bool × W_uni) :=
    univ.filter fun (i, b, w) =>
      (match w with
      | some ⟨j', wb⟩ =>
        if h : j' = j then decide (b = false ∧ (i, (h ▸ wb).2, (h ▸ wb).1) ∈ S j) else false
      | none => false) = true
  refine ⟨W_uni, inferInstance, inferInstance, φ₀, V, S_uni, hφ₀, fun j x => ?_⟩
  have hrun : run (V j) φ₀ x T_max = emb j (run (padQueriesAlg (T j) (U j))
      (padQueriesInit (ψ₀ j)) x T_max) := by
    rw [run_rebaseAlg, hrun_lift]
  rw [hrun]
  have hmeas : measureProb (emb j (run (padQueriesAlg (T j) (U j)) (padQueriesInit (ψ₀ j)) x T_max))
        (S_uni j) =
      measureProb (run (padQueriesAlg (T j) (U j)) (padQueriesInit (ψ₀ j)) x T_max)
        (univ.filter fun (i, b, w, c) => b = false ∧ (i, c, w) ∈ S j) := by
    rw [measureProb, measureProb]
    have hWne : Nonempty (W j × Bool) := by
      by_contra hE
      have h0 : ‖ψ₀ j‖ = 0 := by
        have hsq : ‖ψ₀ j‖ ^ 2 = 0 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine sum_eq_zero fun ⟨_, _, w⟩ _ => (hE ⟨(w, false)⟩).elim
        nlinarith [norm_nonneg (ψ₀ j)]
      linarith [hψ₀ j]
    let dflt : W j × Bool := Classical.choice hWne
    refine sum_nbij' (fun p => match p.2.2 with
        | some ⟨j', wb⟩ => if h : j' = j then (p.1, p.2.1, h ▸ wb) else (p.1, p.2.1, dflt)
        | none => (p.1, p.2.1, dflt))
      (fun q => (q.1, q.2.1, some ⟨j, q.2.2⟩))
      (fun p hp => by
        rcases p with ⟨i, b, w⟩
        cases w with
        | none => simp [S_uni] at hp
        | some s =>
          rcases s with ⟨j', wb⟩
          have h := (mem_filter.mp hp).2
          dsimp only at h ⊢
          by_cases hj : j' = j
          · subst hj
            simp only [↓reduceDIte, decide_eq_true_eq] at h
            exact mem_filter.mpr ⟨mem_univ _, by simpa using h⟩
          · simp [hj] at h)
      (fun q hq => by
        rcases q with ⟨i, b, wb⟩
        exact mem_filter.mpr ⟨mem_univ _, by simp [(mem_filter.mp hq).2]⟩)
      (fun p hp => by
        rcases p with ⟨i, b, w⟩
        cases w with
        | none => simp [S_uni] at hp
        | some s =>
          rcases s with ⟨j', wb⟩
          have h := (mem_filter.mp hp).2
          dsimp only at h ⊢
          by_cases hj : j' = j
          · subst hj; simp
          · simp [hj] at h)
      (fun _ _ => by simp)
      (fun p hp => by
        rcases p with ⟨i, b, w⟩
        cases w with
        | none => simp [S_uni] at hp
        | some s =>
          rcases s with ⟨j', wb⟩
          have h := (mem_filter.mp hp).2
          dsimp only at h ⊢
          by_cases hj : j' = j
          · subst hj; simp [emb]
          · simp [hj] at h)
  rw [hmeas, measureProb_run_padQueriesAlg (hT j)]
  exact hspec j x

end Papers.arxiv_2311_13679
