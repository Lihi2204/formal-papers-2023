module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nai-Hui Chia, Ching-Yi Lai, Han-Hsuan Lin,
   "Efficient learning of $t$-doped stabilizer states with single-copy measurements",
   arXiv:2308.07014, https://arxiv.org/abs/2308.07014, DOI:
   https://doi.org/10.22331/q-2024-02-12-1250. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07014.StabilizerSampler
public import Papers.arxiv_2308_07014.F2LinearAlgebra

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm 1 Definition and Complexity Bounds (`arXiv:2308.07014`)

This module defines the adaptive single-copy Clifford-measurement algorithm **Algorithm 1**
(`learnStabilizerAlgo`, `main.tex:599-626`), its explicit generator-basis
output structure (`StabilizerGeneratorOutput`), reusable `PMF`/`SingleCopyAlgo` iteration and
supermartingale lemmas, and exact sample and time complexity bounds (`O(n^2 2^t + n^2 / ε^2)`
copies and `O(n^4 2^t + n^4 / ε^2)` total time). The failure-probability proof and **Theorem 8**
(`theorem_learn_cs`) appear in `LearnStabilizer.lean`.

## Main definitions

* `Papers.arxiv_2308_07014.signedPauli`: signed Pauli operator `(-1)^σ P`.
* `Papers.arxiv_2308_07014.StabilizerGeneratorOutput`: explicit generator representation of a
  stabilizer group of rank `≤ n`.
* `Papers.arxiv_2308_07014.iterateAlgo`: `K`-step adaptive iteration of a stateful
  `SingleCopyAlgo`.
* `Papers.arxiv_2308_07014.learnStabilizerAlgo`: **Algorithm 1**.

## Main results

* `Papers.arxiv_2308_07014.pmf_replicate_all_event`: exact `m`-copy independent event probability.
* `Papers.arxiv_2308_07014.tsum_iterateAlgo_le_pow_mul`: adaptive supermartingale potential bound.
* `Papers.arxiv_2308_07014.toOuterMeasure_iterateAlgo_compl_le`: adaptive union bound for
  escaping a good invariant.
* `Papers.arxiv_2308_07014.sampleCount_learnStabilizerAlgo_le`: sample complexity bound.
* `Papers.arxiv_2308_07014.timeCost_learnStabilizerAlgo_le`: time complexity bound.
-/

namespace Papers.arxiv_2308_07014

open InformationTheory.Coding Cslib.Quantum
open scoped BigOperators

public section

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide

/-! ### 1. Signed Pauli products and generator output representation -/

/-- Signed Pauli operator `(-1)^σ * P`. -/
def signedPauli {n : ℕ} (σ : ZMod 2) (P : PauliOp (Fin n)) : PauliOp (Fin n) :=
  (if σ = 0 then (1 : PauliOp (Fin n)) else PauliOp.negOne) * P

/-- Unfolding identity for `signedPauli`. -/
theorem signedPauli_eq {n : ℕ} (σ : ZMod 2) (P : PauliOp (Fin n)) :
    signedPauli σ P = (if σ = 0 then (1 : PauliOp (Fin n)) else PauliOp.negOne) * P := by rfl

private lemma commute_negOne_left {n : ℕ} (P : PauliOp (Fin n)) :
    Commute (PauliOp.negOne : PauliOp (Fin n)) P := by
  rw [commute_iff_eq]
  ext q
  · simp [add_comm]
  · simp
  · simp

private lemma negOne_mul_negOne {n : ℕ} :
    (PauliOp.negOne : PauliOp (Fin n)) * PauliOp.negOne = 1 := by
  ext q
  · simp only [PauliOp.phase_mul, PauliOp.phase_negOne, PauliOp.zVec_negOne, Pi.zero_apply,
      PauliOp.xVec_negOne, mul_zero, Finset.sum_const_zero, ZMod.val_zero, Nat.cast_zero,
      add_zero, PauliOp.phase_one]
    decide
  · simp
  · simp

/-- `signedPauli` preserves the binary symplectic vector. -/
theorem signedPauli_symplecticVec {n : ℕ} (σ : ZMod 2) (P : PauliOp (Fin n)) :
    (signedPauli σ P).symplecticVec = P.symplecticVec := by
  dsimp only [signedPauli]
  split_ifs
  · simp
  · simp [PauliOp.symplecticVec_mul]

/-- Multiplication rule for `signedPauli`. -/
theorem signedPauli_mul_signedPauli {n : ℕ} (σ₁ σ₂ : ZMod 2) (P₁ P₂ : PauliOp (Fin n)) :
    signedPauli σ₁ P₁ * signedPauli σ₂ P₂ = signedPauli (σ₁ + σ₂) (P₁ * P₂) := by
  dsimp only [signedPauli]
  rcases zmod2_cases σ₁ with rfl | rfl <;> rcases zmod2_cases σ₂ with rfl | rfl
  · simp
  · simp only [↓reduceIte, one_mul, zero_add, show (1 : ZMod 2) ≠ 0 by decide]
    rw [← mul_assoc, ← (commute_negOne_left P₁).eq, mul_assoc]
  · simp only [show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte, one_mul, add_zero, mul_assoc]
  · simp only [show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte, zmod2_add_self, one_mul]
    calc PauliOp.negOne * P₁ * (PauliOp.negOne * P₂)
        = PauliOp.negOne * (P₁ * PauliOp.negOne) * P₂ := by simp only [mul_assoc]
      _ = PauliOp.negOne * (PauliOp.negOne * P₁) * P₂ := by rw [(commute_negOne_left P₁).eq]
      _ = (PauliOp.negOne * PauliOp.negOne) * (P₁ * P₂) := by simp only [mul_assoc]
      _ = P₁ * P₂ := by rw [negOne_mul_negOne, one_mul]

/-- Squaring a signed Hermitian Pauli yields identity. -/
theorem signedPauli_mul_self {n : ℕ} (σ : ZMod 2) {P : PauliOp (Fin n)} (hP : P * P = 1) :
    signedPauli σ P * signedPauli σ P = 1 := by
  rw [signedPauli_mul_signedPauli, zmod2_add_self, hP]
  simp [signedPauli]

/-- Signed versions of commuting Paulis commute. -/
theorem commute_signedPauli {n : ℕ} (σ₁ σ₂ : ZMod 2) {P₁ P₂ : PauliOp (Fin n)}
    (hc : Commute P₁ P₂) : Commute (signedPauli σ₁ P₁) (signedPauli σ₂ P₂) := by
  rw [commute_iff_eq, signedPauli_mul_signedPauli, signedPauli_mul_signedPauli, add_comm, hc.eq]

/-- Two Hermitian Paulis with the same symplectic vector differ by a sign `±1`. -/
theorem exists_sign_eq_of_symplecticVec_eq {n : ℕ} {P Q : PauliOp (Fin n)}
    (hP : P * P = 1) (hQ : Q * Q = 1) (hs : P.symplecticVec = Q.symplecticVec) :
    ∃ σ : ZMod 2, P = signedPauli σ Q := by
  have hx : P.xVec = Q.xVec := funext fun q ↦
    (by simpa [PauliOp.symplecticVec_apply] using congrFun hs q :
      P.xVec q = Q.xVec q ∧ P.zVec q = Q.zVec q).1
  have hz : P.zVec = Q.zVec := funext fun q ↦
    (by simpa [PauliOp.symplecticVec_apply] using congrFun hs q :
      P.xVec q = Q.xVec q ∧ P.zVec q = Q.zVec q).2
  have hPph := congrArg PauliOp.phase hP
  have hQph := congrArg PauliOp.phase hQ
  simp only [PauliOp.phase_mul, PauliOp.phase_one, hx, hz] at hPph hQph
  have h2eq : P.phase + P.phase = Q.phase + Q.phase := by
    have hdiff := congrArg (fun x ↦ x - (2 : ZMod 4) *
      (∑ i : Fin n, ((Q.zVec i * Q.xVec i).val : ZMod 4))) (hPph.trans hQph.symm)
    simpa [add_sub_cancel_right] using hdiff
  have hcases : P.phase = Q.phase ∨ P.phase = 2 + Q.phase := by
    generalize P.phase = a at h2eq
    generalize Q.phase = b at h2eq
    revert a b h2eq; decide
  rcases hcases with h0 | h2
  · refine ⟨0, ?_⟩
    simp only [signedPauli, ↓reduceIte, one_mul]
    ext q <;> simp [h0, hx, hz]
  · refine ⟨1, ?_⟩
    simp only [signedPauli, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte]
    ext q
    · simp [h2]
    · simp [hx]
    · simp [hz]

/-- Products of signed generator products combine signs and binary exponent vectors linearly. -/
theorem pauliProd_signedPauli_eq {n k s : ℕ} (g : Fin k → PauliOp (Fin n))
    (hsq : ∀ i, g i * g i = 1) (hcomm : ∀ i j, Commute (g i) (g j))
    (a : Fin s → Fin k → ZMod 2) (σ : Fin s → ZMod 2) (c : Fin s → ZMod 2) :
    pauliProd (fun j ↦ signedPauli (σ j) (pauliProd g (a j))) c =
      signedPauli (∑ j : Fin s, c j * σ j) (pauliProd g (∑ j : Fin s, c j • a j)) := by
  induction s with
  | zero =>
      have hc : c = 0 := funext fun j ↦ Fin.elim0 j
      rw [hc, pauliProd_zero]
      simp [signedPauli]
  | succ s ih =>
      rw [pauliProd_succ, ih (fun j ↦ a j.succ) (fun j ↦ σ j.succ) (fun j ↦ c j.succ),
        Fin.sum_univ_succ, Fin.sum_univ_succ]
      rcases zmod2_cases (c 0) with h0 | h0
      · simp [h0]
      · simp only [h0, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte, one_mul, one_smul]
        rw [signedPauli_mul_signedPauli, pauliProd_mul g hsq hcomm]

/-- Representation `signedPauli σ (pauliProd g a)` is injective when `g` is independent. -/
theorem signedPauli_pauliProd_injective {n k : ℕ} (g : Fin k → PauliOp (Fin n))
    (hind : LinearIndependent (ZMod 2) (fun i ↦ (g i).symplecticVec))
    {a₁ a₂ : Fin k → ZMod 2} {σ₁ σ₂ : ZMod 2}
    (heq : signedPauli σ₁ (pauliProd g a₁) = signedPauli σ₂ (pauliProd g a₂)) :
    a₁ = a₂ ∧ σ₁ = σ₂ := by
  have hsymp := congrArg PauliOp.symplecticVec heq
  rw [signedPauli_symplecticVec, signedPauli_symplecticVec, pauliProd_symplecticVec,
    pauliProd_symplecticVec] at hsymp
  have ha : a₁ = a₂ := by
    have hsub : ∑ i : Fin k, (a₁ i - a₂ i) • (g i).symplecticVec = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, hsymp, sub_self]
    funext i
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hind (fun i ↦ a₁ i - a₂ i) hsub i)
  subst ha
  have hsign : (if σ₁ = 0 then (1 : PauliOp (Fin n)) else PauliOp.negOne) =
      (if σ₂ = 0 then 1 else PauliOp.negOne) := mul_right_cancel heq
  refine ⟨rfl, ?_⟩
  rcases zmod2_cases σ₁ with rfl | rfl <;> rcases zmod2_cases σ₂ with rfl | rfl
  · rfl
  · exfalso
    simp only [↓reduceIte, show (1 : ZMod 2) ≠ 0 by decide] at hsign
    exact PauliOp.negOne_ne_one hsign.symm
  · exfalso
    simp only [↓reduceIte, show (1 : ZMod 2) ≠ 0 by decide] at hsign
    exact PauliOp.negOne_ne_one hsign
  · rfl

/-- Explicit generator representation of an `n`-qubit stabilizer group of rank `≤ n`, returned by
**Algorithm 1** (`\label{Algorithm:I}`, `main.tex:603`). -/
structure StabilizerGeneratorOutput (n : ℕ) where
  /-- Rank `r ≤ n` of the stabilizer group. -/
  rank : ℕ
  /-- Upper bound `rank ≤ n`. -/
  rank_le : rank ≤ n
  /-- Independent commuting Hermitian Pauli generators. -/
  gens : Fin rank → PauliOp (Fin n)
  /-- Every generator squares to identity. -/
  sq : ∀ i, gens i * gens i = 1
  /-- Generators pairwise commute. -/
  comm : ∀ i j, Commute (gens i) (gens j)
  /-- Symplectic vectors of `gens` are linearly independent over `ZMod 2`. -/
  indep : LinearIndependent (ZMod 2) (fun i ↦ (gens i).symplecticVec)

namespace StabilizerGeneratorOutput

/-- The `StabilizerCode (Fin n)` generated by `out.gens`. -/
def toStabilizerCode {n : ℕ} (out : StabilizerGeneratorOutput n) : StabilizerCode (Fin n) :=
  stabilizerOfGenerators out.gens out.sq out.comm out.indep

/-- Unfolding identity for `toStabilizerCode`. -/
theorem toStabilizerCode_eq {n : ℕ} (out : StabilizerGeneratorOutput n) :
    out.toStabilizerCode = stabilizerOfGenerators out.gens out.sq out.comm out.indep := by rfl

/-- Rank of `out.toStabilizerCode` equals `out.rank`. -/
theorem stabilizerRank_toStabilizerCode {n : ℕ} (out : StabilizerGeneratorOutput n) :
    stabilizerRank out.toStabilizerCode = out.rank :=
  stabilizerRank_stabilizerOfGenerators out.gens out.sq out.comm out.indep

/-- Trivial rank-`0` stabilizer output `{I}`. -/
def trivial (n : ℕ) : StabilizerGeneratorOutput n where
  rank := 0
  rank_le := Nat.zero_le n
  gens := Fin.elim0
  sq := fun i ↦ Fin.elim0 i
  comm := fun i ↦ Fin.elim0 i
  indep := linearIndependent_empty_type

/-- Rank of the trivial output is `0`. -/
@[simp] theorem rank_trivial (n : ℕ) : (trivial n).rank = 0 := by rfl

/-- Every pure state has zero distance to the trivial stabilizer group `{I}`. -/
theorem stateGroupDist_trivial {n : ℕ} {ψ : QubitHilbert (Fin n)} (hψ : ‖ψ‖ = 1) :
    stateGroupDist ψ (trivial n).toStabilizerCode = 0 := by
  have hcode : (trivial n).toStabilizerCode.codeSubspace = ⊤ := by
    rw [eq_top_iff]
    intro φ _
    rw [StabilizerCode.mem_codeSubspace_iff]
    intro P hP
    rcases (mem_stabilizerOfGenerators_iff (trivial n).gens (trivial n).sq (trivial n).comm
      (trivial n).indep P).mp hP with ⟨c, rfl⟩
    have hc : c = 0 := funext fun i ↦ Fin.elim0 i
    rw [hc, pauliProd_zero, PauliOp.toLin_one]
    rfl
  rw [stateGroupDist_eq_sqrt_one_sub_proj hψ]
  let _ : (trivial n).toStabilizerCode.codeSubspace.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  have hproj : (trivial n).toStabilizerCode.codeSubspace.starProjection ψ = ψ :=
    Submodule.starProjection_eq_self_iff.mpr (hcode.symm ▸ Submodule.mem_top)
  rw [hproj, hψ]
  simp

end StabilizerGeneratorOutput

/-! ### 2. `PMF` and `SingleCopyAlgo` iteration and supermartingale lemmas -/

/-- Exact outer-measure formula for `PMF.bind`. -/
theorem pmf_toOuterMeasure_bind {α β : Type*} (p : PMF α) (f : α → PMF β) (E : Set β) :
    (p.bind f).toOuterMeasure E = ∑' a, p a * (f a).toOuterMeasure E := by
  classical
  rw [PMF.toOuterMeasure_apply]
  have hL : (∑' b, E.indicator (p.bind f) b) = ∑' b, ∑' a, p a * E.indicator (f a) b := by
    refine tsum_congr fun b ↦ ?_
    by_cases hb : b ∈ E
    · rw [Set.indicator_of_mem hb, PMF.bind_apply]
      exact tsum_congr fun a ↦ by rw [Set.indicator_of_mem hb]
    · rw [Set.indicator_of_notMem hb]
      symm
      rw [tsum_eq_zero_iff]
      intro a
      rw [Set.indicator_of_notMem hb, mul_zero]
  rw [hL, tsum_comm]
  refine tsum_congr fun a ↦ ?_
  rw [ENNReal.tsum_mul_left, PMF.toOuterMeasure_apply]

/-- Exact outer-measure formula for `PMF.pure`. -/
theorem pmf_toOuterMeasure_pure {α : Type*} (a : α) (E : Set α) :
    (PMF.pure a).toOuterMeasure E = E.indicator (fun _ ↦ (1 : ENNReal)) a := by
  classical
  rw [PMF.toOuterMeasure_apply, tsum_eq_single a]
  · by_cases ha : a ∈ E
    · simp [Set.indicator_of_mem ha]
    · simp [Set.indicator_of_notMem ha]
  · intro b hb
    by_cases hE : b ∈ E
    · simp [Set.indicator_of_mem hE, PMF.pure_apply, hb]
    · simp [Set.indicator_of_notMem hE]

/-- Outer measure of any event under a `PMF` is at most `1`. -/
theorem pmf_toOuterMeasure_le_one {α : Type*} (p : PMF α) (E : Set α) :
    p.toOuterMeasure E ≤ 1 := by
  calc p.toOuterMeasure E ≤ p.toOuterMeasure Set.univ := p.toOuterMeasure.mono (Set.subset_univ E)
    _ = 1 := by rw [PMF.toOuterMeasure_apply, Set.indicator_univ]; exact p.tsum_coe

/-- Finite union bound for a `PMF`. -/
theorem pmf_toOuterMeasure_biUnion_le {α ι : Type*} (p : PMF α) (s : Finset ι)
    (E : ι → Set α) :
    p.toOuterMeasure (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, p.toOuterMeasure (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hunion : (⋃ i ∈ insert a s, E i) = E a ∪ ⋃ i ∈ s, E i := by
        ext x; simp
      rw [hunion, Finset.sum_insert ha]
      exact (MeasureTheory.measure_union_le _ _).trans (add_le_add le_rfl ih)

/-- Markov inequality in `ENNReal` for a `PMF`. -/
theorem pmf_toOuterMeasure_le_tsum_of_indicator {α : Type*} (p : PMF α) (E : Set α)
    (Φ : α → ENNReal) (hΦ : ∀ a ∈ E, 1 ≤ Φ a) :
    p.toOuterMeasure E ≤ ∑' a, p a * Φ a := by
  rw [PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun a ↦ ?_
  by_cases ha : a ∈ E
  · simp only [Set.indicator_of_mem ha]
    simpa using mul_le_mul_right (hΦ a ha) (p a)
  · simp [ha]

/-- Complement of a probability-`1` event has probability `0`. -/
theorem pmf_toOuterMeasure_compl_of_eq_one {α : Type*} (p : PMF α) (E : Set α)
    (h1 : p.toOuterMeasure E = 1) : p.toOuterMeasure Eᶜ = 0 := by
  have hadd : p.toOuterMeasure E + p.toOuterMeasure Eᶜ = 1 := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← tsum_add]
    have hfun : (fun a ↦ E.indicator p a + Eᶜ.indicator p a) = fun a ↦ p a := by
      funext a
      by_cases ha : a ∈ E
      · have hnc : a ∉ Eᶜ := fun h ↦ h ha
        simp [Set.indicator_of_mem ha, Set.indicator_of_notMem hnc]
      · have hc : a ∈ Eᶜ := ha
        simp [Set.indicator_of_notMem ha, Set.indicator_of_mem hc]
    rw [hfun]
    exact p.tsum_coe
  rw [h1] at hadd
  exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (by simpa using hadd)

/-- Any outcome in a probability-`0` event has `PMF` mass `0`. -/
theorem pmf_apply_eq_zero_of_toOuterMeasure_eq_zero {α : Type*} (p : PMF α) {E : Set α}
    (h0 : p.toOuterMeasure E = 0) {a : α} (ha : a ∈ E) : p a = 0 := by
  rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff] at h0
  simpa [ha] using h0 a

/-- Exact probability that `m` independent copies of `A` all satisfy predicate `P`. -/
theorem pmf_replicate_all_event {n : ℕ} {α : Type} (m : ℕ) (A : SingleCopyAlgo n α)
    (ψ : QubitHilbert (Fin n)) (hψ : ‖ψ‖ = 1) (P : α → Prop) :
    ((SingleCopyAlgo.replicate m A).run ψ hψ).toOuterMeasure {y : Fin m → α | ∀ i, P (y i)} =
      ((A.run ψ hψ).toOuterMeasure {a | P a}) ^ m := by
  classical
  induction m with
  | zero =>
      simp only [SingleCopyAlgo.replicate_zero, SingleCopyAlgo.run_done, pmf_toOuterMeasure_pure,
        pow_zero]
      have hmem : (Fin.elim0 : Fin 0 → α) ∈ {y : Fin 0 → α | ∀ i, P (y i)} := fun i ↦ Fin.elim0 i
      exact Set.indicator_of_mem hmem _
  | succ m ih =>
      simp only [SingleCopyAlgo.replicate_succ, SingleCopyAlgo.run_bind, SingleCopyAlgo.run_done,
        pmf_toOuterMeasure_bind, pmf_toOuterMeasure_pure, pow_succ']
      have hinner : ∀ a : α,
          (∑' rest : Fin m → α, (SingleCopyAlgo.replicate m A).run ψ hψ rest *
              ({y : Fin (m + 1) → α | ∀ i, P (y i)}).indicator (fun _ ↦ (1 : ENNReal))
                (Fin.cons a rest)) =
            ({x : α | P x}).indicator (fun _ ↦ (1 : ENNReal)) a *
              ((A.run ψ hψ).toOuterMeasure {x | P x}) ^ m := by
        intro a
        by_cases ha : P a
        · have ha_mem : a ∈ {x : α | P x} := ha
          rw [Set.indicator_of_mem ha_mem, one_mul, ← ih, PMF.toOuterMeasure_apply]
          refine tsum_congr fun rest ↦ ?_
          have hiff : (∀ i : Fin (m + 1), P ((Fin.cons a rest : Fin (m + 1) → α) i)) ↔
              ∀ j : Fin m, P (rest j) :=
            ⟨fun h j ↦ by simpa using h j.succ,
              fun h i ↦ Fin.cases (by simpa using ha) (fun j ↦ by simpa using h j) i⟩
          by_cases hrest : ∀ j : Fin m, P (rest j)
          · have h1 : Fin.cons a rest ∈ {y : Fin (m + 1) → α | ∀ i, P (y i)} := hiff.mpr hrest
            have h2 : rest ∈ {y : Fin m → α | ∀ j, P (y j)} := hrest
            rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, mul_one]
          · have h1 : Fin.cons a rest ∉ {y : Fin (m + 1) → α | ∀ i, P (y i)} := mt hiff.mp hrest
            have h2 : rest ∉ {y : Fin m → α | ∀ j, P (y j)} := hrest
            rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, mul_zero]
        · have ha_nmem : a ∉ {x : α | P x} := ha
          rw [Set.indicator_of_notMem ha_nmem, zero_mul, tsum_eq_zero_iff]
          intro rest
          have hnot : Fin.cons a rest ∉ {y : Fin (m + 1) → α | ∀ i, P (y i)} := fun h ↦ ha (h 0)
          rw [Set.indicator_of_notMem hnot, mul_zero]
      simp_rw [hinner, ← mul_assoc, ENNReal.tsum_mul_right]
      congr 1

/-- If an event `P` holds with probability `1` on one copy of `A`, it holds on every coordinate of
any outcome in the support of `replicate m A`. -/
theorem pmf_replicate_all_of_support {n : ℕ} {α : Type} (m : ℕ) (A : SingleCopyAlgo n α)
    (ψ : QubitHilbert (Fin n)) (hψ : ‖ψ‖ = 1) {P : α → Prop}
    (h1 : (A.run ψ hψ).toOuterMeasure {a | P a} = 1)
    {Y : Fin m → α} (hY : (SingleCopyAlgo.replicate m A).run ψ hψ Y ≠ 0) :
    ∀ i : Fin m, P (Y i) := by
  have h1m : ((SingleCopyAlgo.replicate m A).run ψ hψ).toOuterMeasure
      {y : Fin m → α | ∀ i, P (y i)} = 1 := by
    rw [pmf_replicate_all_event, h1, one_pow]
  have h0 : ((SingleCopyAlgo.replicate m A).run ψ hψ).toOuterMeasure
      {y : Fin m → α | ∀ i, P (y i)}ᶜ = 0 := pmf_toOuterMeasure_compl_of_eq_one _ _ h1m
  by_contra hnot
  exact hY (pmf_apply_eq_zero_of_toOuterMeasure_eq_zero _ h0 hnot)

/-- Iterate a stateful `SingleCopyAlgo` transition `step` for `K` adaptive rounds. -/
def iterateAlgo {n : ℕ} {σ : Type} :
    (K : ℕ) → (σ → SingleCopyAlgo n σ) → σ → SingleCopyAlgo n σ
  | 0, _, st => .done st 0
  | K + 1, step, st => (step st).bind fun st' ↦ iterateAlgo K step st'

/-- Sample complexity bound for `iterateAlgo`. -/
theorem sampleCount_iterateAlgo_le {n : ℕ} {σ : Type} (K : ℕ)
    (step : σ → SingleCopyAlgo n σ) {S : ℕ} (hS : ∀ st, (step st).sampleCount ≤ S) (st : σ) :
    (iterateAlgo K step st).sampleCount ≤ K * S := by
  induction K generalizing st with
  | zero => simp [iterateAlgo]
  | succ K ih =>
      simp only [iterateAlgo]
      refine (SingleCopyAlgo.sampleCount_bind_le (step st) _ (S := K * S) ih).trans ?_
      have h1 := hS st
      rw [Nat.succ_mul]
      omega

/-- Time complexity bound for `iterateAlgo`. -/
theorem timeCost_iterateAlgo_le {n : ℕ} {σ : Type} (K : ℕ)
    (step : σ → SingleCopyAlgo n σ) {T : ℕ} (hT : ∀ st, (step st).timeCost ≤ T) (st : σ) :
    (iterateAlgo K step st).timeCost ≤ K * T := by
  induction K generalizing st with
  | zero => simp [iterateAlgo]
  | succ K ih =>
      simp only [iterateAlgo]
      refine (SingleCopyAlgo.timeCost_bind_le (step st) _ (T := K * T) ih).trans ?_
      have h1 := hT st
      rw [Nat.succ_mul]
      omega

/-- Adaptive `ENNReal` supermartingale potential decay across `K` rounds of `iterateAlgo`. -/
theorem tsum_iterateAlgo_le_pow_mul {n : ℕ} {σ : Type}
    (step : σ → SingleCopyAlgo n σ) (ψ : QubitHilbert (Fin n)) (hψ : ‖ψ‖ = 1)
    (Φ : σ → ENNReal) (c : ENNReal)
    (hstep : ∀ st, (∑' st', (step st).run ψ hψ st' * Φ st') ≤ c * Φ st)
    (K : ℕ) (st : σ) :
    (∑' st', (iterateAlgo K step st).run ψ hψ st' * Φ st') ≤ c ^ K * Φ st := by
  induction K generalizing st with
  | zero =>
      simp only [iterateAlgo, SingleCopyAlgo.run_done, pow_zero, one_mul]
      rw [tsum_eq_single st]
      · simp
      · intro st' hne; simp [PMF.pure_apply, hne]
  | succ K ih =>
      simp only [iterateAlgo, SingleCopyAlgo.run_bind]
      calc (∑' st₂, ((step st).run ψ hψ).bind (fun st₁ ↦ (iterateAlgo K step st₁).run ψ hψ) st₂ *
              Φ st₂)
          = ∑' st₂, ∑' st₁, (step st).run ψ hψ st₁ *
              ((iterateAlgo K step st₁).run ψ hψ st₂ * Φ st₂) := by
                refine tsum_congr fun st₂ ↦ ?_
                rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
                exact tsum_congr fun st₁ ↦ mul_assoc _ _ _
        _ = ∑' st₁, (step st).run ψ hψ st₁ *
              ∑' st₂, (iterateAlgo K step st₁).run ψ hψ st₂ * Φ st₂ := by
                rw [tsum_comm]
                exact tsum_congr fun st₁ ↦ ENNReal.tsum_mul_left
        _ ≤ ∑' st₁, (step st).run ψ hψ st₁ * (c ^ K * Φ st₁) :=
              tsum_le_tsum fun st₁ ↦ mul_le_mul_right (ih st₁) _
        _ = c ^ K * ∑' st₁, (step st).run ψ hψ st₁ * Φ st₁ := by
              rw [← ENNReal.tsum_mul_left]
              exact tsum_congr fun st₁ ↦ by ring
        _ ≤ c ^ K * (c * Φ st) := mul_le_mul_right (hstep st) _
        _ = c ^ (K + 1) * Φ st := by rw [pow_succ, mul_assoc]

/-- Adaptive union bound for escaping an invariant set `Good` across `K` rounds of `iterateAlgo`. -/
theorem toOuterMeasure_iterateAlgo_compl_le {n : ℕ} {σ : Type}
    (step : σ → SingleCopyAlgo n σ) (ψ : QubitHilbert (Fin n)) (hψ : ‖ψ‖ = 1)
    (Good : Set σ) (δ : ENNReal)
    (hGood : ∀ st ∈ Good, ((step st).run ψ hψ).toOuterMeasure Goodᶜ ≤ δ)
    (K : ℕ) {st : σ} (hst : st ∈ Good) :
    ((iterateAlgo K step st).run ψ hψ).toOuterMeasure Goodᶜ ≤ K * δ := by
  induction K generalizing st with
  | zero =>
      simp only [iterateAlgo, SingleCopyAlgo.run_done, pmf_toOuterMeasure_pure, Nat.cast_zero,
        zero_mul]
      have hnot : st ∉ Goodᶜ := fun h ↦ h hst
      rw [Set.indicator_of_notMem hnot]
  | succ K ih =>
      simp only [iterateAlgo, SingleCopyAlgo.run_bind, pmf_toOuterMeasure_bind]
      calc (∑' st₁, (step st).run ψ hψ st₁ *
              ((iterateAlgo K step st₁).run ψ hψ).toOuterMeasure Goodᶜ)
          ≤ ∑' st₁, (Good.indicator (fun x ↦ (step st).run ψ hψ x * (K * δ)) st₁ +
              Goodᶜ.indicator (fun x ↦ (step st).run ψ hψ x) st₁) := by
                refine tsum_le_tsum fun st₁ ↦ ?_
                by_cases h1 : st₁ ∈ Good
                · have h1nc : st₁ ∉ Goodᶜ := fun h ↦ h h1
                  rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h1nc, add_zero]
                  exact mul_le_mul_right (ih h1) _
                · have h1c : st₁ ∈ Goodᶜ := h1
                  rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h1c, zero_add]
                  simpa using mul_le_mul_right (pmf_toOuterMeasure_le_one _ _)
                    ((step st).run ψ hψ st₁)
        _ = (∑' st₁, Good.indicator (fun x ↦ (step st).run ψ hψ x * (K * δ)) st₁) +
              ((step st).run ψ hψ).toOuterMeasure Goodᶜ := by
                rw [tsum_add, PMF.toOuterMeasure_apply]
        _ ≤ 1 * (K * δ) + δ := by
              refine add_le_add ?_ (hGood st hst)
              have hpull : (∑' st₁, Good.indicator (fun x ↦ (step st).run ψ hψ x * (K * δ)) st₁) =
                  ((step st).run ψ hψ).toOuterMeasure Good * (K * δ) := by
                rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
                refine tsum_congr fun st₁ ↦ ?_
                by_cases h1 : st₁ ∈ Good <;> simp [h1]
              rw [hpull]
              exact mul_le_mul_left (pmf_toOuterMeasure_le_one _ _) _
        _ = (K + 1 : ℕ) * δ := by
              rw [one_mul, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

/-! ### 3. Algorithm 1 components and definition (`learnStabilizerAlgo`) -/

/-- Valid incremental symplectic basis state bundled with its invariant. -/
abbrev ValidBasisState (n : ℕ) : Type := {st : SympBasisState n // st.Valid}

/-- Number of Step 2 iterations: `K = 36 * n * 2^t`. -/
def step2Rounds (n t : ℕ) : ℕ := 36 * n * 2 ^ t

/-- Number of single-copy measurements per Step 2 round: `m = 400 * n + 1000`. -/
def step2Copies (n : ℕ) : ℕ := 400 * n + 1000

/-- Number of Step 4 verification copies: `max 1 ⌈(n^2 + 4n) / (min ε (1/2))^2⌉`. -/
noncomputable def step4Copies (n : ℕ) (ε : ℝ) : ℕ :=
  max 1 (Nat.ceil (((n : ℝ) ^ 2 + 4 * (n : ℝ)) / (min ε (1 / 2 : ℝ)) ^ 2))

/-- Unfolding identity for `step2Rounds`. -/
theorem step2Rounds_eq (n t : ℕ) : step2Rounds n t = 36 * n * 2 ^ t := by rfl

/-- Unfolding identity for `step2Copies`. -/
theorem step2Copies_eq (n : ℕ) : step2Copies n = 400 * n + 1000 := by rfl

/-- Unfolding identity for `step4Copies`. -/
theorem step4Copies_eq (n : ℕ) (ε : ℝ) :
    step4Copies n ε = max 1 (Nat.ceil (((n : ℝ) ^ 2 + 4 * (n : ℝ)) / (min ε (1 / 2 : ℝ)) ^ 2)) :=
  by rfl

/-- One adaptive round of Step 2 of Algorithm 1: sample a uniformly random rank-`n` stabilizer
group `T`, measure `m` copies of `|ψ⟩` using `T.circuit`, solve `affineKernelBasis Y`, and insert
all resulting signed Pauli operators into `st`. -/
def step2Round (n m : ℕ) (st : ValidBasisState n) : SingleCopyAlgo n (ValidBasisState n) :=
  (sampleRandomMaxStabilizer n).bind fun T ↦
    (SingleCopyAlgo.replicate m
      (SingleCopyAlgo.measureClifford T.circuit 0 fun y ↦ .done y 0)).bind fun Y ↦
      let sols := affineKernelBasis Y
      let cand := sols.map fun p ↦ signedPauli p.2 (pauliProd T.gens p.1)
      let ops := m * (n + 1) ^ 2 + 5 * n ^ 3
      .done ⟨st.1.addList cand, SympBasisState.valid_addList st.2 cand⟩ ops

/-- Output distribution of one Step 2 round. -/
theorem step2Round_run (n m : ℕ) (st : ValidBasisState n)
    (ψ : QubitHilbert (Fin n)) (hψ : ‖ψ‖ = 1) :
    (step2Round n m st).run ψ hψ =
      ((sampleRandomMaxStabilizer n).run ψ hψ).bind fun T ↦
        ((SingleCopyAlgo.replicate m
          (SingleCopyAlgo.measureClifford T.circuit 0 fun y ↦ .done y 0)).run ψ hψ).bind fun Y ↦
          PMF.pure ⟨st.1.addList ((affineKernelBasis Y).map fun p ↦
              signedPauli p.2 (pauliProd T.gens p.1)),
            SympBasisState.valid_addList st.2 _⟩ := by
  simp [step2Round]

/-- Decidable check whether a Pauli operator squares to `1`. -/
def checkPauliSqOne {n : ℕ} (P : PauliOp (Fin n)) : Bool :=
  decide ((P * P).phase = 0 ∧ (P * P).xVec = 0 ∧ (P * P).zVec = 0)

/-- Correctness of `checkPauliSqOne`. -/
theorem checkPauliSqOne_eq_true_iff {n : ℕ} (P : PauliOp (Fin n)) :
    checkPauliSqOne P = true ↔ P * P = 1 := by
  simp only [checkPauliSqOne, decide_eq_true_eq]
  constructor
  · rintro ⟨hph, hx, hz⟩
    ext q
    · exact hph
    · exact congrFun hx q
    · exact congrFun hz q
  · intro h
    rw [h]
    exact ⟨rfl, rfl, rfl⟩

/-- Decidable check whether two Pauli operators commute. -/
def checkPauliCommute {n : ℕ} (P Q : PauliOp (Fin n)) : Bool :=
  decide (PauliOp.symplecticInner P.symplecticVec Q.symplecticVec = 0)

/-- Correctness of `checkPauliCommute`. -/
theorem checkPauliCommute_eq_true_iff {n : ℕ} (P Q : PauliOp (Fin n)) :
    checkPauliCommute P Q = true ↔ Commute P Q := by
  simp only [checkPauliCommute, decide_eq_true_eq]
  exact (PauliOp.commute_iff_symplecticInner_eq_zero P Q).symm

/-- Canonicalized generators `W⁻¹ Z_t W` diagonalized on the nose by `W`. -/
def canonicalGens {n k : ℕ} (hk : k ≤ n) (W : CliffordCircuit n) :
    Fin k → PauliOp (Fin n) :=
  fun t ↦ CliffordCircuit.conjPauli W.inv (singleZPauli (Fin.castLE hk t))

/-- Evaluation of `canonicalGens`. -/
theorem canonicalGens_apply {n k : ℕ} (hk : k ≤ n) (W : CliffordCircuit n) (t : Fin k) :
    canonicalGens hk W t = CliffordCircuit.conjPauli W.inv (singleZPauli (Fin.castLE hk t)) := by
  rfl

/-- `W` conjugates `canonicalGens hk W t` directly to `+Z_t`. -/
theorem canonicalGens_diag {n k : ℕ} (hk : k ≤ n) (W : CliffordCircuit n) (t : Fin k) :
    CliffordCircuit.conjPauli W (canonicalGens hk W t) = singleZPauli (Fin.castLE hk t) :=
  CliffordCircuit.conjPauli_conjPauli_inv W (singleZPauli (Fin.castLE hk t))

/-- Every canonical generator squares to `1`. -/
theorem canonicalGens_sq {n k : ℕ} (hk : k ≤ n) (W : CliffordCircuit n) (t : Fin k) :
    canonicalGens hk W t * canonicalGens hk W t = 1 := by
  dsimp only [canonicalGens]
  rw [← CliffordCircuit.conjPauli_mul, singleZPauli_mul_self, CliffordCircuit.conjPauli_one]

/-- Canonical generators pairwise commute. -/
theorem canonicalGens_comm {n k : ℕ} (hk : k ≤ n) (W : CliffordCircuit n) (i j : Fin k) :
    Commute (canonicalGens hk W i) (canonicalGens hk W j) := by
  dsimp only [canonicalGens]
  have hcommZ : Commute (singleZPauli (Fin.castLE hk i)) (singleZPauli (Fin.castLE hk j)) := by
    rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def]
    exact Finset.sum_eq_zero fun q _ ↦ by simp
  rw [commute_iff_eq, ← CliffordCircuit.conjPauli_mul, ← CliffordCircuit.conjPauli_mul, hcommZ.eq]

private lemma singleZPauli_symplecticVec_linearIndependent {n k : ℕ} (hk : k ≤ n) :
    LinearIndependent (ZMod 2)
      (fun t : Fin k ↦ (singleZPauli (Fin.castLE hk t)).symplecticVec) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc t
  have ht := congrArg Prod.snd (congrFun hc (Fin.castLE hk t))
  simp only [Finset.sum_apply, Pi.smul_apply, PauliOp.symplecticVec_apply, Pi.zero_apply,
    Prod.snd_sum, Prod.smul_snd, singleZPauli_zVec] at ht
  rw [Finset.sum_eq_single t] at ht
  · simpa using ht
  · intro j _ hj
    have hne : Fin.castLE hk t ≠ Fin.castLE hk j := fun h ↦
      hj (Fin.ext (by simpa using congrArg Fin.val h.symm))
    simp [Pi.single_eq_of_ne hne]
  · intro h; exact (h (Finset.mem_univ t)).elim

/-- Symplectic vectors of `canonicalGens hk W` are linearly independent over `ZMod 2`. -/
theorem canonicalGens_indep {n k : ℕ} (hk : k ≤ n) (W : CliffordCircuit n) :
    LinearIndependent (ZMod 2) (fun t : Fin k ↦ (canonicalGens hk W t).symplecticVec) := by
  have hfn : (fun t : Fin k ↦ (canonicalGens hk W t).symplecticVec) =
      W.inv.sympEquiv ∘ fun t : Fin k ↦ (singleZPauli (Fin.castLE hk t)).symplecticVec := by
    funext t
    exact (CliffordCircuit.sympEquiv_apply_symplecticVec W.inv _).symm
  rw [hfn]
  exact (singleZPauli_symplecticVec_linearIndependent hk).map' W.inv.sympEquiv.toLinearMap
    W.inv.sympEquiv.ker

/-- Build `StabilizerGeneratorOutput n` from canonical generators `gCan` and affine kernel
solutions of measurement matrix `B`. -/
def buildOutputFromAffineSols {n k m' : ℕ} (hk : k ≤ n) (hm' : 0 < m')
    (gCan : Fin k → PauliOp (Fin n)) (hsq : ∀ t, gCan t * gCan t = 1)
    (hcomm : ∀ i j, Commute (gCan i) (gCan j))
    (hind : LinearIndependent (ZMod 2) (fun t ↦ (gCan t).symplecticVec))
    (B : Fin m' → Fin k → ZMod 2) : StabilizerGeneratorOutput n :=
  let sols := affineKernelBasis B
  let s := sols.length
  let h : Fin s → PauliOp (Fin n) := fun j ↦
    signedPauli (sols.get j).2 (pauliProd gCan (sols.get j).1)
  { rank := s
    rank_le := (affineKernelBasis_length_le hm' B).trans hk
    gens := h
    sq := fun j ↦ signedPauli_mul_self _ (pauliProd_mul_self gCan hsq hcomm _)
    comm := fun i j ↦ commute_signedPauli _ _ (by
      rw [commute_iff_eq, pauliProd_mul gCan hsq hcomm, pauliProd_mul gCan hsq hcomm, add_comm])
    indep := by
      have hind_fst := affineKernelBasis_fst_linearIndependent hm' B
      rw [Fintype.linearIndependent_iff] at hind hind_fst ⊢
      intro c hc
      have hsum :
          ∑ t : Fin k, (∑ j : Fin s, c j * (sols.get j).1 t) • (gCan t).symplecticVec = 0 := by
        have h1 : (∑ j : Fin s, c j • (h j).symplecticVec) =
            ∑ t : Fin k, (∑ j : Fin s, c j * (sols.get j).1 t) • (gCan t).symplecticVec := by
          simp_rw [h, signedPauli_symplecticVec, pauliProd_symplecticVec, Finset.smul_sum,
            smul_smul, Finset.sum_smul]
          exact Finset.sum_comm
        rwa [← h1]
      have hzero_vec : (∑ j : Fin s, c j • (sols.get j).1) = 0 := by
        funext t
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
          hind (fun t ↦ ∑ j : Fin s, c j * (sols.get j).1 t) hsum t
      exact hind_fst c hzero_vec }

/-- Rank of `buildOutputFromAffineSols` equals `(affineKernelBasis B).length`. -/
theorem buildOutputFromAffineSols_rank {n k m' : ℕ} (hk : k ≤ n) (hm' : 0 < m')
    (gCan : Fin k → PauliOp (Fin n)) (hsq : ∀ t, gCan t * gCan t = 1)
    (hcomm : ∀ i j, Commute (gCan i) (gCan j))
    (hind : LinearIndependent (ZMod 2) (fun t ↦ (gCan t).symplecticVec))
    (B : Fin m' → Fin k → ZMod 2) :
    (buildOutputFromAffineSols hk hm' gCan hsq hcomm hind B).rank =
      (affineKernelBasis B).length := by rfl

/-- Generators of `buildOutputFromAffineSols` are the signed `pauliProd`s of `affineKernelBasis`. -/
theorem buildOutputFromAffineSols_gens {n k m' : ℕ} (hk : k ≤ n) (hm' : 0 < m')
    (gCan : Fin k → PauliOp (Fin n)) (hsq : ∀ t, gCan t * gCan t = 1)
    (hcomm : ∀ i j, Commute (gCan i) (gCan j))
    (hind : LinearIndependent (ZMod 2) (fun t ↦ (gCan t).symplecticVec))
    (B : Fin m' → Fin k → ZMod 2) (j : Fin (affineKernelBasis B).length) :
    (buildOutputFromAffineSols hk hm' gCan hsq hcomm hind B).gens
        (j.cast (buildOutputFromAffineSols_rank hk hm' gCan hsq hcomm hind B).symm) =
      signedPauli ((affineKernelBasis B).get j).2
        (pauliProd gCan ((affineKernelBasis B).get j).1) := by rfl

/-- Steps 3 and 4 of Algorithm 1: validate the accumulated independent basis `st`, compute its
decoding circuit `W_B` and canonicalized basis `gCan`, measure `m'` copies with `W_B`, and solve
`affineKernelBasis` to obtain verified stabilizer generators. -/
def step3And4 (n m' : ℕ) (hm' : 0 < m') (st : ValidBasisState n) :
    SingleCopyAlgo n (StabilizerGeneratorOutput n) :=
  if hk : st.1.gens.length ≤ n then
    let k := st.1.gens.length
    let gB : Fin k → PauliOp (Fin n) := fun i ↦ st.1.gens.get i
    if ((List.finRange k).all fun i : Fin k ↦ checkPauliSqOne (gB i)) &&
        ((List.finRange k).all fun i : Fin k ↦
          (List.finRange k).all fun j : Fin k ↦ checkPauliCommute (gB i) (gB j)) then
      let dec := decodingCircuitOfGenerators hk gB
      let W := dec.val
      let gCan := canonicalGens hk W
      let preOps := 8 * n ^ 3 + dec.ops + 36 * n ^ 3
      SingleCopyAlgo.addTime preOps
        ((SingleCopyAlgo.replicate m'
          (SingleCopyAlgo.measureClifford W 0 fun y ↦ .done y 0)).bind fun Y ↦
            let B : Fin m' → Fin k → ZMod 2 := fun i t ↦ Y i (Fin.castLE hk t)
            let out := buildOutputFromAffineSols hk hm' gCan (canonicalGens_sq hk W)
              (canonicalGens_comm hk W) (canonicalGens_indep hk W) B
            let postOps := m' * (n + 1) ^ 2 + n ^ 3
            .done out postOps)
    else
      .done (StabilizerGeneratorOutput.trivial n) (8 * n ^ 3)
  else
    .done (StabilizerGeneratorOutput.trivial n) (8 * n ^ 3)

/-- Output distribution of `step3And4` when the accumulated basis passes the Step 3 checks. -/
theorem step3And4_run_of_pass (n m' : ℕ) (hm' : 0 < m') (st : ValidBasisState n)
    (hk : st.1.gens.length ≤ n)
    (hsq : ∀ i : Fin st.1.gens.length, st.1.gens.get i * st.1.gens.get i = 1)
    (hcomm : ∀ i j : Fin st.1.gens.length, Commute (st.1.gens.get i) (st.1.gens.get j))
    (ψ : QubitHilbert (Fin n)) (hψ : ‖ψ‖ = 1) :
    let gB : Fin st.1.gens.length → PauliOp (Fin n) := fun i ↦ st.1.gens.get i
    let W := (decodingCircuitOfGenerators hk gB).val
    let gCan := canonicalGens hk W
    (step3And4 n m' hm' st).run ψ hψ =
      ((SingleCopyAlgo.replicate m'
        (SingleCopyAlgo.measureClifford W 0 fun y ↦ .done y 0)).run ψ hψ).bind fun Y ↦
          PMF.pure (buildOutputFromAffineSols hk hm' gCan (canonicalGens_sq hk W)
            (canonicalGens_comm hk W) (canonicalGens_indep hk W)
            (fun i t ↦ Y i (Fin.castLE hk t))) := by
  intro gB W gCan
  have hchk : (((List.finRange st.1.gens.length).all fun i ↦ checkPauliSqOne (gB i)) &&
      ((List.finRange st.1.gens.length).all fun i ↦
        (List.finRange st.1.gens.length).all fun j ↦
          checkPauliCommute (gB i) (gB j))) = true := by
    simp only [Bool.and_eq_true, List.all_eq_true]
    exact ⟨fun i _ ↦ (checkPauliSqOne_eq_true_iff _).mpr (hsq i),
      fun i _ j _ ↦ (checkPauliCommute_eq_true_iff _ _).mpr (hcomm i j)⟩
  unfold step3And4
  rw [dite_eq_left hk]
  dsimp only
  rw [ite_eq_left hchk]
  simp [SingleCopyAlgo.run_addTime, SingleCopyAlgo.run_bind, SingleCopyAlgo.run_done, W, gCan, gB]

/-- Positivity of `step4Copies`. -/
theorem step4Copies_pos (n : ℕ) (ε : ℝ) : 0 < step4Copies n ε :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)

/-- **Algorithm 1** (`\label{Algorithm:I}`, `main.tex:599-626`):
Adaptive single-copy Clifford-measurement algorithm that learns a stabilizer group of rank at least
`n - t` within trace distance `< ε` of an unknown `n`-qubit state `|ψ⟩` of stabilizer dimension
`≥ n - t`. -/
noncomputable def learnStabilizerAlgo (n t : ℕ) (ε : ℝ) :
    SingleCopyAlgo n (StabilizerGeneratorOutput n) :=
  if n ≤ t then
    .done (StabilizerGeneratorOutput.trivial n) 0
  else
    let K := step2Rounds n t
    let m := step2Copies n
    let m' := step4Copies n ε
    let st0 : ValidBasisState n := ⟨SympBasisState.empty n, SympBasisState.valid_empty n⟩
    (iterateAlgo K (step2Round n m) st0).bind fun st ↦ step3And4 n m' (step4Copies_pos n ε) st

/-- Unfolding identity for `learnStabilizerAlgo` when `n ≤ t`. -/
theorem learnStabilizerAlgo_of_le {n t : ℕ} (hnt : n ≤ t) (ε : ℝ) :
    learnStabilizerAlgo n t ε = .done (StabilizerGeneratorOutput.trivial n) 0 := by
  unfold learnStabilizerAlgo
  rw [ite_eq_left hnt]

/-- Unfolding identity for `learnStabilizerAlgo` when `t < n`. -/
theorem learnStabilizerAlgo_of_lt {n t : ℕ} (hnt : t < n) (ε : ℝ) :
    learnStabilizerAlgo n t ε =
      (iterateAlgo (step2Rounds n t) (step2Round n (step2Copies n))
        ⟨SympBasisState.empty n, SympBasisState.valid_empty n⟩).bind fun st ↦
        step3And4 n (step4Copies n ε) (step4Copies_pos n ε) st := by
  unfold learnStabilizerAlgo
  rw [ite_eq_right (not_le_of_gt hnt)]

/-! ### 4. Sample and time complexity bounds -/

private lemma step4Copies_le_real {n t : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    (step4Copies n ε : ℝ) ≤ 20 * (n : ℝ) ^ 2 * (2 : ℝ) ^ t + 6 * (n : ℝ) ^ 2 / ε ^ 2 := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2t : (1 : ℝ) ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
  have hnum_le : (n : ℝ) ^ 2 + 4 * (n : ℝ) ≤ 5 * (n : ℝ) ^ 2 := by nlinarith
  have hnum_ge : (5 : ℝ) ≤ (n : ℝ) ^ 2 + 4 * (n : ℝ) := by nlinarith
  by_cases hhalf : ε ≤ 1 / 2
  · have hmin : min ε (1 / 2 : ℝ) = ε := min_eq_left hhalf
    have hq_ge : (20 : ℝ) ≤ ((n : ℝ) ^ 2 + 4 * (n : ℝ)) / ε ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have hε2 : ε ^ 2 ≤ 1 / 4 := by nlinarith
      nlinarith
    have hq_le : ((n : ℝ) ^ 2 + 4 * (n : ℝ)) / ε ^ 2 ≤ 5 * (n : ℝ) ^ 2 / ε ^ 2 :=
      div_le_div_of_nonneg_right hnum_le (by positivity)
    have hceil_ge : 1 ≤ Nat.ceil (((n : ℝ) ^ 2 + 4 * (n : ℝ)) / ε ^ 2) :=
      Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
        have := Nat.ceil_eq_zero.mp h0
        linarith
    have hmax : step4Copies n ε = Nat.ceil (((n : ℝ) ^ 2 + 4 * (n : ℝ)) / ε ^ 2) := by
      rw [step4Copies, hmin, max_eq_right hceil_ge]
    rw [hmax]
    have hceil_lt : (Nat.ceil (((n : ℝ) ^ 2 + 4 * (n : ℝ)) / ε ^ 2) : ℝ) <
        ((n : ℝ) ^ 2 + 4 * (n : ℝ)) / ε ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1le : (1 : ℝ) ≤ (n : ℝ) ^ 2 / ε ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hcomb : 5 * (n : ℝ) ^ 2 / ε ^ 2 + (n : ℝ) ^ 2 / ε ^ 2 = 6 * (n : ℝ) ^ 2 / ε ^ 2 := by
      ring
    have hfirst_nn : (0 : ℝ) ≤ 20 * (n : ℝ) ^ 2 * (2 : ℝ) ^ t := by positivity
    linarith
  · push Not at hhalf
    have hmin : min ε (1 / 2 : ℝ) = 1 / 2 := min_eq_right hhalf.le
    have hq_eq : ((n : ℝ) ^ 2 + 4 * (n : ℝ)) / (1 / 2 : ℝ) ^ 2 =
        4 * (n : ℝ) ^ 2 + 16 * (n : ℝ) := by ring
    have hceil_eq : Nat.ceil (4 * (n : ℝ) ^ 2 + 16 * (n : ℝ)) = 4 * n ^ 2 + 16 * n := by
      have hnat : (4 * (n : ℝ) ^ 2 + 16 * (n : ℝ)) = ((4 * n ^ 2 + 16 * n : ℕ) : ℝ) := by
        push_cast; ring
      rw [hnat, Nat.ceil_natCast]
    have hge1 : 1 ≤ 4 * n ^ 2 + 16 * n := by nlinarith
    have hmax : step4Copies n ε = 4 * n ^ 2 + 16 * n := by
      rw [step4Copies, hmin, hq_eq, hceil_eq, max_eq_right hge1]
    rw [hmax]
    have hcast : ((4 * n ^ 2 + 16 * n : ℕ) : ℝ) ≤ 20 * (n : ℝ) ^ 2 := by
      push_cast; nlinarith
    have h2 : 20 * (n : ℝ) ^ 2 ≤ 20 * (n : ℝ) ^ 2 * (2 : ℝ) ^ t := by nlinarith
    have hnn : (0 : ℝ) ≤ 6 * (n : ℝ) ^ 2 / ε ^ 2 := by positivity
    linarith

/-- Sample complexity bound for **Algorithm 1**:
$O(n^2 2^t + n^2 / \epsilon^2)$ single-copy measurements (`main.tex:497`). -/
theorem sampleCount_learnStabilizerAlgo_le (n t : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ((learnStabilizerAlgo n t ε).sampleCount : ℝ) ≤
      51000 * ((n : ℝ) ^ 2 * (2 : ℝ) ^ t + (n : ℝ) ^ 2 / ε ^ 2) := by
  unfold learnStabilizerAlgo
  split_ifs with hnt
  · simp only [SingleCopyAlgo.sampleCount_done, Nat.cast_zero]
    positivity
  · push Not at hnt
    have hn : 1 ≤ n := by omega
    have hsup0 : Finset.univ.sup (fun _ : Fin n → ZMod 2 ↦ (0 : ℕ)) = 0 := by simp
    have hround : ∀ st : ValidBasisState n,
        (step2Round n (step2Copies n) st).sampleCount ≤ step2Copies n := by
      intro st
      unfold step2Round
      refine (SingleCopyAlgo.sampleCount_bind_le _ _ (S := step2Copies n) fun T ↦ ?_).trans ?_
      · refine (SingleCopyAlgo.sampleCount_bind_le _ _ (S := 0) fun _ ↦ by simp).trans ?_
        have hrep := SingleCopyAlgo.sampleCount_replicate_le (step2Copies n)
          (SingleCopyAlgo.measureClifford T.circuit 0 fun y ↦ .done y 0)
        simp only [SingleCopyAlgo.sampleCount_measureClifford, SingleCopyAlgo.sampleCount_done,
          hsup0, add_zero, mul_one] at hrep
        simpa using hrep
      · rw [sampleCount_sampleRandomMaxStabilizer, zero_add]
    have hiter := sampleCount_iterateAlgo_le (step2Rounds n t) (step2Round n (step2Copies n)) hround
      ⟨SympBasisState.empty n, SympBasisState.valid_empty n⟩
    have hstep4 : ∀ st : ValidBasisState n,
        (step3And4 n (step4Copies n ε) (step4Copies_pos n ε) st).sampleCount ≤ step4Copies n ε := by
      intro st
      unfold step3And4
      by_cases hk : st.1.gens.length ≤ n
      · rw [dite_eq_left hk]
        dsimp only
        split_ifs
        · rw [SingleCopyAlgo.sampleCount_addTime]
          let gB : Fin st.1.gens.length → PauliOp (Fin n) := fun i ↦ st.1.gens.get i
          let W := (decodingCircuitOfGenerators hk gB).val
          refine (SingleCopyAlgo.sampleCount_bind_le _ _ (S := 0) fun _ ↦ by simp).trans ?_
          rw [add_zero]
          have hrep := SingleCopyAlgo.sampleCount_replicate_le (step4Copies n ε)
            (SingleCopyAlgo.measureClifford W 0 fun y ↦ .done y 0)
          simp only [SingleCopyAlgo.sampleCount_measureClifford, SingleCopyAlgo.sampleCount_done,
            hsup0, add_zero, mul_one] at hrep
          exact hrep
        · simp
      · rw [dite_eq_right hk]; simp
    have htot_nat :
        ((iterateAlgo (step2Rounds n t) (step2Round n (step2Copies n))
          ⟨SympBasisState.empty n, SympBasisState.valid_empty n⟩).bind
            fun st ↦ step3And4 n (step4Copies n ε) (step4Copies_pos n ε) st).sampleCount ≤
          step2Rounds n t * step2Copies n + step4Copies n ε :=
      (SingleCopyAlgo.sampleCount_bind_le _ _ hstep4).trans (Nat.add_le_add_right hiter _)
    have htot_R : ((step2Rounds n t * step2Copies n + step4Copies n ε : ℕ) : ℝ) ≤
        51000 * ((n : ℝ) ^ 2 * (2 : ℝ) ^ t + (n : ℝ) ^ 2 / ε ^ 2) := by
      have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hstep2_le : ((step2Rounds n t * step2Copies n : ℕ) : ℝ) ≤
          50400 * ((n : ℝ) ^ 2 * (2 : ℝ) ^ t) := by
        simp only [step2Rounds, step2Copies]
        push_cast
        have h400 : 400 * (n : ℝ) + 1000 ≤ 1400 * (n : ℝ) := by linarith
        have hmul := mul_le_mul_of_nonneg_left h400
          (show (0 : ℝ) ≤ 36 * (n : ℝ) * (2 : ℝ) ^ t by positivity)
        have heq : 36 * (n : ℝ) * (2 : ℝ) ^ t * (1400 * (n : ℝ)) =
            50400 * ((n : ℝ) ^ 2 * (2 : ℝ) ^ t) := by ring
        linarith
      have hm'_le : (step4Copies n ε : ℝ) ≤
          20 * ((n : ℝ) ^ 2 * (2 : ℝ) ^ t) + 6 * ((n : ℝ) ^ 2 / ε ^ 2) := by
        have h := step4Copies_le_real (t := t) hn hε
        have hrew : 20 * (n : ℝ) ^ 2 * (2 : ℝ) ^ t + 6 * (n : ℝ) ^ 2 / ε ^ 2 =
            20 * ((n : ℝ) ^ 2 * (2 : ℝ) ^ t) + 6 * ((n : ℝ) ^ 2 / ε ^ 2) := by ring
        linarith
      rw [Nat.cast_add]
      have hnn1 : (0 : ℝ) ≤ (n : ℝ) ^ 2 * (2 : ℝ) ^ t := by positivity
      have hnn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 / ε ^ 2 := by positivity
      linarith
    exact (Nat.cast_le.mpr htot_nat).trans htot_R

/-- Time complexity bound for **Algorithm 1**:
$O(n^4 2^t + n^4 / \epsilon^2)$ total operations (`main.tex:498, 583-595`). -/
theorem timeCost_learnStabilizerAlgo_le (n t : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ((learnStabilizerAlgo n t ε).timeCost : ℝ) ≤
      1500000 * ((n : ℝ) ^ 4 * (2 : ℝ) ^ t + (n : ℝ) ^ 4 / ε ^ 2) := by
  unfold learnStabilizerAlgo
  split_ifs with hnt
  · simp only [SingleCopyAlgo.timeCost_done, Nat.cast_zero]
    positivity
  · push Not at hnt
    have hn : 1 ≤ n := by omega
    have hn2 : n ≤ n ^ 2 := Nat.le_self_pow (by norm_num) n
    have hn3 : n ^ 2 ≤ n ^ 3 := by nlinarith
    have hsup0 : Finset.univ.sup (fun _ : Fin n → ZMod 2 ↦ (0 : ℕ)) = 0 := by simp
    have hround : ∀ st : ValidBasisState n,
        (step2Round n (step2Copies n) st).timeCost ≤ 30000 * n ^ 3 := by
      intro st
      unfold step2Round
      have hsamp : (sampleRandomMaxStabilizer n).timeCost ≤ 41 * n ^ 3 := by
        refine (timeCost_sampleRandomMaxStabilizer_le n).trans ?_
        have h1 : 14 * n ^ 2 + 2 * n + 25 ≤ 41 * n ^ 2 := by nlinarith
        nlinarith
      refine (SingleCopyAlgo.timeCost_bind_le _ _ (T := 29950 * n ^ 3) fun T ↦ ?_).trans (by omega)
      have hmeas1 : (SingleCopyAlgo.measureClifford T.circuit 0 fun y ↦ .done y 0).timeCost ≤
          13 * n ^ 2 := by
        simp only [SingleCopyAlgo.timeCost_measureClifford, SingleCopyAlgo.timeCost_done, zero_add,
          hsup0, add_zero]
        have hlen : T.circuit.length ≤ 12 * n ^ 2 :=
          T.circuit_length_le.trans (by nlinarith)
        omega
      have hrep : (SingleCopyAlgo.replicate (step2Copies n)
          (SingleCopyAlgo.measureClifford T.circuit 0 fun y ↦ .done y 0)).timeCost ≤
          18200 * n ^ 3 := by
        refine (SingleCopyAlgo.timeCost_replicate_le _ _).trans ?_
        have hm_le : step2Copies n ≤ 1400 * n := by simp only [step2Copies]; omega
        calc step2Copies n *
              (SingleCopyAlgo.measureClifford T.circuit 0 fun y ↦ .done y 0).timeCost
            ≤ (1400 * n) * (13 * n ^ 2) := Nat.mul_le_mul hm_le hmeas1
          _ = 18200 * n ^ 3 := by ring
      have hops : step2Copies n * (n + 1) ^ 2 + 5 * n ^ 3 ≤ 10000 * n ^ 3 := by
        have hm_le : step2Copies n ≤ 1400 * n := by simp only [step2Copies]; omega
        have hnp1 : (n + 1) ^ 2 ≤ 4 * n ^ 2 := by nlinarith
        have hmul : step2Copies n * (n + 1) ^ 2 ≤ 5600 * n ^ 3 := by
          calc step2Copies n * (n + 1) ^ 2 ≤ (1400 * n) * (4 * n ^ 2) := Nat.mul_le_mul hm_le hnp1
            _ = 5600 * n ^ 3 := by ring
        omega
      refine (SingleCopyAlgo.timeCost_bind_le _ _ (T := 10000 * n ^ 3) fun _ ↦ by
        simpa using hops).trans (by omega)
    have hiter := timeCost_iterateAlgo_le (step2Rounds n t) (step2Round n (step2Copies n)) hround
      ⟨SympBasisState.empty n, SympBasisState.valid_empty n⟩
    have hstep4 : ∀ st : ValidBasisState n,
        (step3And4 n (step4Copies n ε) (step4Copies_pos n ε) st).timeCost ≤
          100 * n ^ 3 + 41 * step4Copies n ε * n ^ 2 := by
      intro st
      unfold step3And4
      by_cases hk : st.1.gens.length ≤ n
      · rw [dite_eq_left hk]
        dsimp only
        split_ifs with hchk
        · rw [SingleCopyAlgo.timeCost_addTime]
          let gB : Fin st.1.gens.length → PauliOp (Fin n) := fun i ↦ st.1.gens.get i
          let dec := decodingCircuitOfGenerators hk gB
          have hdec_ops : dec.ops ≤ 50 * n ^ 3 :=
            (decodingCircuitOfGenerators_ops_le hk gB).trans (by
              have h1 : st.1.gens.length * (14 * n ^ 2) ≤ n * (14 * n ^ 2) :=
                Nat.mul_le_mul_right _ hk
              nlinarith)
          have hdec_len : dec.val.length ≤ 36 * n ^ 2 :=
            (decodingCircuitOfGenerators_length_le hk gB).trans (by
              have h1 : st.1.gens.length * (3 * n + 9) ≤ n * (3 * n + 9) :=
                Nat.mul_le_mul_right _ hk
              nlinarith)
          have hmeas1 : (SingleCopyAlgo.measureClifford dec.val 0 fun y ↦ .done y 0).timeCost ≤
              37 * n ^ 2 := by
            simp only [SingleCopyAlgo.timeCost_measureClifford, SingleCopyAlgo.timeCost_done,
              zero_add, hsup0, add_zero]
            omega
          have hrep : (SingleCopyAlgo.replicate (step4Copies n ε)
              (SingleCopyAlgo.measureClifford dec.val 0 fun y ↦ .done y 0)).timeCost ≤
              37 * step4Copies n ε * n ^ 2 := by
            refine (SingleCopyAlgo.timeCost_replicate_le _ _).trans ?_
            calc step4Copies n ε *
                  (SingleCopyAlgo.measureClifford dec.val 0 fun y ↦ .done y 0).timeCost
                ≤ step4Copies n ε * (37 * n ^ 2) := Nat.mul_le_mul_left _ hmeas1
              _ = 37 * step4Copies n ε * n ^ 2 := by ring
          have hpost : step4Copies n ε * (n + 1) ^ 2 + n ^ 3 ≤
              4 * step4Copies n ε * n ^ 2 + n ^ 3 := by
            have hnp1 : (n + 1) ^ 2 ≤ 4 * n ^ 2 := by nlinarith
            have hmul : step4Copies n ε * (n + 1) ^ 2 ≤ 4 * step4Copies n ε * n ^ 2 := by
              calc step4Copies n ε * (n + 1) ^ 2 ≤ step4Copies n ε * (4 * n ^ 2) :=
                    Nat.mul_le_mul_left _ hnp1
                _ = 4 * step4Copies n ε * n ^ 2 := by ring
            omega
          have hbind : ((SingleCopyAlgo.replicate (step4Copies n ε)
              (SingleCopyAlgo.measureClifford dec.val 0 fun y ↦ .done y 0)).bind fun Y ↦
                SingleCopyAlgo.done (buildOutputFromAffineSols hk (step4Copies_pos n ε)
                  (canonicalGens hk dec.val) (canonicalGens_sq hk dec.val)
                  (canonicalGens_comm hk dec.val) (canonicalGens_indep hk dec.val)
                  (fun i t ↦ Y i (Fin.castLE hk t)))
                  (step4Copies n ε * (n + 1) ^ 2 + n ^ 3)).timeCost ≤
              (SingleCopyAlgo.replicate (step4Copies n ε)
                (SingleCopyAlgo.measureClifford dec.val 0 fun y ↦ .done y 0)).timeCost +
                (4 * step4Copies n ε * n ^ 2 + n ^ 3) :=
            SingleCopyAlgo.timeCost_bind_le _ _ fun _ ↦ by
              simpa [SingleCopyAlgo.timeCost_done] using hpost
          have h41 : 37 * step4Copies n ε * n ^ 2 + 4 * step4Copies n ε * n ^ 2 =
              41 * step4Copies n ε * n ^ 2 := by ring
          exact (Nat.add_le_add_left hbind _).trans
            (by dsimp only [dec, gB] at hdec_ops hrep ⊢; omega)
        · simp only [SingleCopyAlgo.timeCost_done]; omega
      · rw [dite_eq_right hk]; simp only [SingleCopyAlgo.timeCost_done]; omega
    have htot_nat :
        ((iterateAlgo (step2Rounds n t) (step2Round n (step2Copies n))
          ⟨SympBasisState.empty n, SympBasisState.valid_empty n⟩).bind
            fun st ↦ step3And4 n (step4Copies n ε) (step4Copies_pos n ε) st).timeCost ≤
          step2Rounds n t * (30000 * n ^ 3) + (100 * n ^ 3 + 41 * step4Copies n ε * n ^ 2) :=
      (SingleCopyAlgo.timeCost_bind_le _ _ hstep4).trans (Nat.add_le_add_right hiter _)
    have htot_R :
        ((step2Rounds n t * (30000 * n ^ 3) +
            (100 * n ^ 3 + 41 * step4Copies n ε * n ^ 2) : ℕ) : ℝ) ≤
          1500000 * ((n : ℝ) ^ 4 * (2 : ℝ) ^ t + (n : ℝ) ^ 4 / ε ^ 2) := by
      have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h2t : (1 : ℝ) ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
      have hm'_le := step4Copies_le_real (t := t) hn hε
      have h1 : ((step2Rounds n t * (30000 * n ^ 3) : ℕ) : ℝ) =
          1080000 * ((n : ℝ) ^ 4 * (2 : ℝ) ^ t) := by
        simp only [step2Rounds]; push_cast; ring
      have h2 : ((100 * n ^ 3 : ℕ) : ℝ) ≤ 100 * ((n : ℝ) ^ 4 * (2 : ℝ) ^ t) := by
        have hn34 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := pow_le_pow_right₀ hnR (by norm_num)
        push_cast
        have hpow_nn : (0 : ℝ) ≤ (n : ℝ) ^ 4 := by positivity
        nlinarith
      have h3 : ((41 * step4Copies n ε * n ^ 2 : ℕ) : ℝ) ≤
          820 * ((n : ℝ) ^ 4 * (2 : ℝ) ^ t) + 246 * ((n : ℝ) ^ 4 / ε ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_right hm'_le
          (show (0 : ℝ) ≤ 41 * (n : ℝ) ^ 2 by positivity)
        have hrew : (20 * (n : ℝ) ^ 2 * (2 : ℝ) ^ t + 6 * (n : ℝ) ^ 2 / ε ^ 2) *
            (41 * (n : ℝ) ^ 2) =
            820 * ((n : ℝ) ^ 4 * (2 : ℝ) ^ t) + 246 * ((n : ℝ) ^ 4 / ε ^ 2) := by ring
        have hlhs : ((41 * step4Copies n ε * n ^ 2 : ℕ) : ℝ) =
            (step4Copies n ε : ℝ) * (41 * (n : ℝ) ^ 2) := by push_cast; ring
        linarith
      rw [Nat.cast_add, Nat.cast_add]
      have hnn1 : (0 : ℝ) ≤ (n : ℝ) ^ 4 * (2 : ℝ) ^ t := by positivity
      have hnn2 : (0 : ℝ) ≤ (n : ℝ) ^ 4 / ε ^ 2 := by positivity
      linarith
    exact (Nat.cast_le.mpr htot_nat).trans htot_R

end

end Papers.arxiv_2308_07014
