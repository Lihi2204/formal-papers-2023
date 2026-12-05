module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Yan, George Shao, Dennis Song, Mason
   Song, Yaochu Jin, "HE-DKSAP: Privacy-Preserving Stealth Address Protocol via Additively
   Homomorphic Encryption", arXiv:2312.10698, https://arxiv.org/abs/2312.10698. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.LWE.Basic
public import Papers.arxiv_2312_10698.BFV
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# Lattice-Based Security Analysis of FHE-DKSAP (`arXiv:2312.10698`, §VI.B.4)

This module formalizes the lattice-based CPA security analysis in Section VI.B.4 of
`main.tex` (Equations (19)–(20), lines 683–697):

* **Equation (20) algebraic identity (`lwe_scaled_form_eq`, `lwe_scaled_vec_eq`)**:
  for any commutative ring `R` and unit `p : Rˣ`, `P = p • Rmat - A * S` satisfies
  `p⁻¹ • P = Rmat + (-p⁻¹ • A) * S`.
* **Single-column and multi-column scaled-LWE reductions (`lwe_scaled_vector_advantage_eq`,
  `lwe_scaled_matrix_advantage_le`)**: exact reduction from `(A, p • r - A *ᵥ s)` to
  `LWE.advantage`, and an `l`-step hybrid reduction for `l`-column matrices `P = p • R - A * S`
  via `Game.advantage_hybrid_le_sum` with explicit `ProbComp` samplers.
* **Ring-LWE IND-CPA security of BFV & FHE-DKSAP-BFV (`bfv_hop1_advantage_eq_rlwe`,
  `bfv_hop2_advantage_eq_rlwe`, `bfv_cpa_advantage_le_rlwe`,
  `fheDKSAP_bfv_two_ciphertext_cpa_le_rlwe`)**: exact two-hop reduction from BFV single- and
  two-ciphertext CPA distinguishing over `Negacyclic (ZMod q) n` to rank-`(1 × 1)` and
  rank-`(2 × 1)` Ring-LWE advantages.
-/

public section

namespace Papers.arxiv_2312_10698

open Cslib Cslib.Crypto Cslib.Probability
open scoped _root_.Matrix NNReal ENNReal

/-! ### Section VI.B.4 (Part 2a): LWE Scaled-Matrix Reduction (Equations (19)–(20)) -/

/-- **Equation (20) algebraic identity (`main.tex`, lines 691–695)**:
for any commutative ring `R`, unit `p : Rˣ`, and matrices `A, S, Rmat` over `R`, setting
`P = p • Rmat - A * S` gives `p⁻¹ • P = Rmat + (-p⁻¹ • A) * S`. -/
theorem lwe_scaled_form_eq {R : Type*} [CommRing R] {m n l : ℕ} (p : Rˣ)
    (A : Matrix (Fin m) (Fin n) R) (S : Matrix (Fin n) (Fin l) R)
    (Rmat : Matrix (Fin m) (Fin l) R) :
    ((p⁻¹ : Rˣ) : R) • ((p : R) • Rmat - A * S) =
      Rmat + (-((p⁻¹ : Rˣ) : R) • A) * S := by
  rw [smul_sub, smul_smul, Units.inv_mul, one_smul, sub_eq_add_neg, neg_smul, Matrix.neg_mul,
    Matrix.smul_mul]

/-- Vector specialization of Equation (20) (`l = 1`):
`p⁻¹ • (p • r - A *ᵥ s) = (-p⁻¹ • A) *ᵥ s + r`. -/
theorem lwe_scaled_vec_eq {R : Type*} [CommRing R] {m n : ℕ} (p : Rˣ)
    (A : Matrix (Fin m) (Fin n) R) (s : Fin n → R) (r : Fin m → R) :
    ((p⁻¹ : Rˣ) : R) • ((p : R) • r - A *ᵥ s) =
      (-((p⁻¹ : Rˣ) : R) • A) *ᵥ s + r := by
  rw [smul_sub, smul_smul, Units.inv_mul, one_smul, sub_eq_add_neg, neg_smul, Matrix.neg_mulVec,
    Matrix.smul_mulVec, add_comm]

/-- Scaling by a unit `u : Rˣ` on `α → R` is a bijection. -/
private def smulUnitEquiv {α R : Type*} [CommRing R] (u : Rˣ) : (α → R) ≃ (α → R) where
  toFun v := (u : R) • v
  invFun v := ((u⁻¹ : Rˣ) : R) • v
  left_inv v := by ext i; simp
  right_inv v := by ext i; simp

/-- Scaling a matrix by a unit `u : Rˣ` is a bijection. -/
private def smulUnitMatrixEquiv {m n : ℕ} {R : Type*} [CommRing R] (u : Rˣ) :
    Matrix (Fin m) (Fin n) R ≃ Matrix (Fin m) (Fin n) R where
  toFun M := (u : R) • M
  invFun M := ((u⁻¹ : Rˣ) : R) • M
  left_inv M := by ext i j; simp
  right_inv M := by ext i j; simp

/-- **Section VI.B.4 Proof (Single-column Equation (20) exact LWE reduction)**
(`main.tex`, lines 690–697):
over any finite commutative ring `R` (in particular `ZMod q`) and unit `p : Rˣ` (coprime to
`q`), the distinguishing advantage between `(A, p • r - A *ᵥ s)` and uniform `(A, u)` equals
`LWE.advantage secretLaw errorLaw (fun A' P' => D ((-(p : R)) • A') ((p : R) • P'))`
identically. -/
theorem lwe_scaled_vector_advantage_eq {R : Type} [CommRing R] [Fintype R] {m n : ℕ}
    (p : Rˣ) (secretLaw : PMF (Fin n → R)) (errorLaw : PMF (Fin m → R))
    (D : Matrix (Fin m) (Fin n) R → (Fin m → R) → ProbComp Bool) :
    Game.advantage
      (secretLaw.bind fun s => errorLaw.bind fun r =>
        (PMF.uniformOfFintype (Matrix (Fin m) (Fin n) R)).bind fun A =>
          ProbComp.eval (D A ((p : R) • r - A *ᵥ s)))
      ((PMF.uniformOfFintype (Matrix (Fin m) (Fin n) R)).bind fun A =>
        (PMF.uniformOfFintype (Fin m → R)).bind fun u => ProbComp.eval (D A u)) =
      LWE.advantage secretLaw errorLaw
        (fun A' P' => D ((-(p : R)) • A') ((p : R) • P')) := by
  have hReal :
      (secretLaw.bind fun s => errorLaw.bind fun r =>
        (PMF.uniformOfFintype (Matrix (Fin m) (Fin n) R)).bind fun A =>
          ProbComp.eval (D A ((p : R) • r - A *ᵥ s))) =
      LWE.realGame secretLaw errorLaw
        (fun A' P' => D ((-(p : R)) • A') ((p : R) • P')) := by
    simp only [LWE.realGame, LWE.eval_realExperiment, PMF.monad_bind_eq_bind]
    refine congrArg _ (funext fun s => congrArg _ (funext fun r => ?_))
    symm
    refine Probability.PMF.uniformOfFintype_bind_bijective
      (smulUnitMatrixEquiv (m := m) (n := n) (-p)).bijective fun A' => ?_
    have hA : (-(p : R)) • A' = smulUnitMatrixEquiv (-p) A' := rfl
    have hP : (p : R) • (A' *ᵥ s + r) =
        (p : R) • r - (smulUnitMatrixEquiv (-p) A') *ᵥ s := by
      change (p : R) • (A' *ᵥ s + r) = (p : R) • r - (((-p : Rˣ) : R) • A') *ᵥ s
      rw [Units.val_neg, neg_smul, Matrix.neg_mulVec, Matrix.smul_mulVec, sub_neg_eq_add,
        smul_add, add_comm]
    rw [hA, hP]
  have hRand :
      ((PMF.uniformOfFintype (Matrix (Fin m) (Fin n) R)).bind fun A =>
        (PMF.uniformOfFintype (Fin m → R)).bind fun u => ProbComp.eval (D A u)) =
      LWE.randomGame (fun A' P' => D ((-(p : R)) • A') ((p : R) • P')) := by
    simp only [LWE.randomGame, LWE.eval_randomExperiment]
    symm
    refine Probability.PMF.uniformOfFintype_bind_bijective
      (smulUnitMatrixEquiv (m := m) (n := n) (-p)).bijective fun A' => ?_
    refine Probability.PMF.uniformOfFintype_bind_bijective
      (smulUnitEquiv (α := Fin m) p).bijective fun P' => ?_
    rfl
  rw [LWE.advantage, hReal, hRand]

/-- Sample `l` independent values in `ProbComp` indexed by `Fin l`. -/
@[expose] noncomputable def sampleFin {α : Type} :
    ∀ {l : ℕ}, (Fin l → ProbComp α) → ProbComp (Fin l → α)
  | 0, _ => pure Fin.elim0
  | _ + 1, f => do
      let x ← f 0
      let xs ← sampleFin (fun j => f j.succ)
      return Fin.cons x xs

/-- Evaluating `sampleFin f` produces the independent product law `PMF.pi`. -/
theorem eval_sampleFin {α : Type} [Finite α] :
    ∀ {l : ℕ} (f : Fin l → ProbComp α),
      ProbComp.eval (sampleFin f) = PMF.pi fun i => ProbComp.eval (f i)
  | 0, f => by
      ext g
      have hg : g = Fin.elim0 := funext fun i => Fin.elim0 i
      subst hg
      simp [sampleFin]
  | l + 1, f => by
      classical
      ext g
      simp only [sampleFin, ProbComp.eval_bind, ProbComp.eval_pure, eval_sampleFin,
        PMF.bind_apply, PMF.pi_apply, PMF.pure_apply, Fin.prod_univ_succ]
      have hinner : ∀ x : α,
          (∑' xs : Fin l → α,
            if g = Fin.cons x xs then ∏ i : Fin l, ProbComp.eval (f i.succ) (xs i) else 0) =
            if x = g 0 then ∏ i : Fin l, ProbComp.eval (f i.succ) (g i.succ) else 0 := by
        intro x
        by_cases hx : x = g 0
        · subst hx
          have hiff : ∀ xs : Fin l → α, (g = Fin.cons (g 0) xs) ↔ xs = fun i => g i.succ := by
            intro xs
            constructor
            · intro h
              funext i
              have := congrFun h i.succ
              simpa using this.symm
            · intro h
              subst h
              exact (Fin.cons_self_tail g).symm
          simp_rw [hiff]
          simp
        · simp only [hx, ↓reduceIte]
          have hzero : ∀ xs : Fin l → α,
              (if g = Fin.cons x xs then
                ∏ i : Fin l, ProbComp.eval (f i.succ) (xs i) else 0) = 0 := by
            intro xs
            have hne : g ≠ Fin.cons x xs := fun h => hx (by simpa using (congrFun h 0).symm)
            simp [hne]
          simp [hzero]
      simp [hinner]

/-- Multi-column scaled-LWE hybrid game (`main.tex`, lines 691–696): for `k ≤ l`, columns `< k`
are uniform in `Fin m → R` and columns `≥ k` are real scaled-LWE samples `p • r - A *ᵥ s` drawn
using `secretComp` and `errorComp`. -/
@[expose] noncomputable def scaledMatrixHybridGame {R : Type} [CommRing R] [Fintype R]
    {m n l : ℕ} (p : Rˣ) (secretComp : ProbComp (Fin n → R)) (errorComp : ProbComp (Fin m → R))
    (D : Matrix (Fin m) (Fin n) R → (Fin l → Fin m → R) → ProbComp Bool) (k : ℕ) : Game :=
  (PMF.uniformOfFintype (Matrix (Fin m) (Fin n) R)).bind fun A =>
    (PMF.pi fun j : Fin l =>
      if j.val < k then PMF.uniformOfFintype (Fin m → R)
      else (ProbComp.eval secretComp).bind fun s => (ProbComp.eval errorComp).bind fun r =>
        PMF.pure ((p : R) • r - A *ᵥ s)).bind fun cols =>
      ProbComp.eval (D A cols)

/-- Single-column `ProbComp` LWE distinguisher for hop `i < l` of `scaledMatrixHybridGame`:
embeds the rescaled challenge column `p • P'` at index `i`, draws uniform columns `< i`, and
draws real scaled-LWE columns `> i` using `secretComp` and `errorComp`. -/
@[expose] noncomputable def scaledMatrixHopDist {R : Type} [CommRing R] [Fintype R]
    {m n l : ℕ} (p : Rˣ) (secretComp : ProbComp (Fin n → R)) (errorComp : ProbComp (Fin m → R))
    (D : Matrix (Fin m) (Fin n) R → (Fin l → Fin m → R) → ProbComp Bool)
    (i : Fin l) (A' : Matrix (Fin m) (Fin n) R) (P' : Fin m → R) : ProbComp Bool := do
  let A := (-(p : R)) • A'
  let colI := (p : R) • P'
  let cols ← sampleFin fun j : Fin l =>
    if j.val < i.val then ProbComp.uniform (Fin m → R)
    else if j = i then pure colI
    else do
      let s ← secretComp
      let r ← errorComp
      return (p : R) • r - A *ᵥ s
  D A cols

/-- Helper: rewriting a single coordinate `i` of a product `PMF.pi` pulls out that coordinate's
draw via `PMF.bind`. -/
private theorem pmf_pi_update_eq_bind {α : Type*} {β : α → Type*} [Fintype α] [DecidableEq α]
    [∀ a, Finite (β a)]
    (f : (a : α) → PMF (β a)) (i : α) (q : PMF (β i)) :
    PMF.pi (Function.update f i q) =
      q.bind fun x => PMF.pi (Function.update f i (PMF.pure x)) := by
  classical
  ext g
  simp only [PMF.pi_apply, PMF.bind_apply]
  have hterm : ∀ x : β i,
      q x * ∏ a : α, Function.update f i (PMF.pure x) a (g a) =
        if x = g i then q (g i) * ∏ a ∈ Finset.univ.erase i, f a (g a) else 0 := by
    intro x
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self,
      PMF.pure_apply]
    by_cases hx : x = g i
    · subst hx
      simp only [↓reduceIte, one_mul]
      congr 1
      refine Finset.prod_congr rfl fun a ha => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase ha)]
    · have hne : g i ≠ x := Ne.symm hx
      simp [hx, hne]
  simp_rw [hterm, tsum_ite_eq]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun a ha => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase ha)]

/-- **Section VI.B.4 Proof (Multi-column Matrix Equation (20) Hybrid LWE Reduction)**
(`main.tex`, lines 690–697):
for `P = p • R - A * S` with `l` independent columns, the distinguishing advantage between all
`l` real scaled-LWE columns (`k = 0`) and `l` uniform columns (`k = l`) is at most the sum of
`l` single-column `LWE.advantage` terms. -/
theorem lwe_scaled_matrix_advantage_le {R : Type} [CommRing R] [Fintype R] {m n l : ℕ}
    (p : Rˣ) (secretComp : ProbComp (Fin n → R)) (errorComp : ProbComp (Fin m → R))
    (D : Matrix (Fin m) (Fin n) R → (Fin l → Fin m → R) → ProbComp Bool) :
    Game.advantage
      (scaledMatrixHybridGame p secretComp errorComp D 0)
      (scaledMatrixHybridGame p secretComp errorComp D l) ≤
      ∑ i : Fin l, LWE.advantage (ProbComp.eval secretComp) (ProbComp.eval errorComp)
        (scaledMatrixHopDist p secretComp errorComp D i) := by
  have hStep : ∀ k (hk : k < l),
      Game.advantage
        (scaledMatrixHybridGame p secretComp errorComp D k)
        (scaledMatrixHybridGame p secretComp errorComp D (k + 1)) =
        LWE.advantage (ProbComp.eval secretComp) (ProbComp.eval errorComp)
          (scaledMatrixHopDist p secretComp errorComp D ⟨k, hk⟩) := by
    intro k hk
    let i : Fin l := ⟨k, hk⟩
    let Dcol : Matrix (Fin m) (Fin n) R → (Fin m → R) → ProbComp Bool := fun A colI => do
      let cols ← sampleFin fun j : Fin l =>
        if j.val < i.val then ProbComp.uniform (Fin m → R)
        else if j = i then pure colI
        else do
          let s ← secretComp
          let r ← errorComp
          return (p : R) • r - A *ᵥ s
      D A cols
    have hDcolEval (A : Matrix (Fin m) (Fin n) R) (colI : Fin m → R) :
        ProbComp.eval (Dcol A colI) =
          (PMF.pi fun j : Fin l =>
            if j.val < i.val then PMF.uniformOfFintype (Fin m → R)
            else if j = i then PMF.pure colI
            else (ProbComp.eval secretComp).bind fun s =>
              (ProbComp.eval errorComp).bind fun r =>
                PMF.pure ((p : R) • r - A *ᵥ s)).bind fun cols =>
            ProbComp.eval (D A cols) := by
      simp only [Dcol, ProbComp.eval_bind, eval_sampleFin]
      refine congrArg (fun μ : PMF (Fin l → Fin m → R) => μ.bind fun cols =>
        ProbComp.eval (D A cols)) ?_
      congr 1
      funext j
      split_ifs
      · simp only [ProbComp.eval_uniform]
      · simp only [ProbComp.eval_pure]
      · simp only [ProbComp.eval_bind, ProbComp.eval_pure]
    have hDcol : scaledMatrixHopDist p secretComp errorComp D i =
        fun A' P' => Dcol ((-(p : R)) • A') ((p : R) • P') := rfl
    rw [hDcol]
    rw [← lwe_scaled_vector_advantage_eq p (ProbComp.eval secretComp)
      (ProbComp.eval errorComp) Dcol]
    have hLeft : scaledMatrixHybridGame p secretComp errorComp D k =
        ((ProbComp.eval secretComp).bind fun s => (ProbComp.eval errorComp).bind fun r =>
          (PMF.uniformOfFintype (Matrix (Fin m) (Fin n) R)).bind fun A =>
            ProbComp.eval (Dcol A ((p : R) • r - A *ᵥ s))) := by
      rw [PMF.bind_comm (ProbComp.eval secretComp)]
      conv_rhs =>
        arg 2; ext r
        rw [PMF.bind_comm]
      rw [PMF.bind_comm (ProbComp.eval errorComp)]
      unfold scaledMatrixHybridGame
      refine congrArg _ (funext fun A => ?_)
      let base : Fin l → PMF (Fin m → R) := fun j =>
        if j.val < k then PMF.uniformOfFintype (Fin m → R)
        else (ProbComp.eval secretComp).bind fun s =>
          (ProbComp.eval errorComp).bind fun r =>
            PMF.pure ((p : R) • r - A *ᵥ s)
      have hupd : base = Function.update base i
          ((ProbComp.eval secretComp).bind fun s =>
            (ProbComp.eval errorComp).bind fun r => PMF.pure ((p : R) • r - A *ᵥ s)) := by
        funext j
        by_cases hj : j = i
        · subst hj; simp [base, i]
        · rw [Function.update_of_ne hj]
      have hpi := pmf_pi_update_eq_bind base i
        ((ProbComp.eval secretComp).bind fun s =>
          (ProbComp.eval errorComp).bind fun r => PMF.pure ((p : R) • r - A *ᵥ s))
      rw [← hupd] at hpi
      rw [hpi]
      simp_rw [hDcolEval]
      simp only [PMF.bind_bind, PMF.pure_bind]
      rw [PMF.bind_comm (ProbComp.eval secretComp)]
      refine congrArg _ (funext fun r => congrArg _ (funext fun s => ?_))
      refine congrArg (fun μ : PMF (Fin l → Fin m → R) => μ.bind fun cols =>
        ProbComp.eval (D A cols)) ?_
      congr 1
      funext j
      by_cases hj : j = i
      · subst hj; simp [i]
      · rw [Function.update_of_ne hj]
        simp only [base, hj, ↓reduceIte, i]
    have hRight : scaledMatrixHybridGame p secretComp errorComp D (k + 1) =
        ((PMF.uniformOfFintype (Matrix (Fin m) (Fin n) R)).bind fun A =>
          (PMF.uniformOfFintype (Fin m → R)).bind fun u => ProbComp.eval (Dcol A u)) := by
      unfold scaledMatrixHybridGame
      refine congrArg _ (funext fun A => ?_)
      let base : Fin l → PMF (Fin m → R) := fun j =>
        if j.val < k then PMF.uniformOfFintype (Fin m → R)
        else (ProbComp.eval secretComp).bind fun s =>
          (ProbComp.eval errorComp).bind fun r =>
            PMF.pure ((p : R) • r - A *ᵥ s)
      have hupd : (fun j : Fin l =>
          if j.val < k + 1 then PMF.uniformOfFintype (Fin m → R)
          else (ProbComp.eval secretComp).bind fun s =>
            (ProbComp.eval errorComp).bind fun r =>
              PMF.pure ((p : R) • r - A *ᵥ s)) =
          Function.update base i (PMF.uniformOfFintype (Fin m → R)) := by
        funext j
        by_cases hj : j = i
        · subst hj; simp [i]
        · rw [Function.update_of_ne hj]
          have hne : j.val ≠ k := fun h => hj (Fin.ext h)
          have hiff : j.val < k + 1 ↔ j.val < k := by omega
          simp only [base, hiff]
      rw [hupd, pmf_pi_update_eq_bind]
      simp_rw [hDcolEval]
      simp only [PMF.bind_bind]
      refine congrArg _ (funext fun u => ?_)
      refine congrArg (fun μ : PMF (Fin l → Fin m → R) => μ.bind fun cols =>
        ProbComp.eval (D A cols)) ?_
      congr 1
      funext j
      by_cases hj : j = i
      · subst hj; simp [i]
      · rw [Function.update_of_ne hj]
        simp only [base, hj, ↓reduceIte, i]
    rw [hLeft, hRight]
  refine (Game.advantage_hybrid_le_sum
    (scaledMatrixHybridGame p secretComp errorComp D) l).trans ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_le_sum fun i _ => le_of_eq (hStep i.val i.isLt)

/-! ### Section VI.B.4 (Part 2b): Ring-LWE IND-CPA Security of BFV & FHE-DKSAP-BFV -/

/-- BFV encryption view `(pk, ct)` over `Negacyclic (ZMod q) n` for plaintext polynomial `m`,
secret distribution `secretLaw`, keygen error distribution `keyErrLaw`, and `ProbComp`
samplers `ephemComp`, `encErr0Comp`, `encErr1Comp`. -/
@[expose] noncomputable def bfvEncryptionView {n q : ℕ} [NeZero q] (t : ℕ)
    (secretLaw keyErrLaw : PMF (Negacyclic (ZMod q) n))
    (ephemComp encErr0Comp encErr1Comp : ProbComp (Negacyclic (ZMod q) n))
    (m : Negacyclic (ZMod q) n) : PMF (BFVPublicKey n q × BFVCiphertext n q) := do
  let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) n)
  let s ← secretLaw
  let e ← keyErrLaw
  let pk := bfvKeyGen a s e
  let u ← ProbComp.eval ephemComp
  let e₀ ← ProbComp.eval encErr0Comp
  let e₁ ← ProbComp.eval encErr1Comp
  return (pk, bfvEncrypt t pk u e₀ e₁ m)

/-- Hybrid BFV encryption view replacing the honest public key with a uniform pair `(a, b)`. -/
@[expose] noncomputable def bfvUniformPKView {n q : ℕ} [NeZero q] (t : ℕ)
    (ephemComp encErr0Comp encErr1Comp : ProbComp (Negacyclic (ZMod q) n))
    (m : Negacyclic (ZMod q) n) : PMF (BFVPublicKey n q × BFVCiphertext n q) := do
  let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) n)
  let b ← PMF.uniformOfFintype (Negacyclic (ZMod q) n)
  let pk : BFVPublicKey n q := ⟨a, b⟩
  let u ← ProbComp.eval ephemComp
  let e₀ ← ProbComp.eval encErr0Comp
  let e₁ ← ProbComp.eval encErr1Comp
  return (pk, bfvEncrypt t pk u e₀ e₁ m)

/-- Ideal uniform BFV view `(pk, ct)` completely independent of the plaintext `m`. -/
@[expose] noncomputable def bfvIdealUniformView {n q : ℕ} [NeZero q] :
    PMF (BFVPublicKey n q × BFVCiphertext n q) := do
  let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) n)
  let b ← PMF.uniformOfFintype (Negacyclic (ZMod q) n)
  let c₀ ← PMF.uniformOfFintype (Negacyclic (ZMod q) n)
  let c₁ ← PMF.uniformOfFintype (Negacyclic (ZMod q) n)
  return (⟨a, b⟩, ⟨c₀, c₁⟩)

/-- Helper lifting a single-polynomial distribution on `Negacyclic (ZMod q) n` to a `Fin 1`
vector law for rank-1 `LWE.advantage`. -/
@[expose] noncomputable def liftFin1Law {n q : ℕ}
    (μ : PMF (Negacyclic (ZMod q) n)) : PMF (Fin 1 → Negacyclic (ZMod q) n) :=
  μ.map fun x _ => x

/-- Helper pairing two polynomial distributions on `Negacyclic (ZMod q) n` into a `Fin 2` error
vector law for `(2 × 1)` rank-1 RLWE. -/
@[expose] noncomputable def pairFin2Law {n q : ℕ}
    (μ₀ μ₁ : PMF (Negacyclic (ZMod q) n)) : PMF (Fin 2 → Negacyclic (ZMod q) n) :=
  μ₀.bind fun e₀ => μ₁.map fun e₁ => ![e₀, e₁]

/-- Rank-`(1 × 1)` Ring-LWE distinguisher for Hop 1 (honest BFV public key vs uniform public
key). -/
@[expose] noncomputable def bfvKeyGenRLWEDist {n q : ℕ} (t : ℕ)
    (ephemComp encErr0Comp encErr1Comp : ProbComp (Negacyclic (ZMod q) n))
    (m : Negacyclic (ZMod q) n)
    (D : BFVPublicKey n q → BFVCiphertext n q → ProbComp Bool)
    (A : Matrix (Fin 1) (Fin 1) (Negacyclic (ZMod q) n))
    (y : Fin 1 → Negacyclic (ZMod q) n) : ProbComp Bool := do
  let pk : BFVPublicKey n q := ⟨A 0 0, -(y 0)⟩
  let u ← ephemComp
  let e₀ ← encErr0Comp
  let e₁ ← encErr1Comp
  D pk (bfvEncrypt t pk u e₀ e₁ m)

/-- Rank-`(2 × 1)` Ring-LWE distinguisher for Hop 2 (BFV encryption under uniform public key vs
uniform ciphertext). -/
@[expose] noncomputable def bfvEncryptRLWEDist {n q : ℕ} (t : ℕ)
    (m : Negacyclic (ZMod q) n)
    (D : BFVPublicKey n q → BFVCiphertext n q → ProbComp Bool)
    (A : Matrix (Fin 2) (Fin 1) (Negacyclic (ZMod q) n))
    (y : Fin 2 → Negacyclic (ZMod q) n) : ProbComp Bool :=
  D ⟨A 0 0, A 1 0⟩ ⟨y 0, y 1 + bfvDelta q t • m⟩

/-- Equivalence identifying `Matrix (Fin 1) (Fin 1) α` with `α`. -/
private def mat11Equiv (α : Type*) : Matrix (Fin 1) (Fin 1) α ≃ α where
  toFun M := M 0 0
  invFun a := fun _ _ => a
  left_inv M := by ext i j; fin_cases i; fin_cases j; rfl
  right_inv _ := rfl

/-- Equivalence identifying `Fin 1 → α` with `α`. -/
private def fin1Equiv (α : Type*) : (Fin 1 → α) ≃ α where
  toFun v := v 0
  invFun a := fun _ => a
  left_inv v := by ext i; fin_cases i; rfl
  right_inv _ := rfl

/-- Equivalence identifying `Matrix (Fin 2) (Fin 1) α` with `α × α`. -/
private def mat21Equiv (α : Type*) : Matrix (Fin 2) (Fin 1) α ≃ α × α where
  toFun M := (M 0 0, M 1 0)
  invFun p := fun i _ => if i = 0 then p.1 else p.2
  left_inv M := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  right_inv _ := rfl

/-- Equivalence identifying `Fin 2 → α` with `α × α`. -/
private def fin2Equiv (α : Type*) : (Fin 2 → α) ≃ α × α where
  toFun v := (v 0, v 1)
  invFun p := ![p.1, p.2]
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl

/-- Helper: two independent uniform draws from `α` equal one uniform draw from `α × α`. -/
private theorem uniform_bind_uniform_eq_prod {α β : Type*} [Fintype α] [Nonempty α]
    (f : α → α → PMF β) :
    ((PMF.uniformOfFintype α).bind fun a => (PMF.uniformOfFintype α).bind fun b => f a b) =
      (PMF.uniformOfFintype (α × α)).bind fun p => f p.1 p.2 := by
  rw [← PMF.uniformOfFintype_prod, PMF.bind_bind]
  congr 1 with a
  simp only [PMF.bind_map, Function.comp_def]

/-- **Hop 1 of BFV IND-CPA security**: replacing the honest BFV public key with a uniform pair
`(a, b)` has distinguishing advantage equal to the `(1 × 1)` Ring-LWE advantage over
`Negacyclic (ZMod q) n`. -/
theorem bfv_hop1_advantage_eq_rlwe {n q : ℕ} [NeZero q] (t : ℕ)
    (secretLaw keyErrLaw : PMF (Negacyclic (ZMod q) n))
    (ephemComp encErr0Comp encErr1Comp : ProbComp (Negacyclic (ZMod q) n))
    (m : Negacyclic (ZMod q) n)
    (D : BFVPublicKey n q → BFVCiphertext n q → ProbComp Bool) :
    Game.advantage
      ((bfvEncryptionView t secretLaw keyErrLaw ephemComp encErr0Comp encErr1Comp m).bind fun p =>
        ProbComp.eval (D p.1 p.2))
      ((bfvUniformPKView t ephemComp encErr0Comp encErr1Comp m).bind fun p =>
        ProbComp.eval (D p.1 p.2)) =
      LWE.advantage (liftFin1Law secretLaw) (liftFin1Law keyErrLaw)
        (bfvKeyGenRLWEDist t ephemComp encErr0Comp encErr1Comp m D) := by
  have hReal :
      ((bfvEncryptionView t secretLaw keyErrLaw ephemComp encErr0Comp encErr1Comp m).bind fun p =>
        ProbComp.eval (D p.1 p.2)) =
      LWE.realGame (liftFin1Law secretLaw) (liftFin1Law keyErrLaw)
        (bfvKeyGenRLWEDist t ephemComp encErr0Comp encErr1Comp m D) := by
    simp only [bfvEncryptionView, LWE.realGame, LWE.eval_realExperiment, liftFin1Law,
      bfvKeyGenRLWEDist, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, ProbComp.eval_bind,
      PMF.bind_bind, PMF.pure_bind, PMF.bind_map, Function.comp_def]
    rw [PMF.bind_comm (PMF.uniformOfFintype (Negacyclic (ZMod q) n)) secretLaw]
    refine congrArg _ (funext fun s => ?_)
    rw [PMF.bind_comm (PMF.uniformOfFintype (Negacyclic (ZMod q) n)) keyErrLaw]
    refine congrArg _ (funext fun e => ?_)
    symm
    refine Probability.PMF.uniformOfFintype_bind_bijective
      (mat11Equiv (Negacyclic (ZMod q) n)).bijective fun A => ?_
    simp only [bfvKeyGen_eq_mk, Pi.add_apply, Matrix.mulVec, dotProduct,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    rfl
  have hRand :
      ((bfvUniformPKView t ephemComp encErr0Comp encErr1Comp m).bind fun p =>
        ProbComp.eval (D p.1 p.2)) =
      LWE.randomGame (bfvKeyGenRLWEDist t ephemComp encErr0Comp encErr1Comp m D) := by
    simp only [bfvUniformPKView, LWE.randomGame, LWE.eval_randomExperiment, bfvKeyGenRLWEDist,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, ProbComp.eval_bind, PMF.bind_bind,
      PMF.pure_bind]
    symm
    refine Probability.PMF.uniformOfFintype_bind_bijective
      (mat11Equiv (Negacyclic (ZMod q) n)).bijective fun A => ?_
    refine Probability.PMF.uniformOfFintype_bind_bijective
      ((fin1Equiv (Negacyclic (ZMod q) n)).trans (Equiv.neg _)).bijective fun y => ?_
    rfl
  rw [LWE.advantage, hReal, hRand]

/-- **Hop 2 of BFV IND-CPA security**: under a uniform public key `(a, b)`, replacing a BFV
ciphertext of `m` with a uniform ciphertext pair `(c₀, c₁)` has distinguishing advantage equal
to the `(2 × 1)` Ring-LWE advantage over `Negacyclic (ZMod q) n`. -/
theorem bfv_hop2_advantage_eq_rlwe {n q : ℕ} [NeZero q] (t : ℕ)
    (ephemComp encErr0Comp encErr1Comp : ProbComp (Negacyclic (ZMod q) n))
    (m : Negacyclic (ZMod q) n)
    (D : BFVPublicKey n q → BFVCiphertext n q → ProbComp Bool) :
    Game.advantage
      ((bfvUniformPKView t ephemComp encErr0Comp encErr1Comp m).bind fun p =>
        ProbComp.eval (D p.1 p.2))
      ((bfvIdealUniformView (n := n) (q := q)).bind fun p => ProbComp.eval (D p.1 p.2)) =
      LWE.advantage (liftFin1Law (ProbComp.eval ephemComp))
        (pairFin2Law (ProbComp.eval encErr0Comp) (ProbComp.eval encErr1Comp))
        (bfvEncryptRLWEDist t m D) := by
  have hReal :
      ((bfvUniformPKView t ephemComp encErr0Comp encErr1Comp m).bind fun p =>
        ProbComp.eval (D p.1 p.2)) =
      LWE.realGame (liftFin1Law (ProbComp.eval ephemComp))
        (pairFin2Law (ProbComp.eval encErr0Comp) (ProbComp.eval encErr1Comp))
        (bfvEncryptRLWEDist t m D) := by
    simp only [bfvUniformPKView, LWE.realGame, LWE.eval_realExperiment, liftFin1Law, pairFin2Law,
      bfvEncryptRLWEDist, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind,
      PMF.pure_bind, PMF.bind_map, Function.comp_def]
    rw [uniform_bind_uniform_eq_prod]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun u => ?_)
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun e₀ => ?_)
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun e₁ => ?_)
    symm
    refine Probability.PMF.uniformOfFintype_bind_bijective
      (mat21Equiv (Negacyclic (ZMod q) n)).bijective fun A => ?_
    simp only [bfvEncrypt_eq_mk, Pi.add_apply, Matrix.mulVec, dotProduct,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rfl
  have hRand :
      ((bfvIdealUniformView (n := n) (q := q)).bind fun p => ProbComp.eval (D p.1 p.2)) =
      LWE.randomGame (bfvEncryptRLWEDist t m D) := by
    simp only [bfvIdealUniformView, LWE.randomGame, LWE.eval_randomExperiment, bfvEncryptRLWEDist,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
    rw [uniform_bind_uniform_eq_prod]
    symm
    refine Probability.PMF.uniformOfFintype_bind_bijective
      (mat21Equiv (Negacyclic (ZMod q) n)).bijective fun A => ?_
    rw [uniform_bind_uniform_eq_prod]
    let eShift : (Fin 2 → Negacyclic (ZMod q) n) ≃
        (Negacyclic (ZMod q) n × Negacyclic (ZMod q) n) :=
      (fin2Equiv _).trans ((Equiv.refl _).prodCongr (Equiv.addRight (bfvDelta q t • m)))
    refine Probability.PMF.uniformOfFintype_bind_bijective eShift.bijective fun y => ?_
    rfl
  rw [LWE.advantage, hReal, hRand]

/-- **Section VI.B.4 Proof (IND-CPA security of BFV from Ring-LWE over `Negacyclic (ZMod q) n`)**
(`main.tex`, lines 683–697):
for ANY two plaintext polynomials `m₀, m₁ ∈ R_q = Negacyclic (ZMod q) n` and any distinguisher
`D`, the distinguishing advantage between encrypting `m₀` and encrypting `m₁` under BFV is
bounded by the sum of two `(1 × 1)` Ring-LWE advantages (key generation) and two `(2 × 1)`
Ring-LWE advantages (encryption). -/
theorem bfv_cpa_advantage_le_rlwe {n q : ℕ} [NeZero q] (t : ℕ)
    (secretLaw keyErrLaw : PMF (Negacyclic (ZMod q) n))
    (ephemComp encErr0Comp encErr1Comp : ProbComp (Negacyclic (ZMod q) n))
    (m₀ m₁ : Negacyclic (ZMod q) n)
    (D : BFVPublicKey n q → BFVCiphertext n q → ProbComp Bool) :
    Game.advantage
      ((bfvEncryptionView t secretLaw keyErrLaw ephemComp encErr0Comp encErr1Comp m₀).bind fun p =>
        ProbComp.eval (D p.1 p.2))
      ((bfvEncryptionView t secretLaw keyErrLaw ephemComp encErr0Comp encErr1Comp m₁).bind fun p =>
        ProbComp.eval (D p.1 p.2)) ≤
      LWE.advantage (liftFin1Law secretLaw) (liftFin1Law keyErrLaw)
        (bfvKeyGenRLWEDist t ephemComp encErr0Comp encErr1Comp m₀ D) +
      LWE.advantage (liftFin1Law (ProbComp.eval ephemComp))
        (pairFin2Law (ProbComp.eval encErr0Comp) (ProbComp.eval encErr1Comp))
        (bfvEncryptRLWEDist t m₀ D) +
      (LWE.advantage (liftFin1Law secretLaw) (liftFin1Law keyErrLaw)
        (bfvKeyGenRLWEDist t ephemComp encErr0Comp encErr1Comp m₁ D) +
       LWE.advantage (liftFin1Law (ProbComp.eval ephemComp))
        (pairFin2Law (ProbComp.eval encErr0Comp) (ProbComp.eval encErr1Comp))
        (bfvEncryptRLWEDist t m₁ D)) := by
  have hBound (m : Negacyclic (ZMod q) n) :
      Game.advantage
        ((bfvEncryptionView t secretLaw keyErrLaw ephemComp encErr0Comp encErr1Comp m).bind
          fun p => ProbComp.eval (D p.1 p.2))
        ((bfvIdealUniformView (n := n) (q := q)).bind fun p => ProbComp.eval (D p.1 p.2)) ≤
        LWE.advantage (liftFin1Law secretLaw) (liftFin1Law keyErrLaw)
          (bfvKeyGenRLWEDist t ephemComp encErr0Comp encErr1Comp m D) +
        LWE.advantage (liftFin1Law (ProbComp.eval ephemComp))
          (pairFin2Law (ProbComp.eval encErr0Comp) (ProbComp.eval encErr1Comp))
          (bfvEncryptRLWEDist t m D) := by
    refine (Game.advantage_triangle _
      ((bfvUniformPKView t ephemComp encErr0Comp encErr1Comp m).bind fun p =>
        ProbComp.eval (D p.1 p.2)) _).trans ?_
    rw [bfv_hop1_advantage_eq_rlwe, bfv_hop2_advantage_eq_rlwe]
  refine (Game.advantage_triangle _
    ((bfvIdealUniformView (n := n) (q := q)).bind fun p => ProbComp.eval (D p.1 p.2)) _).trans ?_
  refine add_le_add (hBound m₀) ?_
  rw [Game.advantage_comm]
  exact hBound m₁

/-- Two-ciphertext FHE-DKSAP-BFV view `(pk, C₁, C₂)` encrypting `(m₁, m₂)` independently under
the same BFV public key `pk` (`main.tex`, Algorithm 1 & Section VI.B.4). -/
@[expose] noncomputable def bfvPairView {n q : ℕ} [NeZero q] (t : ℕ)
    (secretLaw keyErrLaw : PMF (Negacyclic (ZMod q) n))
    (ephemComp encErr0Comp encErr1Comp : ProbComp (Negacyclic (ZMod q) n))
    (m₁ m₂ : Negacyclic (ZMod q) n) :
    PMF (BFVPublicKey n q × BFVCiphertext n q × BFVCiphertext n q) := do
  let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) n)
  let s ← secretLaw
  let e ← keyErrLaw
  let pk := bfvKeyGen a s e
  let u₁ ← ProbComp.eval ephemComp
  let e₁₀ ← ProbComp.eval encErr0Comp
  let e₁₁ ← ProbComp.eval encErr1Comp
  let u₂ ← ProbComp.eval ephemComp
  let e₂₀ ← ProbComp.eval encErr0Comp
  let e₂₁ ← ProbComp.eval encErr1Comp
  return (pk, bfvEncrypt t pk u₁ e₁₀ e₁₁ m₁, bfvEncrypt t pk u₂ e₂₀ e₂₁ m₂)

/-- **Section VI.B.4 Proof (Two-ciphertext IND-CPA security of FHE-DKSAP-BFV from Ring-LWE)**
(`main.tex`, Algorithm 1 & Section VI.B.4, lines 683–697):
for any two plaintext pairs `(m₁₀, m₂₀)` and `(m₁₁, m₂₁)` encrypted under a shared BFV public
key, the distinguishing advantage on `(pk, C₁, C₂)` is bounded by the sum of two `(1 × 1)`
key-generation Ring-LWE advantages and four `(2 × 1)` encryption Ring-LWE advantages. -/
theorem fheDKSAP_bfv_two_ciphertext_cpa_le_rlwe {n q : ℕ} [NeZero q] (t : ℕ)
    (secretLaw keyErrLaw : PMF (Negacyclic (ZMod q) n))
    (ephemComp encErr0Comp encErr1Comp : ProbComp (Negacyclic (ZMod q) n))
    (m₁₀ m₂₀ m₁₁ m₂₁ : Negacyclic (ZMod q) n)
    (D : BFVPublicKey n q → BFVCiphertext n q → BFVCiphertext n q → ProbComp Bool) :
    let D1 (m₂ : Negacyclic (ZMod q) n) (pk : BFVPublicKey n q) (c₁ : BFVCiphertext n q) :
        ProbComp Bool := do
      let u₂ ← ephemComp
      let e₂₀ ← encErr0Comp
      let e₂₁ ← encErr1Comp
      D pk c₁ (bfvEncrypt t pk u₂ e₂₀ e₂₁ m₂)
    let D2 (pk : BFVPublicKey n q) (c₂ : BFVCiphertext n q) : ProbComp Bool := do
      let c₁₀ ← ProbComp.uniform (Negacyclic (ZMod q) n)
      let c₁₁ ← ProbComp.uniform (Negacyclic (ZMod q) n)
      D pk ⟨c₁₀, c₁₁⟩ c₂
    Game.advantage
      ((bfvPairView t secretLaw keyErrLaw ephemComp encErr0Comp encErr1Comp m₁₀ m₂₀).bind
        fun p => ProbComp.eval (D p.1 p.2.1 p.2.2))
      ((bfvPairView t secretLaw keyErrLaw ephemComp encErr0Comp encErr1Comp m₁₁ m₂₁).bind
        fun p => ProbComp.eval (D p.1 p.2.1 p.2.2)) ≤
      (LWE.advantage (liftFin1Law secretLaw) (liftFin1Law keyErrLaw)
        (bfvKeyGenRLWEDist t ephemComp encErr0Comp encErr1Comp m₁₀ (D1 m₂₀)) +
       LWE.advantage (liftFin1Law (ProbComp.eval ephemComp))
        (pairFin2Law (ProbComp.eval encErr0Comp) (ProbComp.eval encErr1Comp))
        (bfvEncryptRLWEDist t m₁₀ (D1 m₂₀)) +
       LWE.advantage (liftFin1Law (ProbComp.eval ephemComp))
        (pairFin2Law (ProbComp.eval encErr0Comp) (ProbComp.eval encErr1Comp))
        (bfvEncryptRLWEDist t m₂₀ D2)) +
      (LWE.advantage (liftFin1Law secretLaw) (liftFin1Law keyErrLaw)
        (bfvKeyGenRLWEDist t ephemComp encErr0Comp encErr1Comp m₁₁ (D1 m₂₁)) +
       LWE.advantage (liftFin1Law (ProbComp.eval ephemComp))
        (pairFin2Law (ProbComp.eval encErr0Comp) (ProbComp.eval encErr1Comp))
        (bfvEncryptRLWEDist t m₁₁ (D1 m₂₁)) +
       LWE.advantage (liftFin1Law (ProbComp.eval ephemComp))
        (pairFin2Law (ProbComp.eval encErr0Comp) (ProbComp.eval encErr1Comp))
        (bfvEncryptRLWEDist t m₂₁ D2)) := by
  intro D1 D2
  let idealPair : Game :=
    (bfvIdealUniformView (n := n) (q := q)).bind fun p => ProbComp.eval (D2 p.1 p.2)
  have hBound (m₁ m₂ : Negacyclic (ZMod q) n) :
      Game.advantage
        ((bfvPairView t secretLaw keyErrLaw ephemComp encErr0Comp encErr1Comp m₁ m₂).bind
          fun p => ProbComp.eval (D p.1 p.2.1 p.2.2))
        idealPair ≤
        LWE.advantage (liftFin1Law secretLaw) (liftFin1Law keyErrLaw)
          (bfvKeyGenRLWEDist t ephemComp encErr0Comp encErr1Comp m₁ (D1 m₂)) +
        LWE.advantage (liftFin1Law (ProbComp.eval ephemComp))
          (pairFin2Law (ProbComp.eval encErr0Comp) (ProbComp.eval encErr1Comp))
          (bfvEncryptRLWEDist t m₁ (D1 m₂)) +
        LWE.advantage (liftFin1Law (ProbComp.eval ephemComp))
          (pairFin2Law (ProbComp.eval encErr0Comp) (ProbComp.eval encErr1Comp))
          (bfvEncryptRLWEDist t m₂ D2) := by
    have hPairEq :
        ((bfvPairView t secretLaw keyErrLaw ephemComp encErr0Comp encErr1Comp m₁ m₂).bind
          fun p => ProbComp.eval (D p.1 p.2.1 p.2.2)) =
        ((bfvEncryptionView t secretLaw keyErrLaw ephemComp encErr0Comp encErr1Comp m₁).bind
          fun p => ProbComp.eval (D1 m₂ p.1 p.2)) := by
      simp only [bfvPairView, bfvEncryptionView, D1, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure, ProbComp.eval_bind, PMF.bind_bind, PMF.pure_bind]
    have hMidEq :
        ((bfvIdealUniformView (n := n) (q := q)).bind fun p => ProbComp.eval (D1 m₂ p.1 p.2)) =
        ((bfvUniformPKView t ephemComp encErr0Comp encErr1Comp m₂).bind fun p =>
          ProbComp.eval (D2 p.1 p.2)) := by
      simp only [bfvIdealUniformView, bfvUniformPKView, D1, D2, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_bind,
        PMF.pure_bind]
      refine congrArg _ (funext fun a => congrArg _ (funext fun b => ?_))
      rw [uniform_bind_uniform_eq_prod]
      rw [PMF.bind_comm]
      refine congrArg _ (funext fun u₂ => ?_)
      rw [PMF.bind_comm]
      refine congrArg _ (funext fun e₂₀ => ?_)
      rw [PMF.bind_comm]
      refine congrArg _ (funext fun e₂₁ => ?_)
      exact (uniform_bind_uniform_eq_prod fun c₁₀ c₁₁ =>
        ProbComp.eval (D ⟨a, b⟩ ⟨c₁₀, c₁₁⟩ (bfvEncrypt t ⟨a, b⟩ u₂ e₂₀ e₂₁ m₂))).symm
    rw [hPairEq]
    refine (Game.advantage_triangle _
      ((bfvUniformPKView t ephemComp encErr0Comp encErr1Comp m₁).bind fun p =>
        ProbComp.eval (D1 m₂ p.1 p.2)) _).trans ?_
    rw [bfv_hop1_advantage_eq_rlwe]
    refine (add_le_add le_rfl (Game.advantage_triangle _
      ((bfvIdealUniformView (n := n) (q := q)).bind fun p =>
        ProbComp.eval (D1 m₂ p.1 p.2)) _)).trans ?_
    rw [bfv_hop2_advantage_eq_rlwe, hMidEq, ← add_assoc]
    refine add_le_add le_rfl ?_
    exact le_of_eq (bfv_hop2_advantage_eq_rlwe t ephemComp encErr0Comp encErr1Comp m₂ D2)
  refine (Game.advantage_triangle _ idealPair _).trans ?_
  refine add_le_add (hBound m₁₀ m₂₀) ?_
  rw [Game.advantage_comm]
  exact hBound m₁₁ m₂₁

/-- **FHE-DKSAP-BFV on-chain ciphertext view `(pk, C₂, C = bfvAdd C₁ C₂)` CPA security from
Ring-LWE** (`main.tex`, Algorithm 1 & Section VI.B.4): follows immediately from
`fheDKSAP_bfv_two_ciphertext_cpa_le_rlwe` by post-processing `(pk, C₁, C₂) ↦ (pk, C₂, C₁ + C₂)`. -/
theorem fheDKSAP_bfv_protocol_view_cpa_le_rlwe {n q : ℕ} [NeZero q] (t : ℕ)
    (secretLaw keyErrLaw : PMF (Negacyclic (ZMod q) n))
    (ephemComp encErr0Comp encErr1Comp : ProbComp (Negacyclic (ZMod q) n))
    (m₁₀ m₂₀ m₁₁ m₂₁ : Negacyclic (ZMod q) n)
    (D : BFVPublicKey n q → BFVCiphertext n q → BFVCiphertext n q → ProbComp Bool) :
    let D' (pk : BFVPublicKey n q) (c₁ c₂ : BFVCiphertext n q) : ProbComp Bool :=
      D pk c₂ (bfvAdd c₁ c₂)
    let D1 (m₂ : Negacyclic (ZMod q) n) (pk : BFVPublicKey n q) (c₁ : BFVCiphertext n q) :
        ProbComp Bool := do
      let u₂ ← ephemComp
      let e₂₀ ← encErr0Comp
      let e₂₁ ← encErr1Comp
      D' pk c₁ (bfvEncrypt t pk u₂ e₂₀ e₂₁ m₂)
    let D2 (pk : BFVPublicKey n q) (c₂ : BFVCiphertext n q) : ProbComp Bool := do
      let c₁₀ ← ProbComp.uniform (Negacyclic (ZMod q) n)
      let c₁₁ ← ProbComp.uniform (Negacyclic (ZMod q) n)
      D' pk ⟨c₁₀, c₁₁⟩ c₂
    Game.advantage
      ((bfvPairView t secretLaw keyErrLaw ephemComp encErr0Comp encErr1Comp m₁₀ m₂₀).bind
        fun p => ProbComp.eval (D p.1 p.2.2 (bfvAdd p.2.1 p.2.2)))
      ((bfvPairView t secretLaw keyErrLaw ephemComp encErr0Comp encErr1Comp m₁₁ m₂₁).bind
        fun p => ProbComp.eval (D p.1 p.2.2 (bfvAdd p.2.1 p.2.2))) ≤
      (LWE.advantage (liftFin1Law secretLaw) (liftFin1Law keyErrLaw)
        (bfvKeyGenRLWEDist t ephemComp encErr0Comp encErr1Comp m₁₀ (D1 m₂₀)) +
       LWE.advantage (liftFin1Law (ProbComp.eval ephemComp))
        (pairFin2Law (ProbComp.eval encErr0Comp) (ProbComp.eval encErr1Comp))
        (bfvEncryptRLWEDist t m₁₀ (D1 m₂₀)) +
       LWE.advantage (liftFin1Law (ProbComp.eval ephemComp))
        (pairFin2Law (ProbComp.eval encErr0Comp) (ProbComp.eval encErr1Comp))
        (bfvEncryptRLWEDist t m₂₀ D2)) +
      (LWE.advantage (liftFin1Law secretLaw) (liftFin1Law keyErrLaw)
        (bfvKeyGenRLWEDist t ephemComp encErr0Comp encErr1Comp m₁₁ (D1 m₂₁)) +
       LWE.advantage (liftFin1Law (ProbComp.eval ephemComp))
        (pairFin2Law (ProbComp.eval encErr0Comp) (ProbComp.eval encErr1Comp))
        (bfvEncryptRLWEDist t m₁₁ (D1 m₂₁)) +
       LWE.advantage (liftFin1Law (ProbComp.eval ephemComp))
        (pairFin2Law (ProbComp.eval encErr0Comp) (ProbComp.eval encErr1Comp))
        (bfvEncryptRLWEDist t m₂₁ D2)) :=
  fheDKSAP_bfv_two_ciphertext_cpa_le_rlwe t secretLaw keyErrLaw ephemComp encErr0Comp encErr1Comp
    m₁₀ m₂₀ m₁₁ m₂₁ (fun pk c₁ c₂ => D pk c₂ (bfvAdd c₁ c₂))

/-- Non-degenerate witness verifying `lwe_scaled_form_eq` over `ZMod 17` with invertible special
modulus `p = 3` and nonzero matrices `A, S`. -/
theorem lwe_scaled_nonvacuity :
    ∃ (p : (ZMod 17)ˣ) (A : Matrix (Fin 2) (Fin 2) (ZMod 17))
      (S Rmat : Matrix (Fin 2) (Fin 2) (ZMod 17)),
      (p : ZMod 17) = 3 ∧ A ≠ 0 ∧ S ≠ 0 ∧
      ((p⁻¹ : (ZMod 17)ˣ) : ZMod 17) • ((p : ZMod 17) • Rmat - A * S) =
        Rmat + (-((p⁻¹ : (ZMod 17)ˣ) : ZMod 17) • A) * S := by
  let p : (ZMod 17)ˣ := ZMod.unitOfCoprime 3 (by decide)
  let A : Matrix (Fin 2) (Fin 2) (ZMod 17) :=
    Matrix.of fun i j => ((2 * i.val + j.val + 1 : ℕ) : ZMod 17)
  let S : Matrix (Fin 2) (Fin 2) (ZMod 17) :=
    Matrix.of fun i j => ((2 * i.val + j.val + 5 : ℕ) : ZMod 17)
  let Rmat : Matrix (Fin 2) (Fin 2) (ZMod 17) := 1
  refine ⟨p, A, S, Rmat, rfl, ?_, ?_, lwe_scaled_form_eq p A S Rmat⟩
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 17) => M 0 0) h
    revert h00; decide
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 17) => M 0 0) h
    revert h00; decide

end Papers.arxiv_2312_10698
