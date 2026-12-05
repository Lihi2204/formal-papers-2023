module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reyhaneh Aghaei Saem, Ali Hamed Moosavian,
   "Classical Algorithm for the Mean Value problem over Short-Time Hamiltonian Evolutions",
   arXiv:2301.11420, https://arxiv.org/abs/2301.11420. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11420.LiebRobinson
public import Papers.arxiv_2301_11420.PauliChain
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Counterexample to the Literal Printed Eq. (10) Lieb-Robinson Formula

This module proves that the literal formula printed in eq. (10) (`main.tex:167`) of
`arXiv:2301.11420`, even after correcting the variable typo `δ → Δ` and setting `ℏ = 1`, is
strictly violated on an 18-qubit alternating `XX`/`ZZ` spin chain (`L = 16`, `T = 1/2`, `g = 1`,
`ℏ = 1`, `Δ = 2`, `A = {0}`, `O_A = Z₀`), because the printed formula omits the Stirling factor
`e` inside the logarithm. The repaired bound `epsilonLR` with `4 e g (Δ - 1) / ℏ` is proved
unconditionally in `Papers.arxiv_2301_11420.LiebRobinson`.

## Main results

* `Papers.arxiv_2301_11420.lieb_robinson_literal_eq10_counterexample`: unconditional
  counterexample to `epsilonLRLiteral` under all Section 3 hypotheses and standard Lean axioms.
-/

public section

open Set Finset
open scoped BigOperators Nat Matrix.Norms.L2Operator

namespace Papers.arxiv_2301_11420

private noncomputable def matEntryCLM {n : ℕ} (i j : Fin n) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma matEntryCLM_apply {n : ℕ} (i j : Fin n) (M : Matrix (Fin n) (Fin n) ℝ) :
    matEntryCLM i j M = M i j := rfl

/-- Tridiagonal generator matrix `M` of size `(L + 2) × (L + 2)` with `M (k+1) k = 2` and
`M k (k+1) = -2`. -/
private def tridiagMat (L : ℕ) (m : ℕ) : Matrix (Fin (L + 2)) (Fin (L + 2)) ℝ :=
  Matrix.of fun i j ↦
    if i.val = j.val + 1 ∧ j.val < m then 2
    else if j.val = i.val + 1 ∧ i.val < m then -2
    else 0

/-- Exact Heisenberg evolution of `Z₀` under the first `m` bonds of the alternating `XX`/`ZZ`
chain (`m = L + 1` gives `H.total`, `m = L` gives `H.localTotal {0} L`):
`U_m†(t) γ_0 U_m(t) = ∑ k, (exp(t • M_m) k 0) • γ_k`. -/
private theorem chain_heisenberg_eq_exp (L m : ℕ) (hm : m ≤ L + 1) (t : ℝ) :
    let Hm : QubitOp (Fin (L + 2)) := ∑ j : Fin m,
      embedOp (s((⟨j.val, by omega⟩ : Fin (L + 2)), (⟨j.val + 1, by omega⟩ : Fin (L + 2)))).toFinset
        (chainEdgeOp L s(⟨j.val, by omega⟩, ⟨j.val + 1, by omega⟩))
    let Um : ℝ → QubitOp (Fin (L + 2)) := dysonEvolution 1 (fun _ ↦ Hm)
    star (Um t) * chainMajorana L 0 * Um t =
      ∑ k : Fin (L + 2), ((NormedSpace.exp (t • tridiagMat L m) k 0 : ℝ) : ℂ) •
        chainMajorana L k := by
  intro Hm Um
  have hHm_sa : IsSelfAdjoint Hm := by
    simp only [Hm, IsSelfAdjoint, star_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← map_star, (chainEdgeOp_isSelfAdjoint L _).star_eq]
  have hUm_unit (s : ℝ) : Um s ∈ unitary (QubitOp (Fin (L + 2))) :=
    dysonEvolution_mem_unitary 1 continuous_const (fun _ ↦ hHm_sa) s
  let c : ℝ → Fin (L + 2) → ℝ := fun s k ↦ NormedSpace.exp (s • tridiagMat L m) k 0
  let F : ℝ → QubitOp (Fin (L + 2)) := fun s ↦ ∑ k : Fin (L + 2), (c s k : ℂ) • chainMajorana L k
  -- Show `i [Hm, F s] = F'(s)` using `i_smul_comm_chainBond_chainMajorana`.
  have hcomm_Hm (k : Fin (L + 2)) :
      Complex.I • opComm Hm (chainMajorana L k) =
        ∑ i : Fin (L + 2), ((tridiagMat L m i k : ℝ) : ℂ) • chainMajorana L i := by
    simp only [Hm, opComm_sum_left, Finset.smul_sum]
    have hstep (j : Fin m) :=
      i_smul_comm_chainBond_chainMajorana L (show j.val ≤ L by omega) k
    rw [Finset.sum_congr rfl fun j _ ↦ hstep j, Finset.sum_add_distrib]
    have hs1 : (∑ j : Fin m,
          if h1 : j.val = k.val then (2 : ℂ) • chainMajorana L ⟨j.val + 1, by omega⟩ else 0) =
        ∑ i : Fin (L + 2),
          (if i.val = k.val + 1 ∧ k.val < m then (2 : ℂ) else 0) • chainMajorana L i := by
      by_cases hk : k.val < m
      · rw [Finset.sum_eq_single (⟨k.val, hk⟩ : Fin m)]
        · rw [dite_eq_left rfl]
          symm
          rw [Finset.sum_eq_single (⟨k.val + 1, by omega⟩ : Fin (L + 2))]
          · simp [hk]
          · intro i _ hi
            have hne : i.val ≠ k.val + 1 := fun h ↦ hi (Fin.ext h)
            simp [hne]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · intro j _ hjk
          have hne : j.val ≠ k.val := fun h ↦ hjk (Fin.ext h)
          rw [dite_eq_right hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · have hL0 : (∑ j : Fin m,
            if h1 : j.val = k.val then (2 : ℂ) • chainMajorana L ⟨j.val + 1, by omega⟩ else 0) =
            0 :=
          Finset.sum_eq_zero fun j _ ↦ dite_eq_right (by omega)
        have hR0 : (∑ i : Fin (L + 2),
            (if i.val = k.val + 1 ∧ k.val < m then (2 : ℂ) else 0) • chainMajorana L i) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by simp [hk]
        rw [hL0, hR0]
    have hs2 : (∑ j : Fin m,
          if h2 : j.val + 1 = k.val then (-2 : ℂ) • chainMajorana L ⟨j.val, by omega⟩ else 0) =
        ∑ i : Fin (L + 2),
          (if k.val = i.val + 1 ∧ i.val < m then (-2 : ℂ) else 0) • chainMajorana L i := by
      by_cases hk : 1 ≤ k.val ∧ k.val - 1 < m
      · rw [Finset.sum_eq_single (⟨k.val - 1, hk.2⟩ : Fin m)]
        · rw [dite_eq_left (by dsimp; omega)]
          symm
          rw [Finset.sum_eq_single (⟨k.val - 1, by omega⟩ : Fin (L + 2))]
          · rw [ite_eq_left ⟨by dsimp; omega, by dsimp; omega⟩]
          · intro i _ hi
            have hi' : i.val ≠ k.val - 1 := fun hv ↦ hi (Fin.ext hv)
            have hne : ¬(k.val = i.val + 1 ∧ i.val < m) := by omega
            simp [hne]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · intro j _ hj
          have hne : j.val ≠ k.val - 1 := fun h ↦ hj (Fin.ext h)
          rw [dite_eq_right (by omega)]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · have hL0 : (∑ j : Fin m,
            if h2 : j.val + 1 = k.val then (-2 : ℂ) • chainMajorana L ⟨j.val, by omega⟩ else 0) =
            0 :=
          Finset.sum_eq_zero fun j _ ↦ dite_eq_right (by omega)
        have hR0 : (∑ i : Fin (L + 2),
            (if k.val = i.val + 1 ∧ i.val < m then (-2 : ℂ) else 0) • chainMajorana L i) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            have hne : ¬(k.val = i.val + 1 ∧ i.val < m) := by omega
            simp [hne]
        rw [hL0, hR0]
    rw [hs1, hs2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← add_smul]
    congr 1
    simp only [tridiagMat, Matrix.of_apply]
    by_cases h1 : i.val = k.val + 1 ∧ k.val < m
    · have h2 : ¬(k.val = i.val + 1 ∧ i.val < m) := by omega
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h1, add_zero]
      norm_num
    · by_cases h2 : k.val = i.val + 1 ∧ i.val < m
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2, zero_add]
        norm_num
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2, add_zero]
        norm_num
  have hF_deriv (s : ℝ) : HasDerivAt F (Complex.I • opComm Hm (F s)) s := by
    have hMat_deriv : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • tridiagMat L m))
        (tridiagMat L m * NormedSpace.exp (s • tridiagMat L m)) s :=
      hasDerivAt_exp_smul_const' (𝕂 := ℝ) (tridiagMat L m) s
    have hc_deriv (i : Fin (L + 2)) :
        HasDerivAt (fun r : ℝ ↦ c r i) (∑ k : Fin (L + 2), tridiagMat L m i k * c s k) s := by
      have h1 := (matEntryCLM i 0).hasFDerivAt.comp_hasDerivAt s hMat_deriv
      have hfun : (⇑(matEntryCLM i 0) ∘ fun r : ℝ ↦ NormedSpace.exp (r • tridiagMat L m)) =
          fun r ↦ c r i := funext fun r ↦ matEntryCLM_apply i 0 _
      rw [hfun] at h1
      refine h1.congr_deriv ?_
      rw [matEntryCLM_apply, Matrix.mul_apply]
    have hF1 : HasDerivAt F
        (∑ i : Fin (L + 2), ((∑ k : Fin (L + 2), tridiagMat L m i k * c s k : ℝ) : ℂ) •
          chainMajorana L i) s := by
      refine HasDerivAt.fun_sum fun i _ ↦ ?_
      have hC := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hc_deriv i)
      exact hC.smul_const (chainMajorana L i)
    refine hF1.congr_deriv ?_
    simp only [F]
    have hcomm_sum : opComm Hm (∑ k : Fin (L + 2), (c s k : ℂ) • chainMajorana L k) =
        ∑ k : Fin (L + 2), (c s k : ℂ) • opComm Hm (chainMajorana L k) := by
      simp only [opComm_eq, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib,
        mul_smul_comm, smul_mul_assoc, smul_sub]
    rw [hcomm_sum, Finset.smul_sum]
    have hswap : ∑ k : Fin (L + 2), Complex.I • (c s k : ℂ) • opComm Hm (chainMajorana L k) =
        ∑ k : Fin (L + 2), (c s k : ℂ) • (Complex.I • opComm Hm (chainMajorana L k)) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [smul_comm]
    rw [hswap]
    simp_rw [hcomm_Hm, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring_nf
  -- Show `Um s * F s * star (Um s)` has zero derivative, hence is constant `= γ_0`.
  have hU_comm (s : ℝ) : Um s * Hm = Hm * Um s := by
    have h1 : Um s = NormedSpace.exp (s • -(Complex.I / ((1 : ℝ) : ℂ)) • Hm) :=
      dysonEvolution_const 1 Hm s
    rw [h1]
    exact (((Commute.refl Hm).smul_left _).smul_left _).exp_left.eq
  have hUstar_comm (s : ℝ) : star (Um s) * Hm = Hm * star (Um s) := by
    have h := congrArg star (hU_comm s)
    simpa only [star_mul, hHm_sa.star_eq] using h.symm
  have hconst_deriv (s : ℝ) : HasDerivAt (fun r ↦ Um r * F r * star (Um r)) 0 s := by
    have hU' := hasDerivAt_dysonEvolution 1 (H := fun _ ↦ Hm) continuous_const s
    have hUstar' := hasDerivAt_star_dysonEvolution 1 (H := fun _ ↦ Hm) continuous_const
      (fun _ ↦ hHm_sa) s
    have h1 := (hU'.mul (hF_deriv s)).mul hUstar'
    refine h1.congr_deriv ?_
    simp only [Pi.mul_apply, schrodingerGenerator_eq, Complex.ofReal_one, div_one, opComm_eq]
    have h1a : Hm * Um s = Um s * Hm := (hU_comm s).symm
    have h1b : star (Um s) * Hm = Hm * star (Um s) := hUstar_comm s
    calc
      ((-Complex.I) • Hm * Um s * F s + Um s * (Complex.I • (Hm * F s - F s * Hm))) *
            star (Um s) +
          Um s * F s * -(star (Um s) * ((-Complex.I) • Hm))
        = (-(Complex.I • ((Hm * Um s) * F s)) +
              Complex.I • ((Um s * Hm) * F s - Um s * F s * Hm)) * star (Um s) +
            Complex.I • (Um s * F s * (star (Um s) * Hm)) := by
          simp only [neg_smul, smul_mul_assoc, mul_smul_comm, smul_sub, mul_sub, mul_neg, neg_mul,
            neg_neg, mul_assoc]
      _ = (-(Complex.I • ((Um s * Hm) * F s)) +
              Complex.I • ((Um s * Hm) * F s - Um s * F s * Hm)) * star (Um s) +
            Complex.I • (Um s * F s * (Hm * star (Um s))) := by
          rw [h1a, h1b]
      _ = 0 := by
          simp only [add_mul, neg_mul, smul_mul_assoc, sub_mul, smul_sub, mul_assoc]
          abel
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hconst_deriv s).differentiableAt)
    (fun s ↦ (hconst_deriv s).deriv) t 0
  have hF0 : F 0 = chainMajorana L 0 := by
    simp only [F, c, zero_smul, NormedSpace.exp_zero, Matrix.one_apply]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk; simp [hk]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hEq : Um t * F t * star (Um t) = chainMajorana L 0 := by
    simpa [Um, dysonEvolution_zero, hF0] using hconst
  calc
    star (Um t) * chainMajorana L 0 * Um t
      = star (Um t) * (Um t * F t * star (Um t)) * Um t := by rw [← hEq]
    _ = (star (Um t) * Um t) * F t * (star (Um t) * Um t) := by noncomm_ring
    _ = F t := by rw [Unitary.star_mul_self_of_mem (hUm_unit t), one_mul, mul_one]

/-- Pascal-triangle binomial bound on entries of `(tridiagMat L (L + 1)) ^ n`:
`|((M ^ n) i 0)| ≤ choose n ((n - i) / 2) * 2 ^ n` when `(n + i) % 2 = 0 ∧ i ≤ n`, else `0`. -/
private def walkBound (n : ℕ) (i : ℤ) : ℕ :=
  if i.natAbs ≤ n ∧ (n + i.natAbs) % 2 = 0 then Nat.choose n ((n - i.natAbs) / 2) else 0

private theorem walkBound_step (n : ℕ) (i : ℕ) :
    walkBound n ((i : ℤ) - 1) + walkBound n ((i : ℤ) + 1) = walkBound (n + 1) (i : ℤ) := by
  by_cases hi0 : i = 0
  · subst hi0
    simp only [Nat.cast_zero, zero_sub, zero_add, walkBound, Int.natAbs_neg, Int.natAbs_one,
      Int.natAbs_zero, add_zero, Nat.sub_zero]
    by_cases hp : (n + 1) % 2 = 0
    · have h1 : 1 ≤ n := by omega
      have hpar : (n + 1) % 2 = 0 := hp
      simp only [h1, hpar, and_self, ↓reduceIte, Nat.zero_le]
      have hk : (n + 1) / 2 = (n - 1) / 2 + 1 := by omega
      have hsym : Nat.choose n ((n - 1) / 2) = Nat.choose n ((n - 1) / 2 + 1) := by
        have hsub : n - (n - 1) / 2 = (n - 1) / 2 + 1 := by omega
        rw [← Nat.choose_symm (by omega), hsub]
      rw [hk, Nat.choose_succ_succ, hsym]
    · simp [hp]
  · have h1 : ((i : ℤ) - 1).natAbs = i - 1 := by omega
    have h2 : ((i : ℤ) + 1).natAbs = i + 1 := by omega
    simp only [walkBound, h1, h2, Int.natAbs_natCast]
    by_cases hp : (n + 1 + i) % 2 = 0
    · have hp1 : (n + (i - 1)) % 2 = 0 := by omega
      have hp2 : (n + (i + 1)) % 2 = 0 := by omega
      by_cases hle : i ≤ n + 1
      · by_cases hlt : i + 1 ≤ n
        · rw [ite_eq_left (⟨by omega, hp1⟩ : i - 1 ≤ n ∧ (n + (i - 1)) % 2 = 0),
            ite_eq_left (⟨hlt, hp2⟩ : i + 1 ≤ n ∧ (n + (i + 1)) % 2 = 0),
            ite_eq_left (⟨hle, hp⟩ : i ≤ n + 1 ∧ (n + 1 + i) % 2 = 0)]
          have ha : (n + 1 - i) / 2 = (n - (i + 1)) / 2 + 1 := by omega
          have hb : (n - (i - 1)) / 2 = (n - (i + 1)) / 2 + 1 := by omega
          rw [ha, hb, Nat.choose_succ_succ, add_comm]
        · have heq : i = n + 1 := by omega
          subst heq
          rw [ite_eq_left (⟨by omega, hp1⟩ : n + 1 - 1 ≤ n ∧ (n + (n + 1 - 1)) % 2 = 0),
            ite_eq_right (by omega : ¬(n + 1 + 1 ≤ n ∧ (n + (n + 1 + 1)) % 2 = 0)),
            ite_eq_left (⟨le_rfl, hp⟩ : n + 1 ≤ n + 1 ∧ (n + 1 + (n + 1)) % 2 = 0), add_zero]
          simp
      · rw [ite_eq_right (by omega : ¬(i - 1 ≤ n ∧ (n + (i - 1)) % 2 = 0)),
          ite_eq_right (by omega : ¬(i + 1 ≤ n ∧ (n + (i + 1)) % 2 = 0)),
          ite_eq_right (by omega : ¬(i ≤ n + 1 ∧ (n + 1 + i) % 2 = 0)), add_zero]
    · have hp1 : ¬((n + (i - 1)) % 2 = 0) := by omega
      have hp2 : ¬((n + (i + 1)) % 2 = 0) := by omega
      simp [hp, hp1, hp2]

private theorem abs_tridiagMat_pow_le (L n : ℕ) (i : Fin (L + 2)) :
    |((tridiagMat L (L + 1)) ^ n) i 0| ≤ (walkBound n i.val : ℝ) * (2 : ℝ) ^ n := by
  induction n generalizing i with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, walkBound, Int.natAbs_natCast, zero_add, mul_one]
    by_cases hi : i = 0
    · subst hi; simp
    · have hne : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
      rw [ite_eq_right hi, abs_zero, ite_eq_right (by omega)]
      simp
  | succ n ih =>
    rw [pow_succ']
    have hentry : (tridiagMat L (L + 1) * (tridiagMat L (L + 1)) ^ n) i 0 =
        (if h1 : 1 ≤ i.val then 2 * ((tridiagMat L (L + 1)) ^ n) ⟨i.val - 1, by omega⟩ 0 else 0) +
        (if h2 : i.val + 1 < L + 2 then
          (-2) * ((tridiagMat L (L + 1)) ^ n) ⟨i.val + 1, h2⟩ 0 else 0) := by
      rw [Matrix.mul_apply]
      have hsplit : ∑ k : Fin (L + 2), tridiagMat L (L + 1) i k * ((tridiagMat L (L + 1)) ^ n) k 0 =
          (∑ k : Fin (L + 2),
            if i.val = k.val + 1 ∧ k.val < L + 1 then
              2 * ((tridiagMat L (L + 1)) ^ n) k 0 else 0) +
          (∑ k : Fin (L + 2),
            if k.val = i.val + 1 ∧ i.val < L + 1 then
              (-2) * ((tridiagMat L (L + 1)) ^ n) k 0 else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [tridiagMat, Matrix.of_apply]
        by_cases h1 : i.val = k.val + 1 ∧ k.val < L + 1
        · have h2 : ¬(k.val = i.val + 1 ∧ i.val < L + 1) := by omega
          rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right h2, add_zero]
        · by_cases h2 : k.val = i.val + 1 ∧ i.val < L + 1
          · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2, zero_add]
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2, zero_mul,
              add_zero]
      rw [hsplit]
      congr 1
      · by_cases hi : 1 ≤ i.val
        · rw [dite_eq_left hi, Finset.sum_eq_single (⟨i.val - 1, by omega⟩ : Fin (L + 2))]
          · rw [ite_eq_left ⟨by dsimp; omega, by dsimp; omega⟩]
          · intro k _ hk
            have hk' : k.val ≠ i.val - 1 := fun hv ↦ hk (Fin.ext hv)
            rw [ite_eq_right (by omega : ¬(i.val = k.val + 1 ∧ k.val < L + 1))]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · rw [dite_eq_right hi]
          exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right (by omega)
      · by_cases hi : i.val + 1 < L + 2
        · rw [dite_eq_left hi, Finset.sum_eq_single (⟨i.val + 1, hi⟩ : Fin (L + 2))]
          · rw [ite_eq_left ⟨rfl, by omega⟩]
          · intro k _ hk
            have hk' : k.val ≠ i.val + 1 := fun hv ↦ hk (Fin.ext hv)
            rw [ite_eq_right (by omega : ¬(k.val = i.val + 1 ∧ i.val < L + 1))]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · rw [dite_eq_right hi]
          exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right (by omega)
    rw [hentry]
    have hb1 : |if h1 : 1 ≤ i.val then
          2 * ((tridiagMat L (L + 1)) ^ n) ⟨i.val - 1, by omega⟩ 0 else 0| ≤
        2 * ((walkBound n ((i.val : ℤ) - 1) : ℝ) * (2 : ℝ) ^ n) := by
      split_ifs with h1
      · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hnat : ((i.val : ℤ) - 1) = ((i.val - 1 : ℕ) : ℤ) := by omega
        rw [hnat]
        exact mul_le_mul_of_nonneg_left (ih ⟨i.val - 1, by omega⟩) (by norm_num)
      · rw [abs_zero]; positivity
    have hb2 : |if h2 : i.val + 1 < L + 2 then
          (-2) * ((tridiagMat L (L + 1)) ^ n) ⟨i.val + 1, h2⟩ 0 else 0| ≤
        2 * ((walkBound n ((i.val : ℤ) + 1) : ℝ) * (2 : ℝ) ^ n) := by
      split_ifs with h2
      · rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hnat : ((i.val : ℤ) + 1) = ((i.val + 1 : ℕ) : ℤ) := by omega
        rw [hnat]
        exact mul_le_mul_of_nonneg_left (ih ⟨i.val + 1, h2⟩) (by norm_num)
      · rw [abs_zero]; positivity
    have hstep_cast :
        (walkBound n ((i.val : ℤ) - 1) : ℝ) + (walkBound n ((i.val : ℤ) + 1) : ℝ) =
          (walkBound (n + 1) (i.val : ℤ) : ℝ) := by
      exact_mod_cast walkBound_step n i.val
    calc
      |(if h1 : 1 ≤ i.val then 2 * ((tridiagMat L (L + 1)) ^ n) ⟨i.val - 1, by omega⟩ 0 else 0) +
          (if h2 : i.val + 1 < L + 2 then
            (-2) * ((tridiagMat L (L + 1)) ^ n) ⟨i.val + 1, h2⟩ 0 else 0)|
        ≤ |if h1 : 1 ≤ i.val then 2 * ((tridiagMat L (L + 1)) ^ n) ⟨i.val - 1, by omega⟩ 0 else 0| +
          |if h2 : i.val + 1 < L + 2 then
            (-2) * ((tridiagMat L (L + 1)) ^ n) ⟨i.val + 1, h2⟩ 0 else 0| := abs_add_le _ _
      _ ≤ 2 * ((walkBound n ((i.val : ℤ) - 1) : ℝ) * (2 : ℝ) ^ n) +
          2 * ((walkBound n ((i.val : ℤ) + 1) : ℝ) * (2 : ℝ) ^ n) := add_le_add hb1 hb2
      _ = ((walkBound n ((i.val : ℤ) - 1) : ℝ) + (walkBound n ((i.val : ℤ) + 1) : ℝ)) *
          (2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
      _ = (walkBound (n + 1) (i.val : ℤ) : ℝ) * (2 : ℝ) ^ (n + 1) := by rw [hstep_cast]

private theorem tridiagMat_pow_diag (L : ℕ) (k : Fin (L + 2)) :
    ((tridiagMat L (L + 1)) ^ k.val) k 0 = (2 : ℝ) ^ k.val := by
  suffices ∀ m (hm : m < L + 2),
      ((tridiagMat L (L + 1)) ^ m) ⟨m, hm⟩ 0 = (2 : ℝ) ^ m from this k.val k.isLt
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    rw [pow_succ', Matrix.mul_apply]
    rw [Finset.sum_eq_single (⟨m, by omega⟩ : Fin (L + 2))]
    · have hM : tridiagMat L (L + 1) ⟨m + 1, hm⟩ ⟨m, by omega⟩ = 2 := by
        rw [tridiagMat, Matrix.of_apply, ite_eq_left ⟨rfl, by dsimp; omega⟩]
      rw [hM, ih (by omega), pow_succ']
    · intro k _ hk
      by_cases h1 : m + 1 = k.val + 1 ∧ k.val < L + 1
      · exact absurd (Fin.ext (by dsimp; omega)) hk
      · by_cases h2 : k.val = m + 2 ∧ m + 1 < L + 1
        · -- Here `k.val = m + 2 > m`, so `(M ^ m) k 0 = 0` by `abs_tridiagMat_pow_le`!
          have h0 := abs_tridiagMat_pow_le L m k
          have hwb : walkBound m k.val = 0 := by simp [walkBound, show ¬(k.val ≤ m) by omega]
          rw [hwb, Nat.cast_zero, zero_mul] at h0
          have hk0 : ((tridiagMat L (L + 1)) ^ m) k 0 = 0 :=
            abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _))
          rw [hk0, mul_zero]
        · have hM0 : tridiagMat L (L + 1) ⟨m + 1, hm⟩ k = 0 := by
            simp only [tridiagMat, Matrix.of_apply, h1, ↓reduceIte, h2]
          rw [hM0, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- **Counterexample to the literal printed eq. (10) (`main.tex:167`)**:
Even after correcting the typo `δ → Δ` and setting `ℏ = 1`, the literal printed Lieb-Robinson
formula `epsilonLRLiteral` (omitting the Stirling factor `e`) fails on the 18-qubit alternating
`XX`/`ZZ` chain (`pathGraph 18`, `Δ = 2`, `g = 1`, `ℏ = 1`, `T = 1/2`, `L = 16`, `A = {0}`,
`O_A = pauliZ`). All standing hypotheses of Section 3 hold, yet
`‖U†(1/2) O_A U(1/2) - V_A†(1/2) O_A V_A(1/2)‖ > epsilonLRLiteral 1 (1/2) 2 16 1 ‖O_A‖`. -/
theorem lieb_robinson_literal_eq10_counterexample :
    ∃ (G : SimpleGraph (Fin 18)) (_ : DecidableRel G.Adj) (H : LocalHamiltonian G)
      (A : Finset (Fin 18)) (O_A : QubitOp A),
      (∀ v, G.degree v ≤ 2) ∧
      (∀ e ∈ G.edgeFinset, ∀ t ∈ Icc (0 : ℝ) (1 / 2 : ℝ), ‖H.edgeOp e t‖ ≤ 1) ∧
      A.card = 1 ∧ ‖O_A‖ = 1 ∧
      epsilonLRLiteral 1 (1 / 2 : ℝ) 2 16 A.card ‖O_A‖ <
        ‖star (H.globalEvolution 1 (1 / 2 : ℝ)) * embedOp A O_A *
            H.globalEvolution 1 (1 / 2 : ℝ) -
          star (H.localEvolution 1 A 16 (1 / 2 : ℝ)) * embedOp A O_A *
            H.localEvolution 1 A 16 (1 / 2 : ℝ)‖ := by
  classical
  let G := pathGraph 18
  let H := chainHamiltonian 16
  let A : Finset (Fin 18) := {0}
  let O_A : QubitOp A := embedSingle ⟨0, Finset.mem_singleton_self 0⟩ pauliZ
  have hO_embed : embedOp A O_A = chainMajorana 16 0 := by
    rw [chainMajorana_zero, embedOp_embedSingle]
  have hO_norm : ‖O_A‖ = 1 := by
    rw [norm_embedSingle, norm_pauliZ]
  refine ⟨G, inferInstance, H, A, O_A, degree_pathGraph_le 18,
    fun e he t _ ↦ chainHamiltonian_edgeOp_norm 16 he t, Finset.card_singleton 0, hO_norm, ?_⟩
  -- Identify `H.total` and `H.localTotal A 16` with the 17-bond and 16-bond sums.
  have hEdge_eq (m : ℕ) (hm : m ≤ 17) (s : Finset (Sym2 (Fin 18)))
      (hs : s = Finset.univ.image fun j : Fin m ↦
        s((⟨j.val, by omega⟩ : Fin 18), (⟨j.val + 1, by omega⟩ : Fin 18))) :
      ∑ e ∈ s, H.edgeOp e (0 : ℝ) =
        ∑ j : Fin m,
          embedOp (s((⟨j.val, by omega⟩ : Fin 18), (⟨j.val + 1, by omega⟩ : Fin 18))).toFinset
            (chainEdgeOp 16 s(⟨j.val, by omega⟩, ⟨j.val + 1, by omega⟩)) := by
    rw [hs, Finset.sum_image]
    · refine Finset.sum_congr rfl fun j _ ↦ chainHamiltonian_edgeOp 16 _ 0
    · intro a _ b _ hab
      have hpa := Sym2.eq_iff.mp hab
      rcases hpa with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Fin.ext (by simpa using congrArg Fin.val h1)
      · exfalso
        have h1' := congrArg Fin.val h1
        have h2' := congrArg Fin.val h2
        dsimp at h1' h2'; omega
  have hG_edges : G.edgeFinset = Finset.univ.image fun j : Fin 17 ↦
      s((⟨j.val, by omega⟩ : Fin 18), (⟨j.val + 1, by omega⟩ : Fin 18)) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [G, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, pathGraph_adj,
        Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro huv
        rcases huv with h | h
        · refine ⟨⟨u.val, by omega⟩, ?_⟩
          congr 1; exact Fin.ext (by dsimp; exact h)
        · refine ⟨⟨v.val, by omega⟩, ?_⟩
          rw [Sym2.eq_swap]; congr 1; exact Fin.ext (by dsimp; exact h)
      · rintro ⟨j, heq⟩
        have hpa := Sym2.eq_iff.mp heq
        rcases hpa with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; have := congrArg Fin.val h1; have := congrArg Fin.val h2; dsimp at *; omega
        · right; have := congrArg Fin.val h1; have := congrArg Fin.val h2; dsimp at *; omega
  have hL_edges : LocalHamiltonian.localEdges G A 16 = Finset.univ.image fun j : Fin 16 ↦
      s((⟨j.val, by omega⟩ : Fin 18), (⟨j.val + 1, by omega⟩ : Fin 18)) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [G, A, LocalHamiltonian.mem_localEdges_iff, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet, pathGraph_adj, graphBall_pathGraph_zero 16, Finset.mem_image,
        Finset.mem_univ, true_and]
      have hsub_iff : (s(u, v) : Sym2 (Fin 18)).toFinset ⊆ Finset.univ.erase (Fin.last 17) ↔
          u.val < 17 ∧ v.val < 17 := by
        constructor
        · intro h
          have hu := Finset.mem_erase.mp (h (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v)))
          have hv := Finset.mem_erase.mp (h (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right u v)))
          exact ⟨by have := Fin.val_ne_of_ne hu.1; simp at this; omega,
            by have := Fin.val_ne_of_ne hv.1; simp at this; omega⟩
        · intro ⟨hu, hv⟩ w hw
          have hc : w = u ∨ w = v := by simpa [Sym2.mem_toFinset] using hw
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ w⟩
          rcases hc with rfl | rfl <;> intro hlast <;>
            have := congrArg Fin.val hlast <;> simp at this <;> omega
      rw [hsub_iff]
      constructor
      · rintro ⟨huv, hu, hv⟩
        rcases huv with h | h
        · refine ⟨⟨u.val, by omega⟩, ?_⟩
          congr 1; exact Fin.ext (by dsimp; exact h)
        · refine ⟨⟨v.val, by omega⟩, ?_⟩
          rw [Sym2.eq_swap]; congr 1; exact Fin.ext (by dsimp; exact h)
      · rintro ⟨j, heq⟩
        have hpa := Sym2.eq_iff.mp heq
        rcases hpa with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hu1 := congrArg Fin.val h1; have hv1 := congrArg Fin.val h2; dsimp at hu1 hv1
          exact ⟨Or.inl (by omega), by omega, by omega⟩
        · have hu1 := congrArg Fin.val h1; have hv1 := congrArg Fin.val h2; dsimp at hu1 hv1
          exact ⟨Or.inr (by omega), by omega, by omega⟩
  have hHtot_const : H.total = fun _ ↦
      ∑ j : Fin 17,
        embedOp (s((⟨j.val, by omega⟩ : Fin 18), (⟨j.val + 1, by omega⟩ : Fin 18))).toFinset
          (chainEdgeOp 16 s(⟨j.val, by omega⟩, ⟨j.val + 1, by omega⟩)) := by
    funext t
    rw [H.total_eq_sum]
    have hconst_edge : ∑ e ∈ G.edgeFinset, H.edgeOp e t = ∑ e ∈ G.edgeFinset, H.edgeOp e 0 :=
      Finset.sum_congr rfl fun e _ ↦ by rw [chainHamiltonian_edgeOp, chainHamiltonian_edgeOp]
    rw [hconst_edge]
    exact hEdge_eq 17 le_rfl G.edgeFinset hG_edges
  have hHloc_const : H.localTotal A 16 = fun _ ↦
      ∑ j : Fin 16,
        embedOp (s((⟨j.val, by omega⟩ : Fin 18), (⟨j.val + 1, by omega⟩ : Fin 18))).toFinset
          (chainEdgeOp 16 s(⟨j.val, by omega⟩, ⟨j.val + 1, by omega⟩)) := by
    funext t
    rw [H.localTotal_eq_sum]
    have hconst_edge : ∑ e ∈ LocalHamiltonian.localEdges G A 16, H.edgeOp e t =
        ∑ e ∈ LocalHamiltonian.localEdges G A 16, H.edgeOp e 0 :=
      Finset.sum_congr rfl fun e _ ↦ by rw [chainHamiltonian_edgeOp, chainHamiltonian_edgeOp]
    rw [hconst_edge]
    exact hEdge_eq 16 (by omega) (LocalHamiltonian.localEdges G A 16) hL_edges
  -- Apply `chain_heisenberg_eq_exp` for `m = 17` (global) and `m = 16` (local).
  have hGlobal : star (H.globalEvolution 1 (1 / 2 : ℝ)) * embedOp A O_A *
        H.globalEvolution 1 (1 / 2 : ℝ) =
      ∑ k : Fin 18, ((NormedSpace.exp ((1 / 2 : ℝ) • tridiagMat 16 17) k 0 : ℝ) : ℂ) •
        chainMajorana 16 k := by
    rw [hO_embed, H.globalEvolution_eq, hHtot_const]
    exact chain_heisenberg_eq_exp 16 17 le_rfl (1 / 2 : ℝ)
  have hLocal : star (H.localEvolution 1 A 16 (1 / 2 : ℝ)) * embedOp A O_A *
        H.localEvolution 1 A 16 (1 / 2 : ℝ) =
      ∑ k : Fin 18, ((NormedSpace.exp ((1 / 2 : ℝ) • tridiagMat 16 16) k 0 : ℝ) : ℂ) •
        chainMajorana 16 k := by
    rw [hO_embed, H.localEvolution_eq, hHloc_const]
    exact chain_heisenberg_eq_exp 16 16 (by omega) (1 / 2 : ℝ)
  -- The `(17, 0)` entry of `exp((1/2) • tridiagMat 16 16)` is `0` (row 17 of `M_16` is 0).
  have hLoc17 : NormedSpace.exp ((1 / 2 : ℝ) • tridiagMat 16 16) ⟨17, by omega⟩ 0 = 0 := by
    have hrow0 : ∀ n : ℕ, ((tridiagMat 16 16) ^ n) ⟨17, by omega⟩ 0 = 0 := by
      intro n
      cases n with
      | zero => simp
      | succ n =>
        rw [pow_succ', Matrix.mul_apply]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hM0 : tridiagMat 16 16 ⟨17, by omega⟩ k = 0 := by
          have h1 : ¬(17 = k.val + 1 ∧ k.val < 16) := by omega
          have h2 : ¬(k.val = 17 + 1 ∧ 17 < 16) := by omega
          rw [tridiagMat, Matrix.of_apply, ite_eq_right h1, ite_eq_right h2]
        rw [hM0, zero_mul]
    change matEntryCLM ⟨17, by omega⟩ 0 (NormedSpace.exp ((1 / 2 : ℝ) • tridiagMat 16 16)) = 0
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    have hsumm : Summable fun n : ℕ ↦
        ((n ! : ℝ)⁻¹) • (((1 / 2 : ℝ) • tridiagMat 16 16) ^ n) := by
      simpa [NormedSpace.expSeries_apply_eq] using
        (NormedSpace.expSeries_summable' (𝕂 := ℝ) ((1 / 2 : ℝ) • tridiagMat 16 16))
    rw [(matEntryCLM ⟨17, by omega⟩ 0).map_tsum hsumm]
    have hzero : (fun n : ℕ ↦ matEntryCLM ⟨17, by omega⟩ 0
        (((n ! : ℝ)⁻¹) • (((1 / 2 : ℝ) • tridiagMat 16 16) ^ n))) = fun _ ↦ 0 := by
      funext n
      simp only [matEntryCLM_apply, smul_pow, Matrix.smul_apply, smul_eq_mul, hrow0 n, mul_zero]
    rw [hzero, tsum_zero]
  -- Extract lower bound `|exp((1/2) • tridiagMat 16 17) 17 0| ≤ ‖diff‖`.
  have hnorm_ge : |NormedSpace.exp ((1 / 2 : ℝ) • tridiagMat 16 17) ⟨17, by omega⟩ 0| ≤
      ‖star (H.globalEvolution 1 (1 / 2 : ℝ)) * embedOp A O_A * H.globalEvolution 1 (1 / 2 : ℝ) -
        star (H.localEvolution 1 A 16 (1 / 2 : ℝ)) * embedOp A O_A *
          H.localEvolution 1 A 16 (1 / 2 : ℝ)‖ := by
    rw [hGlobal, hLocal, ← Finset.sum_sub_distrib]
    have hrew : (∑ k : Fin 18,
          (((NormedSpace.exp ((1 / 2 : ℝ) • tridiagMat 16 17) k 0 : ℝ) : ℂ) • chainMajorana 16 k -
            ((NormedSpace.exp ((1 / 2 : ℝ) • tridiagMat 16 16) k 0 : ℝ) : ℂ) •
              chainMajorana 16 k)) =
        ∑ k : Fin 18, (((NormedSpace.exp ((1 / 2 : ℝ) • tridiagMat 16 17) k 0 -
            NormedSpace.exp ((1 / 2 : ℝ) • tridiagMat 16 16) k 0 : ℝ) : ℂ) •
          chainMajorana 16 k) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [← sub_smul, Complex.ofReal_sub]
    rw [hrew]
    have h1 := abs_coeff_le_norm_sum_chainMajorana 16
      (fun k ↦ NormedSpace.exp ((1 / 2 : ℝ) • tridiagMat 16 17) k 0 -
        NormedSpace.exp ((1 / 2 : ℝ) • tridiagMat 16 16) k 0) ⟨17, by omega⟩
    simpa only [hLoc17, sub_zero] using h1
  -- Lower bound `exp((1/2) • tridiagMat 16 17) 17 0` via power series and `abs_tridiagMat_pow_le`.
  let a : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n * ((tridiagMat 16 17) ^ n) ⟨17, by omega⟩ 0 / (n ! : ℝ)
  have hexp_eq : NormedSpace.exp ((1 / 2 : ℝ) • tridiagMat 16 17) ⟨17, by omega⟩ 0 = ∑' n, a n := by
    change matEntryCLM ⟨17, by omega⟩ 0 (NormedSpace.exp ((1 / 2 : ℝ) • tridiagMat 16 17)) =
      ∑' n, a n
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    have hsumm : Summable fun n : ℕ ↦
        ((n ! : ℝ)⁻¹) • (((1 / 2 : ℝ) • tridiagMat 16 17) ^ n) := by
      simpa [NormedSpace.expSeries_apply_eq] using
        (NormedSpace.expSeries_summable' (𝕂 := ℝ) ((1 / 2 : ℝ) • tridiagMat 16 17))
    rw [(matEntryCLM ⟨17, by omega⟩ 0).map_tsum hsumm]
    refine tsum_congr fun n ↦ ?_
    simp only [matEntryCLM_apply, a, smul_pow, Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul]
  have ha_abs_le : ∀ n : ℕ, |a n| ≤ (walkBound n 17 : ℝ) / (n ! : ℝ) := by
    intro n
    simp only [a, abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      Nat.abs_cast]
    have h1 := abs_tridiagMat_pow_le 16 n ⟨17, by omega⟩
    dsimp only at h1
    simp only [Nat.cast_ofNat] at h1
    calc
      (1 / 2 : ℝ) ^ n * |((tridiagMat 16 17) ^ n) ⟨17, by omega⟩ 0| / (n ! : ℝ)
        ≤ (1 / 2 : ℝ) ^ n * ((walkBound n 17 : ℝ) * (2 : ℝ) ^ n) / (n ! : ℝ) := by gcongr
      _ = (walkBound n 17 : ℝ) / (n ! : ℝ) := by
        have h2 : (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
        calc
          (1 / 2 : ℝ) ^ n * ((walkBound n 17 : ℝ) * (2 : ℝ) ^ n) / (n ! : ℝ)
            = ((1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n) * (walkBound n 17 : ℝ) / (n ! : ℝ) := by ring
          _ = (walkBound n 17 : ℝ) / (n ! : ℝ) := by rw [h2, one_mul]
  have ha17 : a 17 = 1 / ((17 ! : ℕ) : ℝ) := by
    simp only [a, tridiagMat_pow_diag 16 ⟨17, by omega⟩]
    have h2 : (1 / 2 : ℝ) ^ 17 * (2 : ℝ) ^ 17 = 1 := by rw [← mul_pow]; norm_num
    rw [h2]
  have ha_zero_lt : ∀ n < 17, a n = 0 := by
    intro n hn
    have h1 := ha_abs_le n
    have hwb : walkBound n 17 = 0 := by simp [walkBound, show ¬(17 ≤ n) by omega]
    rw [hwb, Nat.cast_zero, zero_div] at h1
    exact abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))
  have ha_tail_bound : ∀ m : ℕ, |a (18 + m)| ≤ (1 / ((17 ! : ℕ) : ℝ)) * (1 / 4 : ℝ) ^ (m + 1) := by
    intro m
    have h1 := ha_abs_le (18 + m)
    refine h1.trans ?_
    by_cases hp : (18 + m + 17) % 2 = 0
    · set r := (m + 1) / 2
      have h2r : 2 * r = m + 1 := by omega
      have h18m : 18 + m = 17 + 2 * r := by omega
      have hwb : walkBound (18 + m) 17 = Nat.choose (17 + 2 * r) r := by
        have habs17 : (17 : ℤ).natAbs = 17 := by decide
        rw [walkBound, habs17, ite_eq_left (by omega), h18m]
        congr 1; omega
      rw [hwb, h18m]
      have hchoose : (Nat.choose (17 + 2 * r) r : ℝ) / (((17 + 2 * r)! : ℕ) : ℝ) =
          1 / ((r ! : ℝ) * (((17 + r)! : ℕ) : ℝ)) := by
        have hmul := Nat.choose_mul_factorial_mul_factorial (show r ≤ 17 + 2 * r by omega)
        have hsub : 17 + 2 * r - r = 17 + r := by omega
        rw [hsub] at hmul
        have hcast : (Nat.choose (17 + 2 * r) r : ℝ) * (r ! : ℝ) * (((17 + r)! : ℕ) : ℝ) =
            (((17 + 2 * r)! : ℕ) : ℝ) := by exact_mod_cast hmul
        have hpos1 : (0 : ℝ) < (r ! : ℝ) := by positivity
        have hpos2 : (0 : ℝ) < (((17 + r)! : ℕ) : ℝ) := by positivity
        have hpos3 : (0 : ℝ) < (((17 + 2 * r)! : ℕ) : ℝ) := by positivity
        rw [div_eq_div_iff (ne_of_gt hpos3) (ne_of_gt (mul_pos hpos1 hpos2))]
        linarith
      rw [hchoose]
      have hfact_ge : ∀ k : ℕ, (17 ! : ℕ) * 16 ^ k ≤ (17 + k)! := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have hadd : 17 + (k + 1) = (17 + k) + 1 := by omega
          rw [hadd, Nat.factorial_succ, pow_succ, ← mul_assoc]
          have h16 : 16 ≤ 17 + k + 1 := by omega
          calc
            17 ! * 16 ^ k * 16 ≤ (17 + k)! * 16 := Nat.mul_le_mul_right 16 ih
            _ ≤ (17 + k)! * (17 + k + 1) := Nat.mul_le_mul_left _ h16
            _ = (17 + k + 1) * (17 + k)! := Nat.mul_comm _ _
      have hpow4 : (4 : ℝ) ^ (m + 1) = (16 : ℝ) ^ r := by
        rw [← h2r, pow_mul]; norm_num
      have hden_ge : (((17 ! : ℕ) : ℝ) * (4 : ℝ) ^ (m + 1)) ≤
          (r ! : ℝ) * (((17 + r)! : ℕ) : ℝ) := by
        rw [hpow4]
        have h1 : (((17 ! : ℕ) : ℝ) * (16 : ℝ) ^ r) ≤ (((17 + r)! : ℕ) : ℝ) := by
          exact_mod_cast hfact_ge r
        have hr1 : (1 : ℝ) ≤ (r ! : ℝ) := by exact_mod_cast Nat.factorial_pos r
        calc
          (((17 ! : ℕ) : ℝ) * (16 : ℝ) ^ r) = 1 * (((17 ! : ℕ) : ℝ) * (16 : ℝ) ^ r) := by ring
          _ ≤ (r ! : ℝ) * (((17 + r)! : ℕ) : ℝ) :=
            mul_le_mul hr1 h1 (by positivity) (by positivity)
      have hrhs : (1 / ((17 ! : ℕ) : ℝ)) * (1 / 4 : ℝ) ^ (m + 1) =
          1 / (((17 ! : ℕ) : ℝ) * (4 : ℝ) ^ (m + 1)) := by
        rw [one_div_pow]; ring
      rw [hrhs]
      exact one_div_le_one_div_of_le (by positivity) hden_ge
    · have hwb : walkBound (18 + m) 17 = 0 := by simp [walkBound, hp]
      rw [hwb, Nat.cast_zero, zero_div]
      positivity
  have hgeom_summ : Summable fun m : ℕ ↦ (1 / ((17 ! : ℕ) : ℝ)) * (1 / 4 : ℝ) ^ (m + 1) := by
    have h1 : Summable fun m : ℕ ↦ (1 / 4 : ℝ) ^ m :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    simpa [pow_succ'] using (h1.mul_left (1 / 4 : ℝ)).mul_left (1 / ((17 ! : ℕ) : ℝ))
  have htail_summ_abs : Summable fun m : ℕ ↦ |a (18 + m)| :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) ha_tail_bound hgeom_summ
  have htail_summ : Summable fun m : ℕ ↦ a (18 + m) :=
    htail_summ_abs.of_abs
  have ha_summ : Summable a := by
    have h1 : Summable fun m : ℕ ↦ a (m + 18) := by
      simpa only [add_comm] using htail_summ
    exact (summable_nat_add_iff 18).mp h1
  have htsum_split : ∑' n, a n = a 17 + ∑' m : ℕ, a (18 + m) := by
    rw [← ha_summ.sum_add_tsum_nat_add 18]
    have hhead : ∑ i ∈ Finset.range 18, a i = a 17 := by
      rw [Finset.sum_range_succ]
      have h0 : ∑ i ∈ Finset.range 17, a i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ ha_zero_lt i (Finset.mem_range.mp hi)
      rw [h0, zero_add]
    rw [hhead]
    congr 1
    exact tsum_congr fun m ↦ by rw [add_comm]
  have htail_le : |∑' m : ℕ, a (18 + m)| ≤ (1 / 3 : ℝ) * (1 / ((17 ! : ℕ) : ℝ)) := by
    have h1 : |∑' m : ℕ, a (18 + m)| ≤ ∑' m : ℕ, |a (18 + m)| := by
      have hnorm : Summable fun m : ℕ ↦ ‖a (18 + m)‖ := by
        simpa only [Real.norm_eq_abs] using htail_summ_abs
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm
    have h2 : ∑' m : ℕ, |a (18 + m)| ≤ ∑' m : ℕ, (1 / ((17 ! : ℕ) : ℝ)) * (1 / 4 : ℝ) ^ (m + 1) :=
      htail_summ_abs.tsum_le_tsum ha_tail_bound hgeom_summ
    have h3 : ∑' m : ℕ, (1 / ((17 ! : ℕ) : ℝ)) * (1 / 4 : ℝ) ^ (m + 1) =
        (1 / 3 : ℝ) * (1 / ((17 ! : ℕ) : ℝ)) := by
      rw [tsum_mul_left]
      have h4 : ∑' m : ℕ, (1 / 4 : ℝ) ^ (m + 1) = 1 / 3 := by
        simp_rw [pow_succ']
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
      rw [h4]; ring
    exact (h1.trans h2).trans_eq h3
  have hval_ge : (2 / 3 : ℝ) * (1 / ((17 ! : ℕ) : ℝ)) ≤
      |NormedSpace.exp ((1 / 2 : ℝ) • tridiagMat 16 17) ⟨17, by omega⟩ 0| := by
    rw [hexp_eq, htsum_split, ha17]
    have hlt := (abs_le.mp htail_le).1
    have hpos : (2 / 3 : ℝ) * (1 / ((17 ! : ℕ) : ℝ)) ≤
        1 / ((17 ! : ℕ) : ℝ) + ∑' m : ℕ, a (18 + m) := by linarith
    exact hpos.trans (le_abs_self _)
  -- Compare with `epsilonLRLiteral 1 (1/2) 2 16 1 1`.
  have hlit_lt : epsilonLRLiteral 1 (1 / 2 : ℝ) 2 16 A.card ‖O_A‖ <
      (2 / 3 : ℝ) * (1 / ((17 ! : ℕ) : ℝ)) := by
    rw [Finset.card_singleton, hO_norm,
      epsilonLRLiteral_eq_pow (by norm_num) (by norm_num) (by omega) (by omega)]
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hsqrt_lt : Real.sqrt (2 / (Real.pi * (16 : ℝ))) < 1 / 4 := by
      rw [Real.sqrt_lt' (by norm_num)]
      rw [div_lt_iff₀ (by positivity)]
      norm_num
      linarith
    have hpow_eq : (4 * ((2 : ℝ) - 1) * (1 / 2 : ℝ) / (16 : ℝ)) ^ 16 =
        1 / (8 : ℝ) ^ 16 := by norm_num
    simp only [Nat.cast_one, Nat.cast_ofNat, mul_one]
    rw [hpow_eq]
    have h1 : Real.sqrt (2 / (Real.pi * (16 : ℝ))) * (1 / (8 : ℝ) ^ 16) <
        (1 / 4 : ℝ) * (1 / (8 : ℝ) ^ 16) :=
      mul_lt_mul_of_pos_right hsqrt_lt (by positivity)
    refine h1.trans ?_
    have hfact17 : (17 ! : ℕ) = 355687428096000 := by decide
    rw [hfact17]
    norm_num
  exact hlit_lt.trans_le (hval_ge.trans hnorm_ge)


end Papers.arxiv_2301_11420
