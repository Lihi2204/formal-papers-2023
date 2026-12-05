module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Penghui Yao, Zekun Ye, "On the exact
   quantum query complexity of $\text{MOD}_m^n$ and $\text{EXACT}_{k,l}^n$", arXiv:2303.10935,
   https://arxiv.org/abs/2303.10935. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10935.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3: Exact Quantum Query Complexity of `MOD_m^n` and Symmetric Evasiveness

This module formalizes Section 3 of Penghui Yao and Zekun Ye, *"On the exact quantum query
complexity of $\text{MOD}_m^n$ and $\text{EXACT}_{k,l}^n$"* (`arXiv:2303.10935`) under standard
Lean axioms:

* **Algorithm 1** (`algorithm1QQA`, `algorithm1Readout`, `readoutComputableInMod_mod_self`):
  computes `MOD_n^n` in `n - 1` queries at literal answer-register modulus `d = n`, verifying
  Equations `eqSx1` and `eqSx2` and the exact final state `e^{i η_x} |φ_k⟩ |n - 1⟩`.
* **Algorithm 2 & Theorem 1** (`theorem_mod`, `conjecture_mod_proved`): computes `MOD_m^n` in
  `⌈n (1 - 1 / m)⌉` queries at modulus `d = m` for `1 < m ≤ n`, proving Conjecture 1 (`con:mod`).
* **Corollary 1** (`corollary_lessn`, `corollary_lessn_tight`, Algorithm 3): shows `Q_E(f) < n`
  for every symmetric `f : BitString n → X` with `F(0) = F(k)` and `F(n - k) = F(n)` for some
  `k ∈ {1, ..., n}`, and proves tightness via `MOD_n^n` (for `n ≥ 2`) and constant `n = 1`.
* **Conjectures 3 & 4** (`evasive_of_boundary_unique`, `conjecture_con1_of_con2`): proves the
  evasiveness direction of Conjecture 3 and the reduction of Conjecture 3 to Conjecture 4.

## Main results

* `Papers.arxiv_2303_10935.algorithm1_eqSx1`, `Papers.arxiv_2303_10935.algorithm1_eqSx2`
* `Papers.arxiv_2303_10935.algorithm1_raw_finalState`,
  `Papers.arxiv_2303_10935.algorithm1QQA_computesExactly`,
  `Papers.arxiv_2303_10935.readoutComputableInMod_mod_self`
* `Papers.arxiv_2303_10935.theorem_mod`, `Papers.arxiv_2303_10935.conjecture_mod_proved`
* `Papers.arxiv_2303_10935.corollary_lessn`, `Papers.arxiv_2303_10935.corollary_lessn_tight`
* `Papers.arxiv_2303_10935.evasive_of_boundary_unique`,
  `Papers.arxiv_2303_10935.conjecture_con1_of_con2`
-/

public section

namespace Papers.arxiv_2303_10935

open PaperLib PaperLib.QueryComplexity Cslib Cslib.BitString Cslib.Quantum Finset Matrix
open scoped ComplexOrder

/-! ### Algorithm 1: Exact `(n - 1)`-query computation of `MOD_n^n` at modulus `d = n` -/

section Algorithm1

/-- Support set `S_x = {j : Fin n | x j = true}` (`R3.tex:441`). -/
def supportSet {n : ℕ} (x : BitString n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => x j = true)

theorem card_supportSet {n : ℕ} (x : BitString n) : (supportSet x).card = weight x := by
  unfold supportSet; rfl

/-- Phase angle `η_x = - ∑_{l ∈ S_x} l * θ` (`R3.tex:450`). -/
noncomputable def etaAngle {n : ℕ} (x : BitString n) : ℝ :=
  - ∑ l ∈ supportSet x, (l.1 : ℝ) * theta n

private theorem stdAddChar_sum {ι : Type*} {n : ℕ} [NeZero n] (s : Finset ι) (f : ι → ZMod n) :
    ZMod.stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, ZMod.stdAddChar (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.prod_cons, AddChar.map_add_eq_mul, ih]

/-- Character-sum form of Equations `eqSx1` and `eqSx2` (`R3.tex:443-448`):
`∏_{a=1}^{n-1} e^{i a θ x_{j-a}} = e^{i η_x} * e^{i j k θ}` where `k = |x| mod n`. -/
theorem algorithm1_phase_prod {n : ℕ} [NeZero n] (x : BitString n) (j : Fin n) :
    (∏ a ∈ Finset.Icc 1 (n - 1),
      if x ((finZModEquiv n).symm (finZModEquiv n j - (a : ZMod n)))
      then ZMod.stdAddChar (a : ZMod n) else 1) =
    ZMod.stdAddChar (- ∑ l ∈ supportSet x, finZModEquiv n l) *
      ZMod.stdAddChar (finZModEquiv n j * modFun n n x) := by
  have h1 : (∏ a ∈ Finset.Icc 1 (n - 1),
        if x ((finZModEquiv n).symm (finZModEquiv n j - (a : ZMod n)))
        then ZMod.stdAddChar (a : ZMod n) else 1) =
      ∏ a : ZMod n,
        if x ((finZModEquiv n).symm (finZModEquiv n j - a))
        then ZMod.stdAddChar a else 1 := by
    have hbij : (∏ a ∈ Finset.Icc 1 (n - 1),
          if x ((finZModEquiv n).symm (finZModEquiv n j - (a : ZMod n)))
          then ZMod.stdAddChar (a : ZMod n) else 1) =
        ∏ a ∈ (Finset.univ : Finset (ZMod n)).erase 0,
          if x ((finZModEquiv n).symm (finZModEquiv n j - a))
          then ZMod.stdAddChar a else 1 := by
      refine Finset.prod_bij (fun (a : ℕ) _ => (a : ZMod n)) ?_ ?_ ?_ ?_
      · intro a ha
        rw [Finset.mem_Icc] at ha
        refine Finset.mem_erase.mpr ⟨?_, mem_univ _⟩
        intro h0
        have hv := congrArg ZMod.val h0
        rw [ZMod.val_natCast_of_lt (by have := NeZero.pos n; omega), ZMod.val_zero] at hv
        omega
      · intro a₁ ha₁ a₂ ha₂ heq
        rw [Finset.mem_Icc] at ha₁ ha₂
        have hv := congrArg ZMod.val heq
        rwa [ZMod.val_natCast_of_lt (by have := NeZero.pos n; omega),
          ZMod.val_natCast_of_lt (by have := NeZero.pos n; omega)] at hv
      · intro b hb
        have hne : b ≠ 0 := (Finset.mem_erase.mp hb).1
        have hpos : 0 < b.val := Nat.pos_of_ne_zero fun h0 =>
          hne (by rw [← ZMod.natCast_zmod_val b, h0, Nat.cast_zero])
        exact ⟨b.val, Finset.mem_Icc.mpr ⟨hpos, Nat.le_sub_one_of_lt b.val_lt⟩,
          ZMod.natCast_zmod_val b⟩
      · intro _ _; rfl
    rw [hbij, ← Finset.mul_prod_erase Finset.univ _ (mem_univ (0 : ZMod n))]
    simp
  rw [h1]
  have h2 : (∏ a : ZMod n,
        if x ((finZModEquiv n).symm (finZModEquiv n j - a))
        then ZMod.stdAddChar a else 1) =
      ∏ l ∈ supportSet x, ZMod.stdAddChar (finZModEquiv n j - finZModEquiv n l) := by
    rw [← Finset.prod_filter]
    refine Finset.prod_bij (fun a _ => (finZModEquiv n).symm (finZModEquiv n j - a)) ?_ ?_ ?_ ?_
    · intro a ha
      exact Finset.mem_filter.mpr ⟨mem_univ _, (Finset.mem_filter.mp ha).2⟩
    · intro a₁ _ a₂ _ heq
      have h := congrArg (finZModEquiv n) heq
      simp only [Equiv.apply_symm_apply] at h
      exact sub_right_injective h
    · intro l hl
      refine ⟨finZModEquiv n j - finZModEquiv n l, ?_, by simp⟩
      refine Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩
      simpa using (Finset.mem_filter.mp hl).2
    · intro a _; simp
  rw [h2, ← stdAddChar_sum, Finset.sum_sub_distrib, Finset.sum_const, card_supportSet,
    nsmul_eq_mul, mul_comm (weight x : ZMod n), sub_eq_add_neg, add_comm, AddChar.map_add_eq_mul,
    modFun_apply]

/-- **Equation `eqSx1`** (`R3.tex:443`):
`∑_{a=1}^{n-1} a θ x_{j-a} = ∑_{l ∈ S_x} (j - l) θ` (as phases on the circle). -/
theorem algorithm1_eqSx1 {n : ℕ} [NeZero n] (x : BitString n) (j : Fin n) :
    Complex.exp (Complex.I * ∑ a ∈ Finset.Icc 1 (n - 1),
        (a : ℂ) * (theta n : ℂ) *
          (if x ((finZModEquiv n).symm (finZModEquiv n j - (a : ZMod n))) then 1 else 0)) =
      Complex.exp (Complex.I * ∑ l ∈ supportSet x,
        (((finZModEquiv n j - finZModEquiv n l).val : ℕ) : ℂ) * (theta n : ℂ)) := by
  have hlhs : Complex.exp (Complex.I * ∑ a ∈ Finset.Icc 1 (n - 1),
        (a : ℂ) * (theta n : ℂ) *
          (if x ((finZModEquiv n).symm (finZModEquiv n j - (a : ZMod n))) then 1 else 0)) =
      ∏ a ∈ Finset.Icc 1 (n - 1),
        if x ((finZModEquiv n).symm (finZModEquiv n j - (a : ZMod n)))
        then ZMod.stdAddChar (a : ZMod n) else 1 := by
    rw [Finset.mul_sum, Complex.exp_sum]
    refine prod_congr rfl fun a ha => ?_
    rw [Finset.mem_Icc] at ha
    split_ifs
    · rw [stdAddChar_eq_exp_theta, ZMod.val_natCast_of_lt (by have := NeZero.pos n; omega)]
      congr 1; ring
    · simp
  have hrhs : Complex.exp (Complex.I * ∑ l ∈ supportSet x,
        (((finZModEquiv n j - finZModEquiv n l).val : ℕ) : ℂ) * (theta n : ℂ)) =
      ∏ l ∈ supportSet x, ZMod.stdAddChar (finZModEquiv n j - finZModEquiv n l) := by
    rw [Finset.mul_sum, Complex.exp_sum]
    refine prod_congr rfl fun l _ => ?_
    rw [stdAddChar_eq_exp_theta]
    congr 1; ring
  rw [hlhs, hrhs, algorithm1_phase_prod]
  rw [← stdAddChar_sum, Finset.sum_sub_distrib, Finset.sum_const, card_supportSet,
    nsmul_eq_mul, mul_comm (weight x : ZMod n), sub_eq_add_neg, add_comm, AddChar.map_add_eq_mul,
    modFun_apply]

/-- **Equation `eqSx2`** (`R3.tex:448`):
`∑_{l ∈ S_x} (j - l) θ ≡ j k θ + η_x (mod 2π)` where `k = |x| mod n`. -/
theorem algorithm1_eqSx2 {n : ℕ} [NeZero n] (x : BitString n) (j : Fin n) :
    Complex.exp (Complex.I * ∑ l ∈ supportSet x,
        (((finZModEquiv n j - finZModEquiv n l).val : ℕ) : ℂ) * (theta n : ℂ)) =
      Complex.exp (Complex.I * (etaAngle x : ℂ)) *
        Complex.exp (Complex.I * ((finZModEquiv n j * modFun n n x).val : ℂ) * (theta n : ℂ)) := by
  have hrhs : Complex.exp (Complex.I * ∑ l ∈ supportSet x,
        (((finZModEquiv n j - finZModEquiv n l).val : ℕ) : ℂ) * (theta n : ℂ)) =
      ZMod.stdAddChar (- ∑ l ∈ supportSet x, finZModEquiv n l) *
        ZMod.stdAddChar (finZModEquiv n j * modFun n n x) := by
    rw [Finset.mul_sum, Complex.exp_sum]
    have hprod : (∏ l ∈ supportSet x, Complex.exp (Complex.I *
          ((((finZModEquiv n j - finZModEquiv n l).val : ℕ) : ℂ) * (theta n : ℂ)))) =
        ∏ l ∈ supportSet x, ZMod.stdAddChar (finZModEquiv n j - finZModEquiv n l) := by
      refine prod_congr rfl fun l _ => ?_
      rw [stdAddChar_eq_exp_theta]
      congr 1; ring
    rw [hprod, ← stdAddChar_sum, Finset.sum_sub_distrib, Finset.sum_const,
      card_supportSet, nsmul_eq_mul, mul_comm (weight x : ZMod n), sub_eq_add_neg, add_comm,
      AddChar.map_add_eq_mul, modFun_apply]
  rw [hrhs, ← stdAddChar_eq_exp_theta]
  congr 1
  rw [AddChar.map_neg_eq_inv, stdAddChar_sum]
  have hsum : (∏ l ∈ supportSet x, ZMod.stdAddChar (finZModEquiv n l)) =
      Complex.exp (Complex.I * ∑ l ∈ supportSet x, (l.1 : ℂ) * (theta n : ℂ)) := by
    rw [Finset.mul_sum, Complex.exp_sum]
    refine prod_congr rfl fun l _ => ?_
    rw [stdAddChar_eq_exp_theta]
    have hval : (finZModEquiv n l).val = l.1 := by
      rw [← finZModEquiv_symm_val n (finZModEquiv n l), Equiv.symm_apply_apply]
    rw [hval]; congr 1; ring
  rw [hsum, ← Complex.exp_neg]
  congr 1
  simp only [etaAngle, Complex.ofReal_neg, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_natCast]
  ring

/-- Initial state `|ψ₀⟩ = n^{-1/2} ∑_j |j, 0⟩` of Algorithm 1 (`R3.tex:467`). -/
noncomputable def algorithm1Init (n : ℕ) : ValueState (Fin n) (ZMod n) Unit :=
  WithLp.toLp 2 fun p => if p.2.1 = 0 then (((Real.sqrt n)⁻¹ : ℝ) : ℂ) else 0

theorem norm_algorithm1Init (n : ℕ) [NeZero n] : ‖algorithm1Init n‖ = 1 := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.norm_sq_eq, one_pow, Fintype.sum_prod_type]
  have hinner : ∀ i : Fin n,
      (∑ p : ZMod n × Unit, ‖(algorithm1Init n).ofLp (i, p)‖ ^ 2) = (n : ℝ)⁻¹ := fun i => by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_unique, algorithm1Init]
    rw [Finset.sum_eq_single_of_mem (0 : ZMod n) (mem_univ _)]
    · simp [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hnR.le]
    · intro b _ hb; simp [hb]
  simp_rw [hinner]
  simp [hnR.ne']

private def alg1AnsEquiv (n : ℕ) :
    (Fin n × ZMod n × Unit) ≃ (Fin n × Unit) × ZMod n where
  toFun := fun (i, b, u) => ((i, u), b)
  invFun := fun ((i, u), b) => (i, b, u)
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl

private def alg1IdxEquiv (n : ℕ) :
    (Fin n × ZMod n × Unit) ≃ (ZMod n × Unit) × Fin n where
  toFun := fun (i, b, u) => ((b, u), i)
  invFun := fun ((b, u), i) => (i, b, u)
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl

private noncomputable def alg1F (n : ℕ) [NeZero n] :
    ValueState (Fin n) (ZMod n) Unit ≃ₗᵢ[ℂ] ValueState (Fin n) (ZMod n) Unit :=
  fiberUnitary (alg1AnsEquiv n) (fun _ => qftEquiv n)

private noncomputable def alg1Uans1 (n : ℕ) [NeZero n] :
    ValueState (Fin n) (ZMod n) Unit ≃ₗᵢ[ℂ] ValueState (Fin n) (ZMod n) Unit :=
  fiberUnitary (alg1AnsEquiv n) (fun _ => addStep (1 : ZMod n))

private noncomputable def alg1Ushift (n : ℕ) [NeZero n] (a : ZMod n) :
    ValueState (Fin n) (ZMod n) Unit ≃ₗᵢ[ℂ] ValueState (Fin n) (ZMod n) Unit :=
  fiberUnitary (alg1IdxEquiv n) (fun _ => shiftUnitary n a)

private noncomputable def alg1StepLeft (n : ℕ) [NeZero n] (a : ZMod n) :
    ValueState (Fin n) (ZMod n) Unit ≃ₗᵢ[ℂ] ValueState (Fin n) (ZMod n) Unit :=
  (alg1F n).trans (alg1Ushift n a)

private noncomputable def alg1StepRight (n : ℕ) [NeZero n] (a : ZMod n) :
    ValueState (Fin n) (ZMod n) Unit ≃ₗᵢ[ℂ] ValueState (Fin n) (ZMod n) Unit :=
  (alg1Ushift n (-a)).trans (alg1F n).symm

/-- Step unitaries of Algorithm 1 before the final basis change (for `n ≥ 1`, `n - 1` queries,
at literal modulus `d = n`). -/
noncomputable def algorithm1StepUnitary (n : ℕ) [NeZero n] (t : ℕ) :
    ValueState (Fin n) (ZMod n) Unit ≃ₗᵢ[ℂ] ValueState (Fin n) (ZMod n) Unit :=
  if n = 1 then LinearIsometryEquiv.refl ℂ _
  else if t = 0 then (alg1Uans1 n).trans (alg1StepRight n (1 : ZMod n))
  else if t < n - 1 then
    (alg1StepLeft n (t : ZMod n)).trans
      ((alg1Uans1 n).trans (alg1StepRight n ((t + 1 : ℕ) : ZMod n)))
  else alg1StepLeft n ((n - 1 : ℕ) : ZMod n)

/-- Raw final state of Algorithm 1 (before applying `F_n†` or measuring `{P_j}`):
equals `e^{i η_x} |φ_k⟩ |n - 1⟩` where `k = |x| mod n` (`R3.tex:454-457`). -/
theorem algorithm1_raw_finalState (n : ℕ) [NeZero n] (x : BitString n) :
    runValue (modAddStep n) (fun t => (algorithm1StepUnitary n t).toLinearIsometry)
        (algorithm1Init n) x (n - 1) =
      WithLp.toLp 2 fun (j, b, _) =>
        if b = ((n - 1 : ℕ) : ZMod n) then
          Complex.exp (Complex.I * (etaAngle x : ℂ)) *
            (fourierKet n (modFun n n x)).ofLp (finZModEquiv n j)
        else 0 := by
  by_cases hn1 : n = 1
  · subst hn1
    rw [show 1 - 1 = 0 from rfl, runValue_modAddStep_zero]
    ext ⟨j, b, u⟩
    have hj : j = 0 := Subsingleton.elim _ _
    have hb : b = 0 := Subsingleton.elim _ _
    have hfj : finZModEquiv 1 j = 0 := Subsingleton.elim _ _
    have h0 : ((1 - 1 : ℕ) : ZMod 1) = 0 := Subsingleton.elim _ _
    have hS : supportSet x = ∅ ∨ supportSet x = {0} := by
      by_cases hx : x 0 = true
      · right; ext k; have hk : k = 0 := Subsingleton.elim _ _; subst hk; simp [supportSet, hx]
      · left; ext k; have hk : k = 0 := Subsingleton.elim _ _; subst hk; simp [supportSet, hx]
    have heta : etaAngle x = 0 := by
      rcases hS with hS | hS <;> simp [etaAngle, hS]
    have hfk : (fourierKet 1 (modFun 1 1 x)).ofLp 0 = 1 := by
      have hm : modFun 1 1 x = 0 := Subsingleton.elim _ _
      rw [hm, fourierKet_apply]; simp
    subst hj; subst hb
    simp only [hfj, h0, hfk, algorithm1StepUnitary, algorithm1Init, heta]
    simp
  have hn2 : 2 ≤ n := by have := NeZero.pos n; omega
  let stateAt (t : ℕ) : ValueState (Fin n) (ZMod n) Unit :=
    WithLp.toLp 2 fun (j, b, _) =>
      if b = (t : ZMod n) then
        (((Real.sqrt n)⁻¹ : ℝ) : ℂ) *
          ∏ a ∈ Finset.Icc 1 t,
            if x ((finZModEquiv n).symm (finZModEquiv n j - (a : ZMod n)))
            then ZMod.stdAddChar (a : ZMod n) else 1
      else 0
  have hOhat : ∀ (ψ : ValueState (Fin n) (ZMod n) Unit) (i' : Fin n) (b' : ZMod n) (u' : Unit),
      (alg1F n (modAddOracle n x ((alg1F n).symm ψ))).ofLp (i', b', u') =
        (if x i' then ZMod.stdAddChar b' else 1) * ψ.ofLp (i', b', u') := fun ψ i' b' u' => by
    unfold alg1F
    rw [fiberUnitary_apply]
    change (qftEquiv n (WithLp.toLp 2 fun a =>
        (modAddOracle n x ((fiberUnitary (alg1AnsEquiv n) (fun _ => qftEquiv n)).symm ψ)).ofLp
          (i', a, u'))).ofLp b' = _
    have hslice : (WithLp.toLp 2 fun a : ZMod n =>
        (modAddOracle n x ((fiberUnitary (alg1AnsEquiv n) (fun _ => qftEquiv n)).symm ψ)).ofLp
          (i', a, u')) =
        modAddStep n (x i') ((qftEquiv n).symm (WithLp.toLp 2 fun a => ψ.ofLp (i', a, u'))) := by
      ext a
      rw [WithLp.ofLp_toLp, modAddOracle_apply, modAddStep_apply, fiberUnitary_symm_apply]
      rfl
    rw [hslice, qft_modAddStep_qft_symm]
  have hshift_apply : ∀ (a : ZMod n) (ψ : ValueState (Fin n) (ZMod n) Unit)
      (j : Fin n) (b : ZMod n) (u : Unit),
      (alg1Ushift n a ψ).ofLp (j, b, u) =
        ψ.ofLp ((finZModEquiv n).symm (finZModEquiv n j - a), b, u) := fun a ψ j b u => by
    simp only [alg1Ushift, fiberUnitary_apply, alg1IdxEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
    rw [shiftUnitary_apply, WithLp.ofLp_toLp]
  have hUans1_apply : ∀ (ψ : ValueState (Fin n) (ZMod n) Unit) (j : Fin n) (b : ZMod n) (u : Unit),
      (alg1Uans1 n ψ).ofLp (j, b, u) = ψ.ofLp (j, b - 1, u) := fun ψ j b u => by
    simp [alg1Uans1, fiberUnitary_apply, alg1AnsEquiv]
  have hstep : ∀ (t : ℕ) (a : ZMod n),
      alg1StepLeft n a (modAddOracle n x (alg1StepRight n a (alg1Uans1 n (stateAt t)))) =
        WithLp.toLp 2 fun (j, b, _) =>
          if b = ((t : ZMod n) + 1) then
            (if x ((finZModEquiv n).symm (finZModEquiv n j - a)) then ZMod.stdAddChar b else 1) *
              ((((Real.sqrt n)⁻¹ : ℝ) : ℂ) *
                ∏ r ∈ Finset.Icc 1 t,
                  if x ((finZModEquiv n).symm (finZModEquiv n j - (r : ZMod n)))
                  then ZMod.stdAddChar (r : ZMod n) else 1)
          else 0 := by
    intro t a
    ext ⟨j, b, u⟩
    simp only [alg1StepLeft, alg1StepRight, LinearIsometryEquiv.trans_apply]
    rw [hshift_apply, hOhat, hshift_apply, hUans1_apply]
    simp only [stateAt, Equiv.apply_symm_apply, sub_neg_eq_add, sub_add_cancel]
    by_cases hb : b = (t : ZMod n) + 1
    · simp [hb]
    · have hb1 : b - 1 ≠ (t : ZMod n) := fun h => hb (eq_add_of_sub_eq h)
      simp [hb, hb1]
  have hind : ∀ t, t < n - 1 →
      runValue (modAddStep n) (fun s => (algorithm1StepUnitary n s).toLinearIsometry)
          (algorithm1Init n) x t =
        alg1StepRight n ((t + 1 : ℕ) : ZMod n) (alg1Uans1 n (stateAt t)) := by
    intro t ht
    induction t with
    | zero =>
      rw [runValue_modAddStep_zero]
      have hU0 : algorithm1StepUnitary n 0 =
          (alg1Uans1 n).trans (alg1StepRight n (1 : ZMod n)) := by
        unfold algorithm1StepUnitary
        simp [hn1]
      rw [hU0]
      simp only [LinearIsometryEquiv.trans_apply, Nat.zero_add, Nat.cast_one]
      congr 2
      ext ⟨j, b, u⟩
      simp [stateAt, algorithm1Init]
    | succ t ih =>
      rw [runValue_modAddStep_succ, ih (by omega)]
      have hUt : algorithm1StepUnitary n (t + 1) =
          (alg1StepLeft n ((t + 1 : ℕ) : ZMod n)).trans
            ((alg1Uans1 n).trans (alg1StepRight n (((t + 1) + 1 : ℕ) : ZMod n))) := by
        unfold algorithm1StepUnitary
        simp [hn1, ht]
      rw [hUt]
      simp only [LinearIsometryEquiv.trans_apply]
      congr 2
      rw [hstep t ((t + 1 : ℕ) : ZMod n)]
      ext ⟨j, b, u⟩
      simp only [stateAt, Nat.cast_add, Nat.cast_one]
      by_cases hb : b = (t : ZMod n) + 1
      · simp only [hb, ↓reduceIte]
        rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ t + 1)]
        have hcast : ((t + 1 : ℕ) : ZMod n) = (t : ZMod n) + 1 := by push_cast; rfl
        rw [hcast]; ring
      · simp [hb]
  obtain ⟨m₀, hm₀⟩ : ∃ m₀, n - 1 = m₀ + 1 := ⟨n - 2, by omega⟩
  rw [hm₀, runValue_modAddStep_succ, hind m₀ (by omega)]
  have hUlast : algorithm1StepUnitary n (m₀ + 1) = alg1StepLeft n ((n - 1 : ℕ) : ZMod n) := by
    unfold algorithm1StepUnitary
    have hne0 : n - 1 ≠ 0 := by omega
    simp [hn1, hne0, ← hm₀]
  rw [hUlast, ← hm₀, hstep m₀ ((n - 1 : ℕ) : ZMod n)]
  ext ⟨j, b, u⟩
  have hcast : (m₀ : ZMod n) + 1 = ((n - 1 : ℕ) : ZMod n) := by
    rw [hm₀]; push_cast; rfl
  rw [hcast]
  by_cases hb : b = ((n - 1 : ℕ) : ZMod n)
  · simp only [hb, ↓reduceIte]
    have hprod : (if x ((finZModEquiv n).symm (finZModEquiv n j - ((n - 1 : ℕ) : ZMod n)))
          then ZMod.stdAddChar ((n - 1 : ℕ) : ZMod n) else 1) *
        ((((Real.sqrt n)⁻¹ : ℝ) : ℂ) *
          ∏ r ∈ Finset.Icc 1 m₀,
            if x ((finZModEquiv n).symm (finZModEquiv n j - (r : ZMod n)))
            then ZMod.stdAddChar (r : ZMod n) else 1) =
        (((Real.sqrt n)⁻¹ : ℝ) : ℂ) *
          ∏ r ∈ Finset.Icc 1 (n - 1),
            if x ((finZModEquiv n).symm (finZModEquiv n j - (r : ZMod n)))
            then ZMod.stdAddChar (r : ZMod n) else 1 := by
      rw [hm₀, Finset.prod_Icc_succ_top (by omega : 1 ≤ m₀ + 1), ← hm₀]
      ring
    rw [hprod, algorithm1_phase_prod, fourierKet_apply, ← stdAddChar_eq_exp_theta]
    have heta : Complex.exp (Complex.I * (etaAngle x : ℂ)) =
        ZMod.stdAddChar (- ∑ l ∈ supportSet x, finZModEquiv n l) := by
      rw [AddChar.map_neg_eq_inv, stdAddChar_sum]
      have hsum : (∏ l ∈ supportSet x, ZMod.stdAddChar (finZModEquiv n l)) =
          Complex.exp (Complex.I * ∑ l ∈ supportSet x, (l.1 : ℂ) * (theta n : ℂ)) := by
        rw [Finset.mul_sum, Complex.exp_sum]
        refine prod_congr rfl fun l _ => ?_
        rw [stdAddChar_eq_exp_theta]
        have hval : (finZModEquiv n l).val = l.1 := by
          rw [← finZModEquiv_symm_val n (finZModEquiv n l), Equiv.symm_apply_apply]
        rw [hval]; congr 1; ring
      rw [hsum, ← Complex.exp_neg]
      congr 1
      simp only [etaAngle, Complex.ofReal_neg, Complex.ofReal_sum, Complex.ofReal_mul,
        Complex.ofReal_natCast]
      ring
    rw [heta]; ring
  · simp [hb]

/-- **Algorithm 1** (`R3.tex:461-479`) as a `QuantumQueryAlgorithm` with literal POVM
`{P_j ⊗ I}` on the first register, at literal modulus `d = n`. -/
noncomputable def algorithm1QQA (n : ℕ) [NeZero n] :
    QuantumQueryAlgorithm n n Unit (ZMod n) (n - 1) where
  init := algorithm1Init n
  norm_init := norm_algorithm1Init n
  unitary := algorithm1StepUnitary n
  povm :=
    { effect := fun a =>
        Matrix.of fun p q =>
          if p.2 = q.2 then fourierProj n a (finZModEquiv n p.1) (finZModEquiv n q.1) else 0
      posSemidef := fun a => by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨?_, fun v => ?_⟩
        · ext p q
          simp only [Matrix.conjTranspose_apply, Matrix.of_apply, fourierProj_apply]
          by_cases h : p.2 = q.2
          · simp [h, mul_comm]
          · have h' : q.2 ≠ p.2 := fun hqp => h hqp.symm
            simp [h, h']
        · have hquad : star v ⬝ᵥ (Matrix.of (fun p q : Fin n × ZMod n × Unit =>
              if p.2 = q.2 then fourierProj n a (finZModEquiv n p.1) (finZModEquiv n q.1)
              else 0) *ᵥ v) =
              ∑ bw : ZMod n × Unit,
                (∑ j : Fin n, star (v (j, bw)) * (fourierKet n a).ofLp (finZModEquiv n j)) *
                  star (∑ j : Fin n,
                    star (v (j, bw)) * (fourierKet n a).ofLp (finZModEquiv n j)) := by
            simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.star_apply, fourierProj_apply]
            rw [Fintype.sum_prod_type]
            rw [Finset.sum_comm]
            refine sum_congr rfl fun bw _ => ?_
            simp only [star_sum, star_mul', star_star]
            rw [Finset.sum_mul]
            refine sum_congr rfl fun j _ => ?_
            rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
            refine sum_congr rfl fun k _ => ?_
            rw [Finset.sum_eq_single_of_mem bw (mem_univ _)]
            · simp only [↓reduceIte]; ring
            · intro bw' _ hbw'; simp [hbw'.symm]
          rw [hquad]
          refine Finset.sum_nonneg fun bw _ => ?_
          rw [Complex.star_def, Complex.mul_conj']
          exact_mod_cast sq_nonneg ‖∑ j : Fin n,
            star (v (j, bw)) * (fourierKet n a).ofLp (finZModEquiv n j)‖
      sum_effect := by
        ext p q
        simp only [Matrix.sum_apply, Matrix.of_apply, Matrix.one_apply]
        by_cases h : p.2 = q.2
        · simp only [h, ↓reduceIte]
          have hsum := congrFun (congrFun (fourierPOVM n).sum_effect
            (finZModEquiv n p.1)) (finZModEquiv n q.1)
          simp only [Matrix.sum_apply, fourierPOVM_effect, Matrix.one_apply] at hsum
          rw [hsum]
          by_cases h1 : p.1 = q.1
          · have hpq : p = q := Prod.ext h1 h
            simp [hpq]
          · have hpq : p ≠ q := fun he => h1 (congrArg Prod.fst he)
            have hne : finZModEquiv n p.1 ≠ finZModEquiv n q.1 := fun he =>
              h1 ((finZModEquiv n).injective he)
            simp [hne, hpq]
        · have hpq : p ≠ q := fun he => h (congrArg Prod.snd he)
          simp [h, hpq] }

/-- **Correctness of Algorithm 1** (`R3.tex:460`): `algorithm1QQA n` computes `MOD_n^n`
exactly in `n - 1` queries at literal modulus `d = n`. -/
theorem algorithm1QQA_computesExactly (n : ℕ) [NeZero n] :
    (algorithm1QQA n).ComputesExactly (modFun n n) := fun x => by
  change ((algorithm1QQA n).povm.prob ((algorithm1QQA n).finalState x) (modFun n n x)) = 1
  have hfin : (algorithm1QQA n).finalState x =
      WithLp.toLp 2 fun (j, b, _) =>
        if b = ((n - 1 : ℕ) : ZMod n) then
          Complex.exp (Complex.I * (etaAngle x : ℂ)) *
            (fourierKet n (modFun n n x)).ofLp (finZModEquiv n j)
        else 0 :=
    algorithm1_raw_finalState n x
  rw [POVM.prob, hfin]
  simp only [algorithm1QQA, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Pi.star_apply, fourierProj_apply]
  have hnorm_fk : ∑ j : Fin n,
      star ((fourierKet n (modFun n n x)).ofLp (finZModEquiv n j)) *
        (fourierKet n (modFun n n x)).ofLp (finZModEquiv n j) = 1 := by
    have h1 := inner_fourierKet n (modFun n n x) (modFun n n x)
    simp only [↓reduceIte, PiLp.inner_apply, RCLike.inner_apply] at h1
    rw [← h1, ← Equiv.sum_comp (finZModEquiv n)]
    refine sum_congr rfl fun j _ => ?_
    simp [mul_comm]
  have hexp_norm : star (Complex.exp (Complex.I * (etaAngle x : ℂ))) *
      Complex.exp (Complex.I * (etaAngle x : ℂ)) = 1 := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.norm_exp_I_mul_ofReal, one_pow, Complex.ofReal_one]
  have hsum : (∑ p : Fin n × ZMod n × Unit,
      star (if p.2.1 = ((n - 1 : ℕ) : ZMod n) then
          Complex.exp (Complex.I * (etaAngle x : ℂ)) *
            (fourierKet n (modFun n n x)).ofLp (finZModEquiv n p.1)
        else 0) *
      ∑ q : Fin n × ZMod n × Unit,
        (if p.2 = q.2 then
            (fourierKet n (modFun n n x)).ofLp (finZModEquiv n p.1) *
              star ((fourierKet n (modFun n n x)).ofLp (finZModEquiv n q.1))
          else 0) *
        (if q.2.1 = ((n - 1 : ℕ) : ZMod n) then
            Complex.exp (Complex.I * (etaAngle x : ℂ)) *
              (fourierKet n (modFun n n x)).ofLp (finZModEquiv n q.1)
          else 0)) = 1 := by
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    have hbw : ∀ bw : ZMod n × Unit,
        (∑ j : Fin n,
          star (if bw.1 = ((n - 1 : ℕ) : ZMod n) then
              Complex.exp (Complex.I * (etaAngle x : ℂ)) *
                (fourierKet n (modFun n n x)).ofLp (finZModEquiv n j)
            else 0) *
          ∑ q : Fin n × ZMod n × Unit,
            (if bw = q.2 then
                (fourierKet n (modFun n n x)).ofLp (finZModEquiv n j) *
                  star ((fourierKet n (modFun n n x)).ofLp (finZModEquiv n q.1))
              else 0) *
            (if q.2.1 = ((n - 1 : ℕ) : ZMod n) then
                Complex.exp (Complex.I * (etaAngle x : ℂ)) *
                  (fourierKet n (modFun n n x)).ofLp (finZModEquiv n q.1)
              else 0)) =
        if bw = (((n - 1 : ℕ) : ZMod n), ()) then 1 else 0 := fun ⟨b, u⟩ => by
      by_cases hb : b = ((n - 1 : ℕ) : ZMod n)
      · subst hb
        have hu : u = () := Subsingleton.elim _ _
        subst hu
        simp only [↓reduceIte]
        have hinner : ∀ j : Fin n,
            (∑ q : Fin n × ZMod n × Unit,
              (if (((n - 1 : ℕ) : ZMod n), ()) = q.2 then
                  (fourierKet n (modFun n n x)).ofLp (finZModEquiv n j) *
                    star ((fourierKet n (modFun n n x)).ofLp (finZModEquiv n q.1))
                else 0) *
              (if q.2.1 = ((n - 1 : ℕ) : ZMod n) then
                  Complex.exp (Complex.I * (etaAngle x : ℂ)) *
                    (fourierKet n (modFun n n x)).ofLp (finZModEquiv n q.1)
                else 0)) =
            (fourierKet n (modFun n n x)).ofLp (finZModEquiv n j) *
              Complex.exp (Complex.I * (etaAngle x : ℂ)) := fun j => by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          rw [Finset.sum_eq_single_of_mem (((n - 1 : ℕ) : ZMod n), ()) (mem_univ _)]
          · simp only [↓reduceIte]
            calc
              (∑ k : Fin n,
                (fourierKet n (modFun n n x)).ofLp (finZModEquiv n j) *
                  star ((fourierKet n (modFun n n x)).ofLp (finZModEquiv n k)) *
                  (Complex.exp (Complex.I * (etaAngle x : ℂ)) *
                    (fourierKet n (modFun n n x)).ofLp (finZModEquiv n k))) =
                (fourierKet n (modFun n n x)).ofLp (finZModEquiv n j) *
                  Complex.exp (Complex.I * (etaAngle x : ℂ)) *
                  ∑ k : Fin n,
                    star ((fourierKet n (modFun n n x)).ofLp (finZModEquiv n k)) *
                      (fourierKet n (modFun n n x)).ofLp (finZModEquiv n k) := by
                rw [Finset.mul_sum]
                refine sum_congr rfl fun k _ => by ring
              _ = _ := by rw [hnorm_fk, mul_one]
          · intro bw' _ hne; simp [hne.symm]
        simp_rw [hinner]
        calc
          (∑ j : Fin n,
            star (Complex.exp (Complex.I * (etaAngle x : ℂ)) *
                (fourierKet n (modFun n n x)).ofLp (finZModEquiv n j)) *
              ((fourierKet n (modFun n n x)).ofLp (finZModEquiv n j) *
                Complex.exp (Complex.I * (etaAngle x : ℂ)))) =
            (star (Complex.exp (Complex.I * (etaAngle x : ℂ))) *
                Complex.exp (Complex.I * (etaAngle x : ℂ))) *
              ∑ j : Fin n,
                star ((fourierKet n (modFun n n x)).ofLp (finZModEquiv n j)) *
                  (fourierKet n (modFun n n x)).ofLp (finZModEquiv n j) := by
            rw [Finset.mul_sum]
            refine sum_congr rfl fun j _ => by rw [star_mul']; ring
          _ = 1 := by rw [hexp_norm, hnorm_fk, mul_one]
      · simp [hb]
    simp_rw [hbw]
    rw [Finset.sum_ite_eq']
    simp
  rw [hsum, Complex.one_re]

/-- Algorithm 1 as a `ReadoutAlgorithm` (appending `F_n† ⊗ I` to the final unitary), computing
`MOD_n^n` in `n - 1` queries at literal modulus `d = n`. -/
theorem readoutComputableInMod_mod_self (n : ℕ) [NeZero n] :
    ReadoutComputableInMod n (modFun n n) (n - 1) := by
  let eIdx : (Fin n × ZMod n × Unit) ≃ (ZMod n × Unit) × Fin n :=
    { toFun := fun (i, b, u) => ((b, u), i)
      invFun := fun ((b, u), i) => (i, b, u)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  let eFin : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ZMod n) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (finZModEquiv n)
  let Fidx : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) :=
    (eFin.trans (fourierTransform n)).trans eFin.symm
  let FidxLift := fiberUnitary eIdx (fun _ => Fidx.symm)
  let U' : ℕ → ValueState (Fin n) (ZMod n) Unit ≃ₗᵢ[ℂ] ValueState (Fin n) (ZMod n) Unit :=
    fun t =>
      if t = n - 1 then (algorithm1StepUnitary n t).trans FidxLift
      else algorithm1StepUnitary n t
  let A : ReadoutAlgorithm n n Unit (ZMod n) (n - 1) :=
    { init := algorithm1Init n
      norm_init := norm_algorithm1Init n
      unitary := U'
      readout := fun (j, _, _) => finZModEquiv n j }
  refine ⟨Unit, inferInstance, A, fun x ⟨j, b, u⟩ hne => ?_⟩
  have hrun_lt : ∀ t, t < n - 1 →
      runValue (modAddStep n) (fun s => (U' s).toLinearIsometry) (algorithm1Init n) x t =
        runValue (modAddStep n) (fun s => (algorithm1StepUnitary n s).toLinearIsometry)
          (algorithm1Init n) x t := by
    intro t ht
    induction t with
    | zero =>
      rw [runValue_modAddStep_zero, runValue_modAddStep_zero]
      simp [U', ht.ne]
    | succ t ih =>
      rw [runValue_modAddStep_succ, runValue_modAddStep_succ, ih (by omega)]
      simp [U', ht.ne]
  have hfin : A.finalState x =
      FidxLift (runValue (modAddStep n) (fun s => (algorithm1StepUnitary n s).toLinearIsometry)
        (algorithm1Init n) x (n - 1)) := by
    rw [ReadoutAlgorithm.finalState_eq_runValue]
    dsimp only [A]
    by_cases h0 : n - 1 = 0
    · rw [h0, runValue_modAddStep_zero, runValue_modAddStep_zero]
      simp [U', h0]
    · obtain ⟨t₀, ht₀⟩ : ∃ t₀, n - 1 = t₀ + 1 := Nat.exists_eq_succ_of_ne_zero h0
      rw [ht₀, runValue_modAddStep_succ, runValue_modAddStep_succ, hrun_lt t₀ (by omega)]
      simp [U', ht₀]
  rw [hfin, algorithm1_raw_finalState]
  simp only [FidxLift, fiberUnitary_apply, eIdx, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  by_cases hb : b = ((n - 1 : ℕ) : ZMod n)
  · subst hb
    have hslice : (WithLp.toLp 2 fun i : Fin n =>
        if ((n - 1 : ℕ) : ZMod n) = ((n - 1 : ℕ) : ZMod n) then
          Complex.exp (Complex.I * (etaAngle x : ℂ)) *
            (fourierKet n (modFun n n x)).ofLp (finZModEquiv n i)
        else 0) =
        Complex.exp (Complex.I * (etaAngle x : ℂ)) •
          eFin.symm (fourierKet n (modFun n n x)) := by
      ext i
      simp [eFin]
    rw [hslice, map_smul, PiLp.smul_apply, smul_eq_mul]
    have hinv : Fidx.symm (eFin.symm (fourierKet n (modFun n n x))) =
        eFin.symm (ket (modFun n n x)) := by
      apply Fidx.injective
      simp only [LinearIsometryEquiv.apply_symm_apply, Fidx, LinearIsometryEquiv.trans_apply]
      rw [← fourierTransform_symm_fourierKet n (modFun n n x),
        LinearIsometryEquiv.apply_symm_apply]
    rw [hinv]
    have hne' : finZModEquiv n j ≠ modFun n n x := hne
    simp [eFin, ket_apply, hne']
  · have hzero : (WithLp.toLp 2 fun i : Fin n =>
        if b = ((n - 1 : ℕ) : ZMod n) then
          Complex.exp (Complex.I * (etaAngle x : ℂ)) *
            (fourierKet n (modFun n n x)).ofLp (finZModEquiv n i)
        else 0) = 0 := by ext i; simp [hb]
    rw [hzero, map_zero]; rfl

end Algorithm1

/-! ### Algorithm 2, Theorem 1, and Conjecture 1 (`R3.tex:484-518`) -/

section Theorem1

private def blockEmb {n m : ℕ} (i : ℕ) (h : (i + 1) * m ≤ n) : Fin m ↪ Fin n :=
  ⟨fun j => ⟨i * m + j.1, by have := j.2; nlinarith⟩, fun a b heq => by
    have hv : i * m + a.1 = i * m + b.1 := by simpa using congrArg Fin.val heq
    exact Fin.ext (by omega)⟩

private theorem weight_mod_blocks {n m : ℕ} (hm : 0 < m) (x : BitString n) :
    weight x = (∑ i : Fin (n / m), weight (x ∘ blockEmb i.1 (by
        have h1 : (i.1 + 1) * m ≤ (n / m) * m := Nat.mul_le_mul_right m i.2
        exact h1.trans (Nat.div_mul_le_self n m)))) +
      weight (fun j : Fin (n % m) => x ⟨(n / m) * m + j.1, by
        have := Nat.div_add_mod n m; rw [mul_comm] at this; omega⟩) := by
  let c := n / m
  let q := n % m
  have hdiv : c * m + q = n := by
    have := Nat.div_add_mod n m; rw [mul_comm] at this; exact this
  have hsplit : (Finset.univ.filter (fun p : Fin n => x p = true)).card =
      (Finset.univ.filter (fun p : Fin n => p.1 < c * m ∧ x p = true)).card +
        (Finset.univ.filter (fun p : Fin n => ¬ p.1 < c * m ∧ x p = true)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext p; simp only [Finset.mem_filter, mem_univ, true_and, Finset.mem_union]; tauto
    · rw [Finset.disjoint_filter]; intro p _ h1 h2; exact h2.1 h1.1
  change (Finset.univ.filter (fun p : Fin n => x p = true)).card = _
  rw [hsplit]
  congr 1
  · have hsum_card : (Finset.univ.filter (fun p : Fin n => p.1 < c * m ∧ x p = true)).card =
        ((Finset.univ : Finset (Fin c)).sigma fun i =>
          Finset.univ.filter (fun j : Fin m =>
            x ⟨i.1 * m + j.1, by
              have h1 : (i.1 + 1) * m ≤ c * m := Nat.mul_le_mul_right m i.2
              have := j.2
              nlinarith [Nat.div_mul_le_self n m]⟩ = true)).card := by
      refine Finset.card_bij
        (fun p hp =>
          ⟨⟨p.1 / m, (Nat.div_lt_iff_lt_mul hm).mpr (Finset.mem_filter.mp hp).2.1⟩,
           ⟨p.1 % m, Nat.mod_lt _ hm⟩⟩)
        (fun p hp => by
          have h := (Finset.mem_filter.mp hp).2
          refine Finset.mem_sigma.mpr ⟨mem_univ _, Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
          have hEq : p.1 / m * m + p.1 % m = p.1 := by
            have := Nat.div_add_mod p.1 m; rw [mul_comm] at this; exact this
          simpa [Fin.ext_iff, hEq] using h.2)
        (fun p₁ _ p₂ _ heq => by
          have h1 : p₁.1 / m = p₂.1 / m := congrArg (fun z => z.1.1) heq
          have h2 : p₁.1 % m = p₂.1 % m := congrArg (fun z => z.2.1) heq
          have hd1 := Nat.div_add_mod p₁.1 m
          have hd2 := Nat.div_add_mod p₂.1 m
          exact Fin.ext (by nlinarith))
        (fun ⟨i, j⟩ hij => by
          have hj := (Finset.mem_filter.mp (Finset.mem_sigma.mp hij).2).2
          have hlt : i.1 * m + j.1 < c * m := by
            have h1 : (i.1 + 1) * m ≤ c * m := Nat.mul_le_mul_right m i.2
            have := j.2
            nlinarith
          refine ⟨⟨i.1 * m + j.1, by omega⟩,
            Finset.mem_filter.mpr ⟨mem_univ _, hlt, hj⟩, ?_⟩
          refine Sigma.ext ?_ (heq_of_eq ?_)
          · apply Fin.ext; dsimp
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt j.2, Nat.zero_add]
          · apply Fin.ext; dsimp
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.2])
    rw [hsum_card, Finset.card_sigma]
    rfl
  · refine Finset.card_bij
      (fun p hp => (⟨p.1 - c * m, by have := (Finset.mem_filter.mp hp).2.1; omega⟩ : Fin q))
      (fun p hp => by
        have h := (Finset.mem_filter.mp hp).2
        refine Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩
        have h1 := h.1; have hp2 := p.2
        have hEq : (n / m) * m + (p.1 - c * m) = p.1 := by dsimp only [c] at *; omega
        simpa [Fin.ext_iff, hEq] using h.2)
      (fun p₁ hp₁ p₂ hp₂ heq => by
        have h1 := (Finset.mem_filter.mp hp₁).2.1
        have h2 := (Finset.mem_filter.mp hp₂).2.1
        have hv : p₁.1 - c * m = p₂.1 - c * m := congrArg Fin.val heq
        exact Fin.ext (by omega))
      (fun j hj => ⟨⟨c * m + j.1, by have := j.2; dsimp only [c, q] at *; omega⟩,
        Finset.mem_filter.mpr ⟨mem_univ _, Nat.not_lt.mpr (Nat.le_add_right _ _),
          (Finset.mem_filter.mp hj).2⟩,
        Fin.ext (by dsimp; omega)⟩)

/-- **Algorithm 2** (`R3.tex:484-511`): computes `MOD_m^n` in `⌈n (1 - 1 / m)⌉` queries at
modulus `d = m` for `1 < m ≤ n`. -/
theorem readoutComputableInMod_mod {n m : ℕ} [NeZero m] (hm : 1 < m) (hmn : m ≤ n) :
    ReadoutComputableInMod m (modFun n m) (Nat.ceil ((n : ℝ) * (1 - 1 / (m : ℝ)))) := by
  have hm0 : 0 < m := by omega
  have : NeZero n := ⟨by omega⟩
  rw [nat_ceil_one_sub_inv_eq hm0]
  let c := n / m
  let q := n % m
  have hdiv : c * m + q = n := by
    have := Nat.div_add_mod n m; rw [mul_comm] at this; exact this
  have hblocks : ∀ (k : ℕ) (hk : k ≤ c),
      ReadoutComputableInMod m
        (fun x : BitString n =>
          ∑ i : Fin k, modFun m m (x ∘ blockEmb i.1 (by
            have h1 : (i.1 + 1) * m ≤ c * m := Nat.mul_le_mul_right m (lt_of_lt_of_le i.2 hk)
            omega)))
        (k * (m - 1)) := by
    intro k hk
    induction k with
    | zero =>
      have h0 : (fun _ : BitString n =>
          ∑ i : Fin 0, modFun m m (fun _ => false)) = fun _ => (0 : ZMod m) := by
        funext _; simp
      simpa using readoutComputableInMod_const (n := n) (d := m) (0 : ZMod m)
    | succ k ih =>
      have hprev := ih (Nat.le_of_succ_le hk)
      let eK : Fin m ↪ Fin n :=
        blockEmb k (by have h1 : (k + 1) * m ≤ c * m := Nat.mul_le_mul_right m hk; omega)
      have hblk := (readoutComputableInMod_mod_self m).subinstance eK
      have hbind := ReadoutComputableInMod.bind
        (f₂ := fun (s : ZMod m) (x : BitString n) => s + modFun m m (x ∘ eK))
        hprev (fun s => show ReadoutComputableInMod m (fun x => s + modFun m m (x ∘ eK)) (m - 1)
          from hblk.map fun b => s + b)
      have hEq : (fun x : BitString n =>
          (∑ i : Fin k, modFun m m (x ∘ blockEmb i.1 (by
            have h1 : (i.1 + 1) * m ≤ c * m :=
              Nat.mul_le_mul_right m (lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk))
            omega))) +
          modFun m m (x ∘ eK)) =
          fun x : BitString n =>
            ∑ i : Fin (k + 1), modFun m m (x ∘ blockEmb i.1 (by
              have h1 : (i.1 + 1) * m ≤ c * m := Nat.mul_le_mul_right m (lt_of_lt_of_le i.2 hk)
              omega)) := by
        funext x
        rw [Fin.sum_univ_castSucc]; rfl
      rw [show (k + 1) * (m - 1) = k * (m - 1) + (m - 1) by ring]
      rwa [hEq] at hbind
  have htail : ∀ (r : ℕ) (hr : r ≤ q),
      ReadoutComputableInMod m
        (fun x : BitString n =>
          ∑ j : Fin r, if x ⟨c * m + j.1, by omega⟩ then (1 : ZMod m) else 0) r := by
    intro r hr
    induction r with
    | zero => simpa using readoutComputableInMod_const (n := n) (d := m) (0 : ZMod m)
    | succ r ih =>
      have hprev := ih (Nat.le_of_succ_le hr)
      have hbit := readoutComputableInMod_coord (n := n) (d := m) (by omega)
        ⟨c * m + r, by omega⟩
      have hbind := ReadoutComputableInMod.bind
        (f₂ := fun (s : ZMod m) (x : BitString n) =>
          s + (if x ⟨c * m + r, by omega⟩ then (1 : ZMod m) else 0))
        hprev (fun s => hbit.map fun (b : Bool) => s + (if b then (1 : ZMod m) else 0))
      have hEq : (fun x : BitString n =>
          (∑ j : Fin r, if x ⟨c * m + j.1, by omega⟩ then (1 : ZMod m) else 0) +
          (if x ⟨c * m + r, by omega⟩ then (1 : ZMod m) else 0)) =
          fun x : BitString n =>
            ∑ j : Fin (r + 1), if x ⟨c * m + j.1, by omega⟩ then (1 : ZMod m) else 0 := by
        funext x
        rw [Fin.sum_univ_castSucc]; rfl
      rwa [hEq] at hbind
  have hcomb := ReadoutComputableInMod.bind
    (f₂ := fun (s : ZMod m) (x : BitString n) =>
      s + ∑ j : Fin q, if x ⟨c * m + j.1, by omega⟩ then (1 : ZMod m) else 0)
    (hblocks c le_rfl) (fun s => (htail q le_rfl).map fun t => s + t)
  have hcount : c * (m - 1) + q = n - c := by
    have hcm : c * (m - 1) + c = c * m := by
      calc c * (m - 1) + c = c * (m - 1 + 1) := by ring
        _ = c * m := by rw [Nat.sub_add_cancel (by omega)]
    omega
  rw [hcount] at hcomb
  have hEq : (fun x : BitString n =>
      (∑ i : Fin c, modFun m m (x ∘ blockEmb i.1 (by
        have h1 : (i.1 + 1) * m ≤ c * m := Nat.mul_le_mul_right m i.2; omega))) +
      ∑ j : Fin q, if x ⟨c * m + j.1, by omega⟩ then (1 : ZMod m) else 0) =
      modFun n m := by
    funext x
    simp only [modFun_apply]
    rw [weight_mod_blocks hm0 x, Nat.cast_add, Nat.cast_sum]
    congr 1
    simp only [weight, Finset.sum_boole]
    rfl
  rwa [hEq] at hcomb

/-- **Theorem 1** (`th:mod`, `R3.tex:515`): for `1 < m ≤ n`, there exists an exact quantum query
algorithm computing `MOD_m^n` in `⌈n (1 - 1 / m)⌉` queries. -/
theorem theorem_mod {n m : ℕ} [NeZero m] (hm : 1 < m) (hmn : m ≤ n) :
    ExactQuantumComputableIn (modFun n m) (Nat.ceil ((n : ℝ) * (1 - 1 / (m : ℝ)))) :=
  (readoutComputableInMod_mod hm hmn).toComputable

/-- **Proof of Conjecture 1** (`con:mod`, `R3.tex:286, 518`):
for `1 < m ≤ n`, `Q_E(MOD_m^n) = ⌈n (1 - 1 / m)⌉`. -/
theorem conjecture_mod_proved : ConjectureMod := fun _ _ _ hm hmn =>
  le_antisymm
    (exactQuantumQueryComplexity_le (theorem_mod hm hmn))
    (exactQuantumQueryComplexity_mod_ge hm hmn)

end Theorem1

/-! ### Corollary 1 (Algorithm 3) and Conjectures 3 & 4 (`R3.tex:521-585`) -/

section Corollary1

/-- **Corollary 1** (`th:lessn`, Algorithm 3, `R3.tex:521-565`): if a symmetric function
`f : BitString n → X` has univariate representation `F` satisfying `F(0) = F(k)` and
`F(n - k) = F(n)` for some `k ∈ {1, ..., n}`, then `Q_E(f) < n`. -/
theorem corollary_lessn {n : ℕ} [NeZero n] {X : Type*} [Fintype X]
    {f : BitString n → X} (hf : IsSymmetricFun f)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (h0 : univariateOf f 0 = univariateOf f k)
    (hn : univariateOf f (n - k) = univariateOf f n) :
    exactQuantumQueryComplexity f < n := by
  have hn_pos : 0 < n := NeZero.pos n
  suffices h : ExactQuantumComputableIn f (n - 1) by
    exact lt_of_le_of_lt (exactQuantumQueryComplexity_le h) (by omega)
  by_cases hkeq : k = n
  · subst hkeq
    have halg := (readoutComputableInMod_mod_self k).map fun (b : ZMod k) => univariateOf f b.val
    refine ReadoutComputableInMod.toComputable (halg.weaken fun x a ha => ?_)
    rw [ha]
    dsimp only [Function.comp_apply]
    rw [modFun_apply]
    by_cases hwn : weight x = k
    · rw [hwn, ZMod.natCast_self, ZMod.val_zero, h0, ← univariateOf_weight hf x, hwn]
    · have hlt : weight x < k := lt_of_le_of_ne (weight_le_length x) hwn
      rw [ZMod.val_natCast_of_lt hlt, univariateOf_weight hf]
  have hkltn : k < n := lt_of_le_of_ne hkn hkeq
  let m₁ : ℕ := n - k
  let m₂ : ℕ := k
  have hm₁ : 1 ≤ m₁ := by omega
  have hm₂ : 1 ≤ m₂ := by omega
  have : NeZero m₁ := ⟨by omega⟩
  have : NeZero m₂ := ⟨by omega⟩
  let d : ℕ := lcmModulus (max 2 n)
  have h2d : 2 ≤ d := Nat.le_of_dvd (lcmModulus_pos _) (dvd_lcmModulus (by omega) (le_max_left 2 n))
  have hm₁d : m₁ ∣ d := dvd_lcmModulus hm₁ (le_trans (by omega) (le_max_right 2 n))
  have hm₂d : m₂ ∣ d := dvd_lcmModulus hm₂ (le_trans hkn (le_max_right 2 n))
  let emb1 : Fin m₁ ↪ Fin n :=
    ⟨fun i => ⟨i.1, by omega⟩, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let emb2 : Fin m₂ ↪ Fin n :=
    ⟨fun i => ⟨m₁ + i.1, by omega⟩, fun a b h => Fin.ext (by
      have hv : m₁ + a.1 = m₁ + b.1 := by simpa using congrArg Fin.val h
      omega)⟩
  have hwt : ∀ x : BitString n, weight x = weight (x ∘ emb1) + weight (x ∘ emb2) := fun x => by
    let e : Fin (m₁ + m₂) ≃ Fin n := finCongr (by omega)
    have hcomp : x ∘ e = fun i : Fin (m₁ + m₂) =>
        if hi : i.1 < m₁ then (x ∘ emb1) ⟨i.1, hi⟩ else (x ∘ emb2) ⟨i.1 - m₁, by omega⟩ := by
      funext i
      dsimp only [Function.comp_apply, e, emb1, emb2, finCongr]
      split_ifs with hi
      · rfl
      · congr 1
        exact Fin.ext (by
          change i.1 = m₁ + (i.1 - m₁)
          omega)
    rw [← weight_comp_equiv e, hcomp, weight_concat]
  have hA := ((readoutComputableInMod_mod_self m₁).subinstance emb1).modulusLift hm₁d
  have hB := ((readoutComputableInMod_mod_self m₂).subinstance emb2).modulusLift hm₂d
  have hAB := hA.bind fun a => hB.map fun b => (a, b)
  let evalBranch (ab : ZMod m₁ × ZMod m₂) (x : BitString n) : X :=
    match (decide (ab.1 = 0), decide (ab.2 = 0)) with
    | (false, false) => univariateOf f (ab.1.val + ab.2.val)
    | (false, true) =>
      if x ⟨m₁, by omega⟩ then univariateOf f (ab.1.val + k) else univariateOf f ab.1.val
    | (true, false) =>
      if x ⟨0, hn_pos⟩ then univariateOf f (m₁ + ab.2.val) else univariateOf f ab.2.val
    | (true, true) =>
      if x ⟨0, hn_pos⟩ then univariateOf f m₁ else univariateOf f 0
  let branch (ab : ZMod m₁ × ZMod m₂) : ReadoutComputableInMod d (evalBranch ab) 1 := by
    dsimp only [evalBranch]
    cases h1 : decide (ab.1 = 0) <;> cases h2 : decide (ab.2 = 0)
    · exact (readoutComputableInMod_const (d := d) _).pad (Nat.zero_le 1)
    · exact (readoutComputableInMod_coord h2d ⟨m₁, by omega⟩).map fun bit =>
        if bit then univariateOf f (ab.1.val + k) else univariateOf f ab.1.val
    · exact (readoutComputableInMod_coord h2d ⟨0, hn_pos⟩).map fun bit =>
        if bit then univariateOf f (m₁ + ab.2.val) else univariateOf f ab.2.val
    · exact (readoutComputableInMod_coord h2d ⟨0, hn_pos⟩).map fun bit =>
        if bit then univariateOf f m₁ else univariateOf f 0
  have hfull := hAB.bind branch
  have hqueries : m₁ - 1 + (m₂ - 1) + 1 = n - 1 := by omega
  rw [hqueries] at hfull
  have hval_zero_or : ∀ {r : ℕ} [NeZero r] (y : BitString r),
      (weight y : ZMod r) = 0 → weight y = 0 ∨ weight y = r := fun {r} _ y hy => by
    have hdvd : r ∣ weight y := (ZMod.natCast_eq_zero_iff _ _).mp hy
    have hle : weight y ≤ r := weight_le_length y
    obtain ⟨q, hq⟩ := hdvd
    rcases q with _ | _ | q
    · left; omega
    · right; omega
    · exfalso; have := NeZero.pos r; nlinarith
  have hconst_of_zero : ∀ {r : ℕ} [NeZero r] (y : BitString r),
      weight y = 0 → ∀ i : Fin r, y i = false := fun y hy i => by
    by_contra h
    have ht : y i = true := Bool.eq_true_of_not_eq_false h
    have hpos : 0 < weight y := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨mem_univ _, ht⟩⟩
    omega
  have hconst_of_full : ∀ {r : ℕ} [NeZero r] (y : BitString r),
      weight y = r → ∀ i : Fin r, y i = true := fun {r} _ y hy i => by
    have hall : Finset.univ.filter (fun j : Fin r => y j = true) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa [weight] using hy)
    have hi : i ∈ Finset.univ.filter (fun j : Fin r => y j = true) := by rw [hall]; exact mem_univ i
    exact (Finset.mem_filter.mp hi).2
  have hval_nz : ∀ {r : ℕ} [NeZero r] (y : BitString r),
      (weight y : ZMod r) ≠ 0 → ((weight y : ZMod r)).val = weight y := fun {r} _ y hy => by
    have hne : weight y ≠ r := fun heq => hy (by rw [heq, ZMod.natCast_self])
    exact ZMod.val_natCast_of_lt (lt_of_le_of_ne (weight_le_length y) hne)
  refine ReadoutComputableInMod.toComputable (hfull.weaken fun x out hout => ?_)
  rw [hout]
  dsimp only [evalBranch, Function.comp_apply]
  simp only [modFun_apply]
  cases h1 : decide ((weight (x ∘ emb1) : ZMod m₁) = 0) <;>
    cases h2 : decide ((weight (x ∘ emb2) : ZMod m₂) = 0)
  · have ha : (weight (x ∘ emb1) : ZMod m₁) ≠ 0 := of_decide_eq_false h1
    have hb : (weight (x ∘ emb2) : ZMod m₂) ≠ 0 := of_decide_eq_false h2
    rw [hval_nz _ ha, hval_nz _ hb, ← hwt x, univariateOf_weight hf]
  · have ha : (weight (x ∘ emb1) : ZMod m₁) ≠ 0 := of_decide_eq_false h1
    have hb : (weight (x ∘ emb2) : ZMod m₂) = 0 := of_decide_eq_true h2
    rw [hval_nz _ ha]
    rcases hval_zero_or (x ∘ emb2) hb with hw2 | hw2
    · have hx : x ⟨m₁, by omega⟩ = false := by
        have h := hconst_of_zero (x ∘ emb2) hw2 ⟨0, hm₂⟩
        change x ⟨m₁ + 0, _⟩ = false at h
        simpa using h
      rw [hx]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show weight (x ∘ emb1) = weight x by rw [hwt x, hw2, add_zero], univariateOf_weight hf]
    · have hx : x ⟨m₁, by omega⟩ = true := by
        have h := hconst_of_full (x ∘ emb2) hw2 ⟨0, hm₂⟩
        change x ⟨m₁ + 0, _⟩ = true at h
        simpa using h
      simp only [hx, ↓reduceIte]
      rw [show weight (x ∘ emb1) + k = weight x by rw [hwt x, hw2], univariateOf_weight hf]
  · have ha : (weight (x ∘ emb1) : ZMod m₁) = 0 := of_decide_eq_true h1
    have hb : (weight (x ∘ emb2) : ZMod m₂) ≠ 0 := of_decide_eq_false h2
    rw [hval_nz _ hb]
    rcases hval_zero_or (x ∘ emb1) ha with hw1 | hw1
    · have hx : x ⟨0, hn_pos⟩ = false := hconst_of_zero (x ∘ emb1) hw1 ⟨0, hm₁⟩
      rw [hx]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show weight (x ∘ emb2) = weight x by rw [hwt x, hw1, zero_add], univariateOf_weight hf]
    · have hx : x ⟨0, hn_pos⟩ = true := hconst_of_full (x ∘ emb1) hw1 ⟨0, hm₁⟩
      simp only [hx, ↓reduceIte]
      rw [show m₁ + weight (x ∘ emb2) = weight x by rw [hwt x, hw1], univariateOf_weight hf]
  · have ha : (weight (x ∘ emb1) : ZMod m₁) = 0 := of_decide_eq_true h1
    have hb : (weight (x ∘ emb2) : ZMod m₂) = 0 := of_decide_eq_true h2
    rcases hval_zero_or (x ∘ emb1) ha with hw1 | hw1
    · have hx : x ⟨0, hn_pos⟩ = false := hconst_of_zero (x ∘ emb1) hw1 ⟨0, hm₁⟩
      rw [hx]; simp only [Bool.false_eq_true, ↓reduceIte]
      rcases hval_zero_or (x ∘ emb2) hb with hw2 | hw2
      · rw [show (0 : ℕ) = weight x by rw [hwt x, hw1, hw2], univariateOf_weight hf]
      · rw [h0, show k = weight x by rw [hwt x, hw1, hw2, zero_add], univariateOf_weight hf]
    · have hx : x ⟨0, hn_pos⟩ = true := hconst_of_full (x ∘ emb1) hw1 ⟨0, hm₁⟩
      simp only [hx, ↓reduceIte]
      rcases hval_zero_or (x ∘ emb2) hb with hw2 | hw2
      · rw [show m₁ = weight x by rw [hwt x, hw1, hw2, add_zero], univariateOf_weight hf]
      · rw [hn, ← univariateOf_weight hf x, hwt x, hw1, hw2, show m₁ + m₂ = n by omega]

/-- **Tightness of Corollary 1** (`R3.tex:522, 564`): for every `n ≥ 1`, there exists a
symmetric function `f : BitString n → ZMod n` satisfying the hypothesis of Corollary 1 whose
exact quantum query complexity equals `n - 1`. -/
theorem corollary_lessn_tight (n : ℕ) [NeZero n] :
    ∃ (f : BitString n → ZMod n), IsSymmetricFun f ∧
      (∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ univariateOf f 0 = univariateOf f k ∧
        univariateOf f (n - k) = univariateOf f n) ∧
      exactQuantumQueryComplexity f = n - 1 := by
  refine ⟨modFun n n, isSymmetricFun_modFun n n,
    ⟨n, NeZero.pos n, le_rfl, ?_, ?_⟩, ?_⟩
  · simp
  · simp
  · by_cases hn1 : n = 1
    · subst hn1
      have h0 : exactQuantumQueryComplexity (modFun 1 1) ≤ 0 :=
        exactQuantumQueryComplexity_le
          ((readoutComputableInMod_mod_self 1).toComputable)
      omega
    · have hlt : 1 < n := by have := NeZero.pos n; omega
      have h := conjecture_mod_proved n n hlt le_rfl
      rw [nat_ceil_one_sub_inv_eq (NeZero.pos n), Nat.div_self (NeZero.pos n)] at h
      exact h

/-- **Evasiveness criterion** (`R3.tex:579-580`): if a symmetric function `f : BitString n → X`
has a unique value at weight `0` or at weight `n`, then `Q_E(f) = n`. -/
theorem evasive_of_boundary_unique {n : ℕ} [NeZero n] {X : Type*} [Fintype X]
    {f : BitString n → X} (hf : IsSymmetricFun f)
    (h : (∀ i : ℕ, 1 ≤ i → i ≤ n → univariateOf f 0 ≠ univariateOf f i) ∨
      (∀ i : ℕ, i < n → univariateOf f n ≠ univariateOf f i)) :
    exactQuantumQueryComplexity f = n := by
  refine le_antisymm (exactQuantumQueryComplexity_le_length f) ?_
  refine le_exactQuantumQueryComplexity ⟨n, exactQuantumComputableIn_full f⟩ fun T hT => ?_
  rcases h with h0 | hn
  · let R : Finset ℕ := Finset.Icc 1 n
    have hcard : R.card = n := by simp [R]
    rw [← hcard]
    refine card_le_of_exact_weight_zero hT R (fun k hk => (Finset.mem_Icc.mp hk).2)
      fun k hk x hx => ?_
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    rw [← univariateOf_weight hf x, hx, ← univariateOf_weight hf (fun _ => false),
      show weight (fun _ : Fin n => false) = 0 by simp [weight]]
    exact (h0 k hk1 hkn).symm
  · let R : Finset ℕ := Finset.range n
    have hcard : R.card = n := Finset.card_range n
    rw [← hcard]
    refine card_le_of_exact_weight_top hT R (fun k hk => le_of_lt (Finset.mem_range.mp hk))
      fun k hk x hx => ?_
    rw [← univariateOf_weight hf x, hx, ← univariateOf_weight hf (fun _ => true),
      show weight (fun _ : Fin n => true) = n by simp [weight]]
    exact (hn k (Finset.mem_range.mp hk)).symm

/-- **Reduction of Conjecture 3 to Conjecture 4** (`R3.tex:584`): if Conjecture 4 holds, then
Conjecture 3 holds. -/
theorem conjecture_con1_of_con2.{u} :
    ConjectureSymmetricNonEvasive.{u} → ConjectureSymmetricEvasive.{u} := by
  intro hcon2 n _ X _ f hf
  constructor
  · intro hQ
    by_contra hneither
    push Not at hneither
    obtain ⟨⟨i, hi1, hin, h0i⟩, ⟨j, hjn, hnj⟩⟩ := hneither
    have hlt : exactQuantumQueryComplexity f < n := by
      by_cases hij : i + j = n
      · exact corollary_lessn hf hi1 hin h0i (by
          rw [show n - i = j by omega]; exact hnj.symm)
      · exact hcon2 n X f hf i j hi1 hin hjn hij h0i hnj.symm
    omega
  · exact evasive_of_boundary_unique hf

/-! ### Unconditional non-vacuity witnesses -/

/-- Non-degenerate witness for Theorem 1 (`n = 6, m = 3`): `Q_E(MOD_3^6) = 4`. -/
theorem witness_theorem_mod :
    exactQuantumQueryComplexity (modFun 6 3) = 4 := by
  have h := conjecture_mod_proved 6 3 (by omega) (by omega)
  rwa [nat_ceil_one_sub_inv_eq (by omega)] at h

/-- Non-degenerate witness for Corollary 1 (`n = 4`, `MOD_2^4` with `k = 2`): `Q_E(MOD_2^4) < 4`. -/
theorem witness_corollary_lessn :
    exactQuantumQueryComplexity (modFun 4 2) < 4 := by
  refine corollary_lessn (f := modFun 4 2) (isSymmetricFun_modFun 4 2)
    (k := 2) (by omega) (by omega) ?_ ?_
  · rw [univariateOf_modFun, univariateOf_modFun]; decide
  · rw [univariateOf_modFun, univariateOf_modFun]; decide

end Corollary1

end Papers.arxiv_2303_10935
