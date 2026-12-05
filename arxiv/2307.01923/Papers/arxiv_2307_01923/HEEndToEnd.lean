module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Gold, Koray Karabina, Francis C.
   Motta, "An Algorithm for Persistent Homology Computation Using Homomorphic Encryption",
   arXiv:2307.01923 (v1), https://arxiv.org/abs/2307.01923v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01923.HEReduce
public import Papers.arxiv_2307_01923.HECircuitsAndComplexity

/-!
# End-to-End Homomorphic Persistent Homology Reduction and Persistence Diagram Recovery

This module compiles Algorithm 6 (`HE-Reduce`) into an explicit arithmetic circuit
`heReduceCircuit` over `ℝ`, proves that plaintext and homomorphically encrypted circuit evaluation
under any `HEScheme ℝ C` coincide identically with `heReduce`, lifts matrix rounding and
persistence-pair / persistence-diagram recovery to arbitrary homomorphic encryption schemes and
filtered simplicial complexes (`n ≥ 2`), and instantiates the full encrypted pipeline
concretely on `HEScheme.realProdScheme` and the twelve-simplex square filtration
`squareOrdering`.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2307_01923

open AlgebraicTopology PaperLib.AlgebraicTopology

attribute [local simp] HEScheme.dec_enc HEScheme.dec_constEnc HEScheme.dec_add HEScheme.dec_sub
public section

/-! ### Explicit Arithmetic Circuit for `HE-Reduce` (Algorithm 6) -/

section HEReduceCircuit

/-- Inner loop arithmetic circuit mirroring `heReduceInnerReal`, scanning preceding columns
`0, ..., m - 1` against column `j` using `lowCompApproxCircuit`, `gatedModTwoAddCircuit`, and
`lowApproxCircuit`. -/
noncomputable def heReduceInnerCircuit {n : ℕ} {ι : Type*}
    (dL dL' mL tL dC dC' mC tC : ℕ) (ϕ : ℝ) (j : Fin n)
    (st : Matrix (Fin n) (Fin n) (ArithCircuit ℝ ι) × (Fin n → ArithCircuit ℝ ι)) :
    ℕ → Matrix (Fin n) (Fin n) (ArithCircuit ℝ ι) × (Fin n → ArithCircuit ℝ ι)
  | 0 => st
  | m + 1 =>
    let st' := heReduceInnerCircuit dL dL' mL tL dC dC' mC tC ϕ j st m
    if hm : m < j.val then
      let j₀ : Fin n := ⟨m, lt_trans hm j.isLt⟩
      let Ω := lowCompApproxCircuit n (st'.2 j₀) (st'.2 j) ϕ dC dC' mC tC
      let col' := gatedModTwoAddCircuit (st'.1.col j) (st'.1.col j₀) Ω
      (updateCol st'.1 j col', Function.update st'.2 j (lowApproxCircuit col' dL dL' mL tL))
    else st'

/-- Definitional unfolding of `heReduceInnerCircuit`. -/
theorem heReduceInnerCircuit_def {n : ℕ} {ι : Type*}
    (dL dL' mL tL dC dC' mC tC : ℕ) (ϕ : ℝ) (j : Fin n) :
    heReduceInnerCircuit (ι := ι) dL dL' mL tL dC dC' mC tC ϕ j =
      fun st m ↦ match m with
        | 0 => st
        | k + 1 =>
          let st' := heReduceInnerCircuit dL dL' mL tL dC dC' mC tC ϕ j st k
          if hk : k < j.val then
            let j₀ : Fin n := ⟨k, lt_trans hk j.isLt⟩
            let Ω := lowCompApproxCircuit n (st'.2 j₀) (st'.2 j) ϕ dC dC' mC tC
            let col' := gatedModTwoAddCircuit (st'.1.col j) (st'.1.col j₀) Ω
            (updateCol st'.1 j col',
              Function.update st'.2 j (lowApproxCircuit col' dL dL' mL tL))
          else st' := by
  funext st m; cases m <;> rfl

/-- Base case `m = 0` of `heReduceInnerCircuit`. -/
@[simp] theorem heReduceInnerCircuit_zero {n : ℕ} {ι : Type*}
    (dL dL' mL tL dC dC' mC tC : ℕ) (ϕ : ℝ) (j : Fin n)
    (st : Matrix (Fin n) (Fin n) (ArithCircuit ℝ ι) × (Fin n → ArithCircuit ℝ ι)) :
    heReduceInnerCircuit dL dL' mL tL dC dC' mC tC ϕ j st 0 = st := by rfl

/-- Successor step of `heReduceInnerCircuit`. -/
@[simp] theorem heReduceInnerCircuit_succ {n : ℕ} {ι : Type*}
    (dL dL' mL tL dC dC' mC tC : ℕ) (ϕ : ℝ) (j : Fin n)
    (st : Matrix (Fin n) (Fin n) (ArithCircuit ℝ ι) × (Fin n → ArithCircuit ℝ ι))
    (m : ℕ) :
    heReduceInnerCircuit dL dL' mL tL dC dC' mC tC ϕ j st (m + 1) =
      let st' := heReduceInnerCircuit dL dL' mL tL dC dC' mC tC ϕ j st m
      if hm : m < j.val then
        let j₀ : Fin n := ⟨m, lt_trans hm j.isLt⟩
        let Ω := lowCompApproxCircuit n (st'.2 j₀) (st'.2 j) ϕ dC dC' mC tC
        let col' := gatedModTwoAddCircuit (st'.1.col j) (st'.1.col j₀) Ω
        (updateCol st'.1 j col', Function.update st'.2 j (lowApproxCircuit col' dL dL' mL tL))
      else st' := by rfl

/-- Outer loop arithmetic circuit repeating `heReduceInnerCircuit` `k` times at column `j`. -/
noncomputable def heReduceOuterCircuit {n : ℕ} {ι : Type*}
    (dL dL' mL tL dC dC' mC tC : ℕ) (ϕ : ℝ) (j : Fin n)
    (st : Matrix (Fin n) (Fin n) (ArithCircuit ℝ ι) × (Fin n → ArithCircuit ℝ ι)) :
    ℕ → Matrix (Fin n) (Fin n) (ArithCircuit ℝ ι) × (Fin n → ArithCircuit ℝ ι)
  | 0 => st
  | k + 1 =>
    heReduceInnerCircuit dL dL' mL tL dC dC' mC tC ϕ j
      (heReduceOuterCircuit dL dL' mL tL dC dC' mC tC ϕ j st k) j.val

/-- Definitional unfolding of `heReduceOuterCircuit`. -/
theorem heReduceOuterCircuit_def {n : ℕ} {ι : Type*}
    (dL dL' mL tL dC dC' mC tC : ℕ) (ϕ : ℝ) (j : Fin n) :
    heReduceOuterCircuit (ι := ι) dL dL' mL tL dC dC' mC tC ϕ j =
      fun st k ↦ match k with
        | 0 => st
        | r + 1 =>
          heReduceInnerCircuit dL dL' mL tL dC dC' mC tC ϕ j
            (heReduceOuterCircuit dL dL' mL tL dC dC' mC tC ϕ j st r) j.val := by
  funext st k; cases k <;> rfl

/-- Base case `k = 0` of `heReduceOuterCircuit`. -/
@[simp] theorem heReduceOuterCircuit_zero {n : ℕ} {ι : Type*}
    (dL dL' mL tL dC dC' mC tC : ℕ) (ϕ : ℝ) (j : Fin n)
    (st : Matrix (Fin n) (Fin n) (ArithCircuit ℝ ι) × (Fin n → ArithCircuit ℝ ι)) :
    heReduceOuterCircuit dL dL' mL tL dC dC' mC tC ϕ j st 0 = st := by rfl

/-- Successor step of `heReduceOuterCircuit`. -/
@[simp] theorem heReduceOuterCircuit_succ {n : ℕ} {ι : Type*}
    (dL dL' mL tL dC dC' mC tC : ℕ) (ϕ : ℝ) (j : Fin n)
    (st : Matrix (Fin n) (Fin n) (ArithCircuit ℝ ι) × (Fin n → ArithCircuit ℝ ι))
    (k : ℕ) :
    heReduceOuterCircuit dL dL' mL tL dC dC' mC tC ϕ j st (k + 1) =
      heReduceInnerCircuit dL dL' mL tL dC dC' mC tC ϕ j
        (heReduceOuterCircuit dL dL' mL tL dC dC' mC tC ϕ j st k) j.val := by rfl

/-- Single-column step circuit of `HE-Reduce` initializing `L j` via `lowApproxCircuit` and
executing `j.val` outer passes. -/
noncomputable def heReduceStepCircuit {n : ℕ} {ι : Type*}
    (dL dL' mL tL dC dC' mC tC : ℕ) (ϕ : ℝ)
    (st : Matrix (Fin n) (Fin n) (ArithCircuit ℝ ι) × (Fin n → ArithCircuit ℝ ι))
    (j : Fin n) :
    Matrix (Fin n) (Fin n) (ArithCircuit ℝ ι) × (Fin n → ArithCircuit ℝ ι) :=
  let st₀ := (st.1, Function.update st.2 j (lowApproxCircuit (st.1.col j) dL dL' mL tL))
  heReduceOuterCircuit dL dL' mL tL dC dC' mC tC ϕ j st₀ j.val

/-- Definitional unfolding of `heReduceStepCircuit`. -/
theorem heReduceStepCircuit_def {n : ℕ} {ι : Type*}
    (dL dL' mL tL dC dC' mC tC : ℕ) (ϕ : ℝ) :
    heReduceStepCircuit (n := n) (ι := ι) dL dL' mL tL dC dC' mC tC ϕ =
      fun (st : Matrix (Fin n) (Fin n) (ArithCircuit ℝ ι) × (Fin n → ArithCircuit ℝ ι))
          (j : Fin n) ↦
        let st₀ := (st.1, Function.update st.2 j (lowApproxCircuit (st.1.col j) dL dL' mL tL))
        heReduceOuterCircuit dL dL' mL tL dC dC' mC tC ϕ j st₀ j.val := by rfl

/-- Evaluation of `heReduceStepCircuit`. -/
@[simp] theorem heReduceStepCircuit_apply {n : ℕ} {ι : Type*}
    (dL dL' mL tL dC dC' mC tC : ℕ) (ϕ : ℝ)
    (st : Matrix (Fin n) (Fin n) (ArithCircuit ℝ ι) × (Fin n → ArithCircuit ℝ ι))
    (j : Fin n) :
    heReduceStepCircuit dL dL' mL tL dC dC' mC tC ϕ st j =
      heReduceOuterCircuit dL dL' mL tL dC dC' mC tC ϕ j
        (st.1, Function.update st.2 j (lowApproxCircuit (st.1.col j) dL dL' mL tL))
        j.val := by rfl

/-- Iterative prefix circuit state of Algorithm 6 (`HE-Reduce`) after processing columns
`0, ..., k - 1`. -/
noncomputable def heReduceAuxCircuit (n dL dL' mL tL dC dC' mC tC : ℕ) (ϕ : ℝ) :
    ℕ → Matrix (Fin n) (Fin n) (ArithCircuit ℝ (Fin n × Fin n)) ×
      (Fin n → ArithCircuit ℝ (Fin n × Fin n))
  | 0 => (Matrix.of fun i j ↦ .input (i, j), fun _ ↦ .const 0)
  | k + 1 =>
    let st := heReduceAuxCircuit n dL dL' mL tL dC dC' mC tC ϕ k
    if hk : k < n then heReduceStepCircuit dL dL' mL tL dC dC' mC tC ϕ st ⟨k, hk⟩ else st

/-- Definitional unfolding of `heReduceAuxCircuit`. -/
theorem heReduceAuxCircuit_def (n dL dL' mL tL dC dC' mC tC : ℕ) (ϕ : ℝ) :
    heReduceAuxCircuit n dL dL' mL tL dC dC' mC tC ϕ = fun k ↦ match k with
      | 0 => (Matrix.of fun i j ↦ .input (i, j), fun _ ↦ .const 0)
      | m + 1 =>
        let st := heReduceAuxCircuit n dL dL' mL tL dC dC' mC tC ϕ m
        if hm : m < n then
          heReduceStepCircuit dL dL' mL tL dC dC' mC tC ϕ st ⟨m, hm⟩
        else st := by
  funext k; cases k <;> rfl

/-- Base case `k = 0` of `heReduceAuxCircuit`. -/
@[simp] theorem heReduceAuxCircuit_zero (n dL dL' mL tL dC dC' mC tC : ℕ) (ϕ : ℝ) :
    heReduceAuxCircuit n dL dL' mL tL dC dC' mC tC ϕ 0 =
      (Matrix.of fun i j ↦ .input (i, j), fun _ ↦ .const 0) := by rfl

/-- Successor step of `heReduceAuxCircuit`. -/
@[simp] theorem heReduceAuxCircuit_succ (n dL dL' mL tL dC dC' mC tC : ℕ) (ϕ : ℝ) (k : ℕ) :
    heReduceAuxCircuit n dL dL' mL tL dC dC' mC tC ϕ (k + 1) =
      let st := heReduceAuxCircuit n dL dL' mL tL dC dC' mC tC ϕ k
      if hk : k < n then heReduceStepCircuit dL dL' mL tL dC dC' mC tC ϕ st ⟨k, hk⟩ else st := by
  rfl

/-- Explicit arithmetic circuit computing entry `(i, j)` of Algorithm 6 (`HE-Reduce`) on an
`n × n` input matrix indexed by `Fin n × Fin n`. -/
noncomputable def heReduceCircuit {n : ℕ} (dL dL' mL tL dC dC' mC tC : ℕ) (ϕ : ℝ)
    (i j : Fin n) : ArithCircuit ℝ (Fin n × Fin n) :=
  (heReduceAuxCircuit n dL dL' mL tL dC dC' mC tC ϕ n).1 i j

/-- Definitional unfolding of `heReduceCircuit`. -/
theorem heReduceCircuit_def {n : ℕ} :
    (@heReduceCircuit n) = fun dL dL' mL tL dC dC' mC tC ϕ i j ↦
      (heReduceAuxCircuit n dL dL' mL tL dC dC' mC tC ϕ n).1 i j := by rfl

/-- Entry evaluation of `heReduceCircuit`. -/
@[simp] theorem heReduceCircuit_apply {n : ℕ} (dL dL' mL tL dC dC' mC tC : ℕ) (ϕ : ℝ)
    (i j : Fin n) :
    heReduceCircuit dL dL' mL tL dC dC' mC tC ϕ i j =
      (heReduceAuxCircuit n dL dL' mL tL dC dC' mC tC ϕ n).1 i j := by rfl

private lemma eval_heReduceInnerCircuit {n : ℕ} {ι : Type*}
    (dL dL' mL tL dC dC' mC tC : ℕ) (ϕ : ℝ) (j : Fin n)
    (st : Matrix (Fin n) (Fin n) (ArithCircuit ℝ ι) × (Fin n → ArithCircuit ℝ ι))
    (x : ι → ℝ) (m : ℕ) :
    let st' := heReduceInnerCircuit dL dL' mL tL dC dC' mC tC ϕ j st m
    (Matrix.of fun r c ↦ (st'.1 r c).eval x, fun c ↦ (st'.2 c).eval x) =
      heReduceInnerReal dL dL' mL tL dC dC' mC tC ϕ j
        (Matrix.of fun r c ↦ (st.1 r c).eval x, fun c ↦ (st.2 c).eval x) m := by
  induction m with
  | zero => rw [heReduceInnerCircuit_zero, heReduceInnerReal_zero]
  | succ m ih =>
    dsimp only at ih ⊢
    rw [heReduceInnerCircuit_succ, heReduceInnerReal_succ]
    dsimp only
    have ih1 : (Matrix.of fun r c ↦
        ((heReduceInnerCircuit dL dL' mL tL dC dC' mC tC ϕ j st m).1 r c).eval x) =
        (heReduceInnerReal dL dL' mL tL dC dC' mC tC ϕ j
          (Matrix.of fun r c ↦ (st.1 r c).eval x, fun c ↦ (st.2 c).eval x) m).1 :=
      congrArg Prod.fst ih
    have ih2 : (fun c ↦
        ((heReduceInnerCircuit dL dL' mL tL dC dC' mC tC ϕ j st m).2 c).eval x) =
        (heReduceInnerReal dL dL' mL tL dC dC' mC tC ϕ j
          (Matrix.of fun r c ↦ (st.1 r c).eval x, fun c ↦ (st.2 c).eval x) m).2 :=
      congrArg Prod.snd ih
    split_ifs with hm
    · set stC := heReduceInnerCircuit dL dL' mL tL dC dC' mC tC ϕ j st m
      set stR := heReduceInnerReal dL dL' mL tL dC dC' mC tC ϕ j
        (Matrix.of fun r c ↦ (st.1 r c).eval x, fun c ↦ (st.2 c).eval x) m
      set j₀ : Fin n := ⟨m, lt_trans hm j.isLt⟩
      set ΩC := lowCompApproxCircuit n (stC.2 j₀) (stC.2 j) ϕ dC dC' mC tC
      set ΩR := lowCompApprox n (stR.2 j₀) (stR.2 j) ϕ dC dC' mC tC
      have hΩ : ΩC.eval x = ΩR := by
        dsimp only [ΩC, ΩR]
        rw [eval_lowCompApproxCircuit]
        rw [congrFun ih2 j₀, congrFun ih2 j]
      have hcol_j : (fun k ↦ (stC.1.col j k).eval x) = stR.1.col j := by
        ext k; rw [← ih1]; simp [Matrix.col_apply]
      have hcol_j0 : (fun k ↦ (stC.1.col j₀ k).eval x) = stR.1.col j₀ := by
        ext k; rw [← ih1]; simp [Matrix.col_apply]
      set colC := gatedModTwoAddCircuit (stC.1.col j) (stC.1.col j₀) ΩC
      set colR := gatedModTwoAdd (stR.1.col j) (stR.1.col j₀) ΩR
      have hcol : (fun k ↦ (colC k).eval x) = colR := by
        ext k; dsimp only [colC, colR]
        rw [eval_gatedModTwoAddCircuit, hΩ, hcol_j, hcol_j0]
      refine Prod.ext ?_ ?_
      · ext r c
        simp only [Matrix.of_apply, updateCol_apply]
        split_ifs with hcj
        · exact congrFun hcol r
        · rw [← ih1]; rfl
      · ext c
        by_cases hcj : c = j
        · subst hcj; simp only [Function.update_self, eval_lowApproxCircuit, hcol]
        · simp only [Function.update_of_ne hcj]; exact congrFun ih2 c
    · exact ih

private lemma eval_heReduceOuterCircuit {n : ℕ} {ι : Type*}
    (dL dL' mL tL dC dC' mC tC : ℕ) (ϕ : ℝ) (j : Fin n)
    (st : Matrix (Fin n) (Fin n) (ArithCircuit ℝ ι) × (Fin n → ArithCircuit ℝ ι))
    (x : ι → ℝ) (k : ℕ) :
    let st' := heReduceOuterCircuit dL dL' mL tL dC dC' mC tC ϕ j st k
    (Matrix.of fun r c ↦ (st'.1 r c).eval x, fun c ↦ (st'.2 c).eval x) =
      heReduceOuterReal dL dL' mL tL dC dC' mC tC ϕ j
        (Matrix.of fun r c ↦ (st.1 r c).eval x, fun c ↦ (st.2 c).eval x) k := by
  induction k with
  | zero => rw [heReduceOuterCircuit_zero, heReduceOuterReal_zero]
  | succ k ih =>
    dsimp only at ih ⊢
    rw [heReduceOuterCircuit_succ, heReduceOuterReal_succ]
    exact (eval_heReduceInnerCircuit dL dL' mL tL dC dC' mC tC ϕ j _ x j.val).trans
      (by rw [ih])

private lemma eval_heReduceStepCircuit {n : ℕ} {ι : Type*}
    (dL dL' mL tL dC dC' mC tC : ℕ) (ϕ : ℝ)
    (st : Matrix (Fin n) (Fin n) (ArithCircuit ℝ ι) × (Fin n → ArithCircuit ℝ ι))
    (j : Fin n) (x : ι → ℝ) :
    let st' := heReduceStepCircuit dL dL' mL tL dC dC' mC tC ϕ st j
    (Matrix.of fun r c ↦ (st'.1 r c).eval x, fun c ↦ (st'.2 c).eval x) =
      heReduceStepReal dL dL' mL tL dC dC' mC tC ϕ
        (Matrix.of fun r c ↦ (st.1 r c).eval x, fun c ↦ (st.2 c).eval x) j := by
  dsimp only
  rw [heReduceStepCircuit_apply, heReduceStepReal_apply]
  refine (eval_heReduceOuterCircuit dL dL' mL tL dC dC' mC tC ϕ j _ x j.val).trans ?_
  congr 1
  refine Prod.ext rfl ?_
  ext c
  by_cases hcj : c = j
  · subst hcj
    simp only [Function.update_self, eval_lowApproxCircuit]
    congr 1
  · simp only [Function.update_of_ne hcj]

private lemma eval_heReduceAuxCircuit {n : ℕ} (B : Matrix (Fin n) (Fin n) (ZMod 2))
    (dL dL' mL tL dC dC' mC tC : ℕ) (ϕ : ℝ) (k : ℕ) :
    let x : Fin n × Fin n → ℝ := fun p ↦ ((B p.1 p.2).val : ℝ)
    let stC := heReduceAuxCircuit n dL dL' mL tL dC dC' mC tC ϕ k
    (Matrix.of fun r c ↦ (stC.1 r c).eval x, fun c ↦ (stC.2 c).eval x) =
      heReduceAuxReal B dL dL' mL tL dC dC' mC tC ϕ k := by
  intro x
  induction k with
  | zero =>
    dsimp only
    rw [heReduceAuxCircuit_zero, heReduceAuxReal_zero]
    refine Prod.ext ?_ (funext fun _ ↦ ArithCircuit.eval_const 0 x)
    ext r c
    simp only [Matrix.of_apply, ArithCircuit.eval_input, zmodTwoToRealVec_apply,
      Matrix.col_apply, x]
  | succ k ih =>
    dsimp only at ih ⊢
    rw [heReduceAuxCircuit_succ, heReduceAuxReal_succ]
    dsimp only
    split_ifs with hk
    · exact (eval_heReduceStepCircuit dL dL' mL tL dC dC' mC tC ϕ _ ⟨k, hk⟩ x).trans
        (by rw [ih])
    · exact ih

/-- Plaintext evaluation of `heReduceCircuit` coincides entrywise with `heReduce`. -/
theorem eval_heReduceCircuit {n : ℕ} (B : Matrix (Fin n) (Fin n) (ZMod 2))
    (dL dL' mL tL dC dC' mC tC : ℕ) (ϕ : ℝ) (i j : Fin n) :
    (heReduceCircuit dL dL' mL tL dC dC' mC tC ϕ i j).eval
        (fun p ↦ ((B p.1 p.2).val : ℝ)) =
      heReduce B dL dL' mL tL dC dC' mC tC ϕ i j := by
  rw [heReduceCircuit_apply, heReduce_apply]
  have haux := eval_heReduceAuxCircuit B dL dL' mL tL dC dC' mC tC ϕ n
  have hfst := congrArg Prod.fst haux
  exact congrFun (congrFun hfst i) j

end HEReduceCircuit

/-! ### Encrypted Homomorphic Evaluation and End-to-End Persistence Recovery -/

section EncryptedEvaluation

/-- Encrypt every entry of an `n × n` binary matrix over `ZMod 2` into `Fin n × Fin n → C`
via its `{0, 1}` real representative under `H : HEScheme ℝ C`. -/
def encMatrix {C : Type*} [CommRing C] (H : HEScheme ℝ C) {n : ℕ}
    (B : Matrix (Fin n) (Fin n) (ZMod 2)) : Fin n × Fin n → C :=
  fun p ↦ H.enc ((B p.1 p.2).val : ℝ)

/-- Definitional unfolding of `encMatrix`. -/
theorem encMatrix_def {C : Type*} [CommRing C] (H : HEScheme ℝ C) {n : ℕ} :
    (encMatrix H (n := n) : Matrix (Fin n) (Fin n) (ZMod 2) → Fin n × Fin n → C) =
      fun B p ↦ H.enc ((B p.1 p.2).val : ℝ) := by rfl

/-- Entry evaluation of `encMatrix`. -/
@[simp] theorem encMatrix_apply {C : Type*} [CommRing C] (H : HEScheme ℝ C) {n : ℕ}
    (B : Matrix (Fin n) (Fin n) (ZMod 2)) (p : Fin n × Fin n) :
    encMatrix H B p = H.enc ((B p.1 p.2).val : ℝ) := by rfl

/-- Homomorphic evaluation of Algorithm 6 (`HE-Reduce`) on the encrypted binary matrix
`encMatrix H B`, followed by entrywise decryption under `H : HEScheme ℝ C`. -/
noncomputable def evalHeReduceHE {C : Type*} [CommRing C] (H : HEScheme ℝ C) {n : ℕ}
    (B : Matrix (Fin n) (Fin n) (ZMod 2)) (dL dL' mL tL dC dC' mC tC : ℕ) (ϕ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    H.dec (H.evalCircuit (heReduceCircuit dL dL' mL tL dC dC' mC tC ϕ i j) (encMatrix H B))

/-- Definitional unfolding of `evalHeReduceHE`. -/
theorem evalHeReduceHE_def {C : Type*} [CommRing C] (H : HEScheme ℝ C) {n : ℕ} :
    (evalHeReduceHE H (n := n) :
        Matrix (Fin n) (Fin n) (ZMod 2) → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ →
          Matrix (Fin n) (Fin n) ℝ) =
      fun B dL dL' mL tL dC dC' mC tC ϕ ↦ Matrix.of fun i j ↦
        H.dec (H.evalCircuit (heReduceCircuit dL dL' mL tL dC dC' mC tC ϕ i j)
          (encMatrix H B)) := by rfl

/-- Entry evaluation of `evalHeReduceHE`. -/
@[simp] theorem evalHeReduceHE_apply {C : Type*} [CommRing C] (H : HEScheme ℝ C) {n : ℕ}
    (B : Matrix (Fin n) (Fin n) (ZMod 2)) (dL dL' mL tL dC dC' mC tC : ℕ) (ϕ : ℝ)
    (i j : Fin n) :
    evalHeReduceHE H B dL dL' mL tL dC dC' mC tC ϕ i j =
      H.dec (H.evalCircuit (heReduceCircuit dL dL' mL tL dC dC' mC tC ϕ i j)
        (encMatrix H B)) := by rfl

/-- For any homomorphic encryption scheme `H : HEScheme ℝ C`, homomorphic evaluation of
`heReduceCircuit` on `encMatrix H B` followed by decryption agrees identically with plaintext
`heReduce`. -/
theorem evalHeReduceHE_eq_heReduce {C : Type*} [CommRing C] (H : HEScheme ℝ C) {n : ℕ}
    (B : Matrix (Fin n) (Fin n) (ZMod 2)) (dL dL' mL tL dC dC' mC tC : ℕ) (ϕ : ℝ) :
    evalHeReduceHE H B dL dL' mL tL dC dC' mC tC ϕ =
      heReduce B dL dL' mL tL dC dC' mC tC ϕ := by
  ext i j
  rw [evalHeReduceHE_apply]
  have henc : encMatrix H B = fun p ↦ H.enc ((B p.1 p.2).val : ℝ) :=
    funext fun p ↦ encMatrix_apply H B p
  rw [henc, H.dec_evalCircuit_enc, eval_heReduceCircuit]

/-- Persistence index pairs `(i, j)` read off directly from the columns of a (reduced) binary
matrix `R` without re-running column reduction. -/
def reducedPersistencePairs {n : ℕ} (R : Matrix (Fin n) (Fin n) (ZMod 2)) :
    List (Fin n × Fin n) :=
  (List.finRange n).filterMap fun j ↦
    match lowOption (R.col j) with | some i => some (i, j) | none => none

/-- Definitional unfolding of `reducedPersistencePairs`. -/
theorem reducedPersistencePairs_def {n : ℕ} :
    (@reducedPersistencePairs n) = fun R ↦
      (List.finRange n).filterMap fun j ↦
        match lowOption (R.col j) with | some i => some (i, j) | none => none := by rfl

/-- Evaluation of `reducedPersistencePairs`. -/
@[simp] theorem reducedPersistencePairs_apply {n : ℕ} (R : Matrix (Fin n) (Fin n) (ZMod 2)) :
    reducedPersistencePairs R =
      (List.finRange n).filterMap fun j ↦
        match lowOption (R.col j) with | some i => some (i, j) | none => none := by rfl

/-- Reading persistence pairs directly from `reduce B` coincides with `persistencePairs B`. -/
theorem reducedPersistencePairs_reduce {n : ℕ} (B : Matrix (Fin n) (Fin n) (ZMod 2)) :
    reducedPersistencePairs (reduce B) = persistencePairs B := by
  rw [reducedPersistencePairs_apply, persistencePairs_def]
  rfl

/-- Any already reduced binary matrix `R` is fixed by standard column reduction `reduce`. -/
theorem reduce_eq_self_of_isReduced {n : ℕ} {R : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hR : IsReduced R) : reduce R = R := by
  have haux : ∀ k : ℕ, reduceAux R k = R := fun k ↦ by
    induction k with
    | zero => rw [reduceAux_def]
    | succ m ih =>
      rw [reduceAux_def]
      dsimp only
      split_ifs with hm
      · rw [ih, reduceStep_def]
        set j : Fin n := ⟨m, hm⟩
        have hcol : reduceCol R.col j (R.col j) = R.col j := by
          cases hlow : lowOption (R.col j) with
          | none => exact reduceCol_of_lowOption_none R.col j hlow
          | some l =>
            have hj_ne : R.col j ≠ 0 := fun h0 ↦ by
              rw [h0, lowOption_zero] at hlow; exact absurd hlow (by simp)
            refine reduceCol_of_no_match R.col j hlow fun j₀ hj₀ hprev ↦ ?_
            have hj₀_ne : R.col j₀ ≠ 0 := fun h0 ↦ by
              rw [h0, lowOption_zero] at hprev; exact absurd hprev (by simp)
            exact (isReduced_iff R).mp hR j₀ j hj₀ hj₀_ne hj_ne (hprev.trans hlow.symm)
        rw [hcol]
        ext i c
        rw [updateCol_apply]
        split_ifs with hcj
        · subst hcj; rfl
        · rfl
      · exact ih
  rw [reduce_def]
  exact haux n

/-- Standard column reduction is idempotent: `reduce (reduce B) = reduce B`. -/
theorem reduce_reduce {n : ℕ} (B : Matrix (Fin n) (Fin n) (ZMod 2)) :
    reduce (reduce B) = reduce B :=
  reduce_eq_self_of_isReduced (isReduced_reduce B)

/-- Recomputing `persistencePairs` on `reduce B` yields `persistencePairs B`. -/
theorem persistencePairs_reduce {n : ℕ} (B : Matrix (Fin n) (Fin n) (ZMod 2)) :
    persistencePairs (reduce B) = persistencePairs B := by
  rw [persistencePairs_def, reduce_reduce, persistencePairs_def]

section DiagramExtraction

/-- Filter a list of birth-death candidates to pairs strictly above the diagonal (`b < d`) and
package them as a `PersistenceDiagram`. -/
noncomputable def persistenceDiagramOfRawPoints (pts : List (ℝ × ℝ)) : PersistenceDiagram :=
  let offDiag := pts.filter fun q : ℝ × ℝ ↦ @decide (q.1 < q.2) (Classical.propDecidable _)
  PersistenceDiagram.ofList offDiag fun q hq ↦
    @of_decide_eq_true (q.1 < q.2) (Classical.propDecidable _)
      ((@List.mem_filter (ℝ × ℝ)
        (fun r : ℝ × ℝ ↦ @decide (r.1 < r.2) (Classical.propDecidable _))
        pts q).mp hq).2

/-- Definitional unfolding of `persistenceDiagramOfRawPoints`. -/
theorem persistenceDiagramOfRawPoints_def :
    persistenceDiagramOfRawPoints = fun (pts : List (ℝ × ℝ)) ↦
      let offDiag := pts.filter fun q : ℝ × ℝ ↦ @decide (q.1 < q.2) (Classical.propDecidable _)
      PersistenceDiagram.ofList offDiag fun q hq ↦
        @of_decide_eq_true (q.1 < q.2) (Classical.propDecidable _)
          ((@List.mem_filter (ℝ × ℝ)
            (fun r : ℝ × ℝ ↦ @decide (r.1 < r.2) (Classical.propDecidable _))
            pts q).mp hq).2 := by
  rfl

/-- Applied evaluation of `persistenceDiagramOfRawPoints`. -/
@[simp] theorem persistenceDiagramOfRawPoints_apply (pts : List (ℝ × ℝ)) :
    persistenceDiagramOfRawPoints pts =
      let offDiag := pts.filter fun q : ℝ × ℝ ↦ @decide (q.1 < q.2) (Classical.propDecidable _)
      PersistenceDiagram.ofList offDiag fun q hq ↦
        @of_decide_eq_true (q.1 < q.2) (Classical.propDecidable _)
          ((@List.mem_filter (ℝ × ℝ)
            (fun r : ℝ × ℝ ↦ @decide (r.1 < r.2) (Classical.propDecidable _))
            pts q).mp hq).2 := by
  rfl

/-- Points multiset of `persistenceDiagramOfRawPoints`. -/
theorem persistenceDiagramOfRawPoints_points (pts : List (ℝ × ℝ)) :
    (persistenceDiagramOfRawPoints pts).points =
      Multiset.ofList
        (pts.filter fun q : ℝ × ℝ ↦ @decide (q.1 < q.2) (Classical.propDecidable _)) := by
  rw [persistenceDiagramOfRawPoints_apply, PersistenceDiagram.ofList_points]

/-- Total off-diagonal persistence diagram extracted directly from a list of persistence pairs
`pairs` and a filtered simplicial ordering `F`. -/
noncomputable def persistenceDiagramOfPairs {V : Type*} [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} {n : ℕ}
    (F : FilteredSimplexOrdering V K n) (pairs : List (Fin n × Fin n)) :
    PersistenceDiagram :=
  persistenceDiagramOfRawPoints (pairs.filterMap fun p ↦
    if p.1.val ≠ 0 then some (F.weight (F.simplex p.1), F.weight (F.simplex p.2)) else none)

/-- Definitional unfolding of `persistenceDiagramOfPairs`. -/
theorem persistenceDiagramOfPairs_def {V : Type*} [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} {n : ℕ}
    (F : FilteredSimplexOrdering V K n) :
    persistenceDiagramOfPairs F = fun pairs ↦
      persistenceDiagramOfRawPoints (pairs.filterMap fun p ↦
        if p.1.val ≠ 0 then some (F.weight (F.simplex p.1), F.weight (F.simplex p.2))
        else none) := by
  rfl

/-- Evaluation of `persistenceDiagramOfPairs`. -/
@[simp] theorem persistenceDiagramOfPairs_apply {V : Type*} [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} {n : ℕ}
    (F : FilteredSimplexOrdering V K n) (pairs : List (Fin n × Fin n)) :
    persistenceDiagramOfPairs F pairs =
      persistenceDiagramOfRawPoints (pairs.filterMap fun p ↦
        if p.1.val ≠ 0 then some (F.weight (F.simplex p.1), F.weight (F.simplex p.2))
        else none) := by
  rfl

/-- Points multiset of `persistenceDiagramOfPairs`. -/
theorem persistenceDiagramOfPairs_points {V : Type*} [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} {n : ℕ}
    (F : FilteredSimplexOrdering V K n) (pairs : List (Fin n × Fin n)) :
    (persistenceDiagramOfPairs F pairs).points = Multiset.ofList
      ((pairs.filterMap fun p ↦
        if p.1.val ≠ 0 then some (F.weight (F.simplex p.1), F.weight (F.simplex p.2))
        else none).filter fun q : ℝ × ℝ ↦ @decide (q.1 < q.2) (Classical.propDecidable _)) := by
  rw [persistenceDiagramOfPairs_apply, persistenceDiagramOfRawPoints_points]

/-- Degree-`k` persistence diagram extracted directly from a list of persistence pairs `pairs`
and a filtered simplicial ordering `F`. -/
noncomputable def persistenceDiagramDimOfPairs {V : Type*} [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} {n : ℕ}
    (F : FilteredSimplexOrdering V K n) (pairs : List (Fin n × Fin n)) (k : ℕ) :
    PersistenceDiagram :=
  persistenceDiagramOfRawPoints (pairs.filterMap fun p ↦
    if (F.simplex p.1).card = k + 1 then
      some (F.weight (F.simplex p.1), F.weight (F.simplex p.2))
    else none)

/-- Definitional unfolding of `persistenceDiagramDimOfPairs`. -/
theorem persistenceDiagramDimOfPairs_def {V : Type*} [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} {n : ℕ}
    (F : FilteredSimplexOrdering V K n) :
    persistenceDiagramDimOfPairs F = fun pairs k ↦
      persistenceDiagramOfRawPoints (pairs.filterMap fun p ↦
        if (F.simplex p.1).card = k + 1 then
          some (F.weight (F.simplex p.1), F.weight (F.simplex p.2))
        else none) := by
  rfl

/-- Evaluation of `persistenceDiagramDimOfPairs`. -/
@[simp] theorem persistenceDiagramDimOfPairs_apply {V : Type*} [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} {n : ℕ}
    (F : FilteredSimplexOrdering V K n) (pairs : List (Fin n × Fin n)) (k : ℕ) :
    persistenceDiagramDimOfPairs F pairs k =
      persistenceDiagramOfRawPoints (pairs.filterMap fun p ↦
        if (F.simplex p.1).card = k + 1 then
          some (F.weight (F.simplex p.1), F.weight (F.simplex p.2))
        else none) := by
  rfl

/-- Points multiset of `persistenceDiagramDimOfPairs`. -/
theorem persistenceDiagramDimOfPairs_points {V : Type*} [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} {n : ℕ}
    (F : FilteredSimplexOrdering V K n) (pairs : List (Fin n × Fin n)) (k : ℕ) :
    (persistenceDiagramDimOfPairs F pairs k).points = Multiset.ofList
      ((pairs.filterMap fun p ↦
        if (F.simplex p.1).card = k + 1 then
          some (F.weight (F.simplex p.1), F.weight (F.simplex p.2))
        else none).filter fun q : ℝ × ℝ ↦ @decide (q.1 < q.2) (Classical.propDecidable _)) := by
  rw [persistenceDiagramDimOfPairs_apply, persistenceDiagramOfRawPoints_points]

/-- `persistenceDiagramOfPairs` applied to `persistencePairs (boundaryMatrix F)` equals
`toPersistenceDiagram F`. -/
theorem persistenceDiagramOfPairs_persistencePairs {V : Type*} [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} {n : ℕ} (F : FilteredSimplexOrdering V K n) :
    persistenceDiagramOfPairs F (persistencePairs (boundaryMatrix F)) =
      toPersistenceDiagram F := by
  classical
  apply PersistenceDiagram.ext
  rw [persistenceDiagramOfPairs_points, toPersistenceDiagram_def]

/-- `persistenceDiagramDimOfPairs` applied to `persistencePairs (boundaryMatrix F)` equals
`toPersistenceDiagramDim F k`. -/
theorem persistenceDiagramDimOfPairs_persistencePairs {V : Type*} [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} {n : ℕ} (F : FilteredSimplexOrdering V K n)
    (k : ℕ) :
    persistenceDiagramDimOfPairs F (persistencePairs (boundaryMatrix F)) k =
      toPersistenceDiagramDim F k := by
  classical
  apply PersistenceDiagram.ext
  rw [persistenceDiagramDimOfPairs_points, toPersistenceDiagramDim_def]

end DiagramExtraction

/-- End-to-end encrypted matrix recovery: for any filtered simplicial ordering `F` with `2 ≤ n`,
there exist explicit `HE-Reduce` parameters `(dL, dL', mL, tL, dC, dC', mC, tC, ϕ)` (with
`1 ≤ mL`, `1 ≤ mC`) such that for any homomorphic encryption scheme `H : HEScheme ℝ C`,
evaluating `heReduceCircuit` homomorphically on `encMatrix H (boundaryMatrix F)`, decrypting,
and rounding recovers `reduce (boundaryMatrix F)` identically. -/
theorem roundMatrix_evalHeReduceHE_eq_reduce {V : Type*} [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} {n : ℕ}
    (F : FilteredSimplexOrdering V K n) (hn : 2 ≤ n) :
    ∃ (dL dL' mL tL dC dC' mC tC : ℕ) (ϕ : ℝ),
      1 ≤ mL ∧ 1 ≤ mC ∧
      ∀ {C : Type*} [CommRing C] (H : HEScheme ℝ C),
        (∀ i j : Fin n,
          evalHeReduceHE H (boundaryMatrix F) dL dL' mL tL dC dC' mC tC ϕ i j ∈
            Set.Icc (0 : ℝ) 1) ∧
        (∀ j : Fin n,
          ‖(evalHeReduceHE H (boundaryMatrix F) dL dL' mL tL dC dC' mC tC ϕ).col j -
            zmodTwoToRealVec ((reduce (boundaryMatrix F)).col j)‖ <
              1 / (2 * (n : ℝ))) ∧
        roundMatrix (evalHeReduceHE H (boundaryMatrix F) dL dL' mL tL dC dC' mC tC ϕ) =
          reduce (boundaryMatrix F) := by
  obtain ⟨dL, dL', mL, tL, dC, dC', mC, tC, ϕ, hmL, hmC, hicc, herr, hround⟩ :=
    heReduce_boundaryMatrix_round_eq F hn
  refine ⟨dL, dL', mL, tL, dC, dC', mC, tC, ϕ, hmL, hmC, fun H ↦ ?_⟩
  rw [evalHeReduceHE_eq_heReduce]
  exact ⟨hicc, herr, hround⟩

/-- Exact persistence-pair and persistence-diagram recovery derived from a parameter tuple whose
decrypted rounded `HE-Reduce` output matches `reduce (boundaryMatrix F)`. -/
theorem persistenceRecovery_of_roundMatrix_evalHeReduceHE_eq {V : Type*} [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} {n : ℕ} {C : Type*} [CommRing C]
    (H : HEScheme ℝ C) (F : FilteredSimplexOrdering V K n)
    {dL dL' mL tL dC dC' mC tC : ℕ} {ϕ : ℝ}
    (hround :
      roundMatrix (evalHeReduceHE H (boundaryMatrix F) dL dL' mL tL dC dC' mC tC ϕ) =
        reduce (boundaryMatrix F)) :
    let R := roundMatrix (evalHeReduceHE H (boundaryMatrix F) dL dL' mL tL dC dC' mC tC ϕ)
    reducedPersistencePairs R = persistencePairs (boundaryMatrix F) ∧
      persistencePairs R = persistencePairs (boundaryMatrix F) ∧
      persistenceDiagramOfPairs F (reducedPersistencePairs R) = toPersistenceDiagram F ∧
      ∀ k : ℕ,
        persistenceDiagramDimOfPairs F (reducedPersistencePairs R) k =
          toPersistenceDiagramDim F k := by
  dsimp only
  rw [hround]
  refine ⟨reducedPersistencePairs_reduce _, persistencePairs_reduce _, ?_, ?_⟩
  · rw [reducedPersistencePairs_reduce]
    exact persistenceDiagramOfPairs_persistencePairs F
  · intro k
    rw [reducedPersistencePairs_reduce]
    exact persistenceDiagramDimOfPairs_persistencePairs F k

/-- End-to-end encrypted persistence-pair and persistence-diagram recovery across arbitrary
`HEScheme ℝ C` and `FilteredSimplexOrdering V K n` (`2 ≤ n`). -/
theorem persistencePairs_evalHeReduceHE {V : Type*} [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} {n : ℕ}
    (F : FilteredSimplexOrdering V K n) (hn : 2 ≤ n) :
    ∃ (dL dL' mL tL dC dC' mC tC : ℕ) (ϕ : ℝ),
      1 ≤ mL ∧ 1 ≤ mC ∧
      ∀ {C : Type*} [CommRing C] (H : HEScheme ℝ C),
        let R := roundMatrix (evalHeReduceHE H (boundaryMatrix F) dL dL' mL tL dC dC' mC tC ϕ)
        reducedPersistencePairs R = persistencePairs (boundaryMatrix F) ∧
          persistencePairs R = persistencePairs (boundaryMatrix F) ∧
          persistenceDiagramOfPairs F (reducedPersistencePairs R) = toPersistenceDiagram F ∧
          ∀ k : ℕ,
            persistenceDiagramDimOfPairs F (reducedPersistencePairs R) k =
              toPersistenceDiagramDim F k := by
  obtain ⟨dL, dL', mL, tL, dC, dC', mC, tC, ϕ, hmL, hmC, hspec⟩ :=
    roundMatrix_evalHeReduceHE_eq_reduce F hn
  refine ⟨dL, dL', mL, tL, dC, dC', mC, tC, ϕ, hmL, hmC, fun H ↦ ?_⟩
  exact persistenceRecovery_of_roundMatrix_evalHeReduceHE_eq H F (hspec H).2.2

end EncryptedEvaluation

/-! ### Concrete Non-Vacuous Instantiation on `HEScheme.realProdScheme` and `squareOrdering` -/

section ConcreteSquareInstantiation

/-- Concrete end-to-end encrypted persistent homology recovery on the nontrivial homomorphic
encryption scheme `HEScheme.realProdScheme` (`C = ℝ × ℝ ≠ ℝ`) and the twelve-simplex square
filtration `squareOrdering`: homomorphic evaluation of `heReduceCircuit` on the encrypted boundary
matrix, decryption, and rounding recover `squareReducedExpected`, all six persistence pairs
`[(0, 1), (2, 4), (3, 5), (7, 8), (9, 10), (6, 11)]`, the total diagram, and the degree-`0` and
degree-`1` persistence diagrams identically. -/
theorem squareOrdering_evalHeReduceHE_realProdScheme :
    ∃ (dL dL' mL tL dC dC' mC tC : ℕ) (ϕ : ℝ),
      1 ≤ mL ∧ 1 ≤ mC ∧
      let M :=
        evalHeReduceHE HEScheme.realProdScheme (boundaryMatrix squareOrdering)
          dL dL' mL tL dC dC' mC tC ϕ
      let R := roundMatrix M
      (∀ i j : Fin 12, M i j ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ j : Fin 12,
          ‖M.col j - zmodTwoToRealVec (squareReducedExpected.col j)‖ < 1 / 24) ∧
        R = squareReducedExpected ∧
        reducedPersistencePairs R = [(0, 1), (2, 4), (3, 5), (7, 8), (9, 10), (6, 11)] ∧
        persistencePairs R = [(0, 1), (2, 4), (3, 5), (7, 8), (9, 10), (6, 11)] ∧
        persistenceDiagramOfPairs squareOrdering (reducedPersistencePairs R) =
          PersistenceDiagram.ofList [(1, 3), (2, 4), (6, 7), (5, 10), (8, 9)] (by norm_num) ∧
        persistenceDiagramDimOfPairs squareOrdering (reducedPersistencePairs R) 0 =
          PersistenceDiagram.ofList [(1, 3), (2, 4), (6, 7)] (by norm_num) ∧
        persistenceDiagramDimOfPairs squareOrdering (reducedPersistencePairs R) 1 =
          PersistenceDiagram.ofList [(5, 10), (8, 9)] (by norm_num) := by
  obtain ⟨dL, dL', mL, tL, dC, dC', mC, tC, ϕ, hmL, hmC, hspec⟩ :=
    roundMatrix_evalHeReduceHE_eq_reduce squareOrdering (by decide : 2 ≤ 12)
  obtain ⟨hicc, herr, hround⟩ := hspec HEScheme.realProdScheme
  obtain ⟨hred_pairs, hpairs, hdiag, hdiag_dim⟩ :=
    persistenceRecovery_of_roundMatrix_evalHeReduceHE_eq
      HEScheme.realProdScheme squareOrdering hround
  refine ⟨dL, dL', mL, tL, dC, dC', mC, tC, ϕ, hmL, hmC, hicc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    have hj := herr j
    rw [reduce_boundaryMatrix_squareOrdering] at hj
    norm_num at hj ⊢
    exact hj
  · exact hround.trans reduce_boundaryMatrix_squareOrdering
  · exact hred_pairs.trans persistencePairs_boundaryMatrix_squareOrdering
  · exact hpairs.trans persistencePairs_boundaryMatrix_squareOrdering
  · exact hdiag.trans toPersistenceDiagram_squareOrdering
  · exact (hdiag_dim 0).trans toPersistenceDiagramDim_squareOrdering_zero
  · exact (hdiag_dim 1).trans toPersistenceDiagramDim_squareOrdering_one

end ConcreteSquareInstantiation

end

end Papers.arxiv_2307_01923
