module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Amy, "Complete Equational Theories
   for the Sum-Over-Paths with Unbalanced Amplitudes", arXiv:2306.16369,
   https://arxiv.org/abs/2306.16369, DOI: https://doi.org/10.4204/EPTCS.384.8. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16369.FExpr
public import Papers.arxiv_2306_16369.UnbalancedComplete

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Ring

/-!
# Multiplicative Sum-Over-Paths and Equational Theory `≡_ℱ`

Formalizes Definition 4.1 (`main.tex:529-536`), universality and equivalence
with full unbalanced sums (`main.tex:538`), and the equational theory `≡_ℱ`
(`fig:rewrite2`, `main.tex:540-576`) for the multiplicative fragment of the
unbalanced sum-over-paths over a field `F`.

## Main definitions

- `Papers.arxiv_2306_16369.MultSOP`: multiplicative sum-over-paths
  `∑_{y⃗} a |f₁ ⋯ fₙ⟩` without symbolic ring addition (`main.tex:529-536`).
- `Papers.arxiv_2306_16369.MultSOP.toUnbalancedSOP`: canonical embedding
  into `UnbalancedSOP`.
- `Papers.arxiv_2306_16369.MultSOP.normalForm` / `.IsNormalForm`: normal
  forms in the multiplicative fragment.
- `Papers.arxiv_2306_16369.FEquiv`: equational theory `≡_ℱ` (`fig:rewrite2`),
  with Rules `(H)` (`eq:iii`), `(O)` (`eq:ooo`), and `(A)` (`eq:aaa`, guarded
  by `(2 : F) ≠ 0` so division by `2` is well-defined and sound).

## Main results

- `Papers.arxiv_2306_16369.mult_universality`: universality of the
  multiplicative fragment (`main.tex:538`).
- `Papers.arxiv_2306_16369.mult_unique_normal_form`: unique normal form in
  the multiplicative fragment.
- `Papers.arxiv_2306_16369.unbalanced_equiv_multiplicative`: every closed
  unbalanced sum over a ring with `IsUnit (2 : R)` is `REquiv`-equivalent to
  the embedding of a closed multiplicative sum (`main.tex:538`).
- `Papers.arxiv_2306_16369.FEquiv.sound`: soundness of `FEquiv` over every
  field `F`.
-/

public section

namespace Papers.arxiv_2306_16369

/-- Multiplicative sum-over-paths `∑_{y⃗} a |f₁ ⋯ fₙ⟩` without symbolic ring addition
(Definition 4.1, `main.tex:529-536`). -/
@[ext] structure MultSOP (R : Type*) (n : ℕ) where
  /-- List of summed (bound) Boolean variables `y⃗`. -/
  boundVars : List ℕ
  /-- Multiplicative amplitude expression `a` in `FExpr R`. -/
  amp : FExpr R
  /-- Output basis state tuple `|f₁ ⋯ fₙ⟩`. -/
  ket : Fin n → BoolExpr

namespace MultSOP

/-- Canonical embedding of a multiplicative sum-over-paths into `UnbalancedSOP`. -/
def toUnbalancedSOP {R : Type*} {n : ℕ} (Ψ : MultSOP R n) : UnbalancedSOP R n :=
  ⟨Ψ.boundVars, Ψ.amp.toRExpr, Ψ.ket⟩

/-- All variables occurring in the amplitude or output ket of `Ψ`. -/
def bodyFv {R : Type*} {n : ℕ} (Ψ : MultSOP R n) : Finset ℕ :=
  Ψ.amp.fv ∪ Finset.univ.biUnion fun i => (Ψ.ket i).fv

/-- Free variables `FV(Ψ)` of a multiplicative sum-over-paths. -/
def fv {R : Type*} {n : ℕ} (Ψ : MultSOP R n) : Finset ℕ :=
  Ψ.bodyFv \ Ψ.boundVars.toFinset

/-- All variables appearing anywhere (free or bound) in `Ψ`. -/
def allVars {R : Type*} {n : ℕ} (Ψ : MultSOP R n) : Finset ℕ :=
  Ψ.bodyFv ∪ Ψ.boundVars.toFinset

/-- A multiplicative sum-over-paths is closed iff `FV(Ψ) = ∅`. -/
def IsClosed {R : Type*} {n : ℕ} (Ψ : MultSOP R n) : Prop :=
  Ψ.fv = ∅

/-- Bind one additional summed variable `y` around `Ψ`. -/
def sumVar {R : Type*} {n : ℕ} (y : ℕ) (Ψ : MultSOP R n) : MultSOP R n :=
  ⟨y :: Ψ.boundVars, Ψ.amp, Ψ.ket⟩

/-- Multiply the amplitude of `Ψ` on the left by `s`. -/
def mulAmp {R : Type*} {n : ℕ} (s : FExpr R) (Ψ : MultSOP R n) : MultSOP R n :=
  ⟨Ψ.boundVars, .mul s Ψ.amp, Ψ.ket⟩

/-- Vector semantics of `Ψ` in `R^{2^n}` under an assignment `env` to free variables. -/
def eval {R : Type*} [CommRing R] {n : ℕ} (env : ℕ → Bool) (Ψ : MultSOP R n) :
    (Fin n → Bool) → R :=
  Ψ.toUnbalancedSOP.eval env

/-- Denotation of a closed multiplicative sum-over-paths as a vector in `R^{2^n}`. -/
def denote {R : Type*} [CommRing R] {n : ℕ} (Ψ : MultSOP R n) : (Fin n → Bool) → R :=
  Ψ.eval (fun _ => false)

/-- Linear operator `R^{2^n} →ₗ[R] R^{2^m}` denoted by an open multiplicative sum `Ψ`. -/
def toLinearMap {R : Type*} [CommRing R] {n m : ℕ} (inputVars : Fin n → ℕ)
    (Ψ : MultSOP R m) : ((Fin n → Bool) → R) →ₗ[R] ((Fin m → Bool) → R) :=
  Ψ.toUnbalancedSOP.toLinearMap inputVars

/-- Normal form in the multiplicative fragment with explicit variable tuple `vars`. -/
def normalFormWith {R : Type*} [One R] {n : ℕ} (vars : Fin n → ℕ)
    (coeff : (Fin n → Bool) → R) : MultSOP R n :=
  ⟨(List.finRange n).map vars, FExpr.normalForm vars coeff, fun i => .var (vars i)⟩

/-- Canonical normal form in the multiplicative fragment over variables `0, ..., n - 1`. -/
def normalForm {R : Type*} [One R] {n : ℕ} (coeff : (Fin n → Bool) → R) : MultSOP R n :=
  normalFormWith Fin.val coeff

/-- Predicate asserting that `Ψ` is in canonical multiplicative normal form. -/
def IsNormalForm {R : Type*} [One R] {n : ℕ} (Ψ : MultSOP R n) : Prop :=
  ∃ coeff : (Fin n → Bool) → R, Ψ = normalForm coeff

@[simp] theorem boundVars_toUnbalancedSOP {R : Type*} {n : ℕ} (Ψ : MultSOP R n) :
    Ψ.toUnbalancedSOP.boundVars = Ψ.boundVars := by rfl

@[simp] theorem amp_toUnbalancedSOP {R : Type*} {n : ℕ} (Ψ : MultSOP R n) :
    Ψ.toUnbalancedSOP.amp = Ψ.amp.toRExpr := by rfl

@[simp] theorem ket_toUnbalancedSOP {R : Type*} {n : ℕ} (Ψ : MultSOP R n) :
    Ψ.toUnbalancedSOP.ket = Ψ.ket := by rfl

@[simp] theorem boundVars_sumVar {R : Type*} {n : ℕ} (y : ℕ) (Ψ : MultSOP R n) :
    (Ψ.sumVar y).boundVars = y :: Ψ.boundVars := by rfl

@[simp] theorem amp_sumVar {R : Type*} {n : ℕ} (y : ℕ) (Ψ : MultSOP R n) :
    (Ψ.sumVar y).amp = Ψ.amp := by rfl

@[simp] theorem ket_sumVar {R : Type*} {n : ℕ} (y : ℕ) (Ψ : MultSOP R n) :
    (Ψ.sumVar y).ket = Ψ.ket := by rfl

@[simp] theorem sumVar_mk {R : Type*} {n : ℕ} (y : ℕ) (ys : List ℕ) (a : FExpr R)
    (ket : Fin n → BoolExpr) :
    (MultSOP.mk ys a ket).sumVar y = ⟨y :: ys, a, ket⟩ := by rfl

@[simp] theorem boundVars_mulAmp {R : Type*} {n : ℕ} (s : FExpr R) (Ψ : MultSOP R n) :
    (Ψ.mulAmp s).boundVars = Ψ.boundVars := by rfl

@[simp] theorem amp_mulAmp {R : Type*} {n : ℕ} (s : FExpr R) (Ψ : MultSOP R n) :
    (Ψ.mulAmp s).amp = .mul s Ψ.amp := by rfl

@[simp] theorem ket_mulAmp {R : Type*} {n : ℕ} (s : FExpr R) (Ψ : MultSOP R n) :
    (Ψ.mulAmp s).ket = Ψ.ket := by rfl

@[simp] theorem mulAmp_mk {R : Type*} {n : ℕ} (s : FExpr R) (ys : List ℕ) (a : FExpr R)
    (ket : Fin n → BoolExpr) :
    (MultSOP.mk ys a ket).mulAmp s = ⟨ys, .mul s a, ket⟩ := by rfl

@[simp] theorem boundVars_normalFormWith {R : Type*} [One R] {n : ℕ} (vars : Fin n → ℕ)
    (coeff : (Fin n → Bool) → R) :
    (normalFormWith vars coeff).boundVars = (List.finRange n).map vars := by rfl

@[simp] theorem amp_normalFormWith {R : Type*} [One R] {n : ℕ} (vars : Fin n → ℕ)
    (coeff : (Fin n → Bool) → R) :
    (normalFormWith vars coeff).amp = FExpr.normalForm vars coeff := by rfl

@[simp] theorem ket_normalFormWith {R : Type*} [One R] {n : ℕ} (vars : Fin n → ℕ)
    (coeff : (Fin n → Bool) → R) :
    (normalFormWith vars coeff).ket = fun i => .var (vars i) := by rfl

theorem normalForm_eq_normalFormWith {R : Type*} [One R] {n : ℕ}
    (coeff : (Fin n → Bool) → R) :
    normalForm coeff = normalFormWith Fin.val coeff := by rfl

@[simp] theorem ket_normalForm {R : Type*} [One R] {n : ℕ}
    (coeff : (Fin n → Bool) → R) (i : Fin n) :
    (normalForm coeff).ket i = .var i.val := by rfl

/-- Membership characterization for `MultSOP.allVars`. -/
theorem mem_allVars_iff {R : Type*} {n : ℕ} {Ψ : MultSOP R n} {v : ℕ} :
    v ∈ Ψ.allVars ↔ v ∈ Ψ.amp.fv ∨ (∃ i : Fin n, v ∈ (Ψ.ket i).fv) ∨ v ∈ Ψ.boundVars := by
  simp [allVars, bodyFv]

/-- Membership characterization for `MultSOP.fv`. -/
theorem mem_fv_iff {R : Type*} {n : ℕ} {Ψ : MultSOP R n} {v : ℕ} :
    v ∈ Ψ.fv ↔ (v ∈ Ψ.amp.fv ∨ ∃ i : Fin n, v ∈ (Ψ.ket i).fv) ∧ v ∉ Ψ.boundVars := by
  simp [fv, bodyFv]

/-- Characterization of closedness for `MultSOP`. -/
theorem isClosed_iff {R : Type*} {n : ℕ} {Ψ : MultSOP R n} :
    Ψ.IsClosed ↔ ∀ v, (v ∈ Ψ.amp.fv ∨ ∃ i : Fin n, v ∈ (Ψ.ket i).fv) → v ∈ Ψ.boundVars := by
  rw [IsClosed, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h v hv
    by_contra hnot
    exact h v (mem_fv_iff.mpr ⟨hv, hnot⟩)
  · intro h v hv
    rcases mem_fv_iff.mp hv with ⟨hbody, hnot⟩
    exact hnot (h v hbody)

/-- `toUnbalancedSOP` preserves `fv`. -/
theorem fv_toUnbalancedSOP {R : Type*} {n : ℕ} (Ψ : MultSOP R n) :
    Ψ.toUnbalancedSOP.fv = Ψ.fv := by
  ext v
  rw [UnbalancedSOP.mem_fv_iff, mem_fv_iff]
  simp

/-- `toUnbalancedSOP` preserves `IsClosed`. -/
theorem isClosed_toUnbalancedSOP_iff {R : Type*} {n : ℕ} (Ψ : MultSOP R n) :
    Ψ.toUnbalancedSOP.IsClosed ↔ Ψ.IsClosed := by
  rw [UnbalancedSOP.isClosed_iff, isClosed_iff]
  simp

/-- `toUnbalancedSOP` preserves `denote`. -/
@[simp] theorem denote_toUnbalancedSOP {R : Type*} [CommRing R] {n : ℕ} (Ψ : MultSOP R n) :
    Ψ.toUnbalancedSOP.denote = Ψ.denote := by
  rw [UnbalancedSOP.denote_eq_eval, denote, eval]

/-- `toUnbalancedSOP` maps `MultSOP.normalFormWith` to `UnbalancedSOP.normalFormWith`. -/
theorem toUnbalancedSOP_normalFormWith {R : Type*} [One R] {n : ℕ} (vars : Fin n → ℕ)
    (coeff : (Fin n → Bool) → R) :
    (normalFormWith vars coeff).toUnbalancedSOP = UnbalancedSOP.normalFormWith vars coeff := by
  ext
  · simp
  · simp [FExpr.toRExpr_normalForm]
  · simp

/-- `toUnbalancedSOP` maps `MultSOP.normalForm` to `UnbalancedSOP.normalForm`. -/
theorem toUnbalancedSOP_normalForm {R : Type*} [One R] {n : ℕ}
    (coeff : (Fin n → Bool) → R) :
    (normalForm coeff).toUnbalancedSOP = UnbalancedSOP.normalForm coeff := by
  rw [normalForm, UnbalancedSOP.normalForm_eq_normalFormWith]
  exact toUnbalancedSOP_normalFormWith Fin.val coeff

/-- `normalFormWith vars coeff` is closed. -/
theorem isClosed_normalFormWith {R : Type*} [One R] {n : ℕ} (vars : Fin n → ℕ)
    (coeff : (Fin n → Bool) → R) : (normalFormWith vars coeff).IsClosed := by
  rw [← isClosed_toUnbalancedSOP_iff, toUnbalancedSOP_normalFormWith]
  exact UnbalancedSOP.isClosed_normalFormWith vars coeff

/-- `normalForm coeff` is closed. -/
theorem isClosed_normalForm {R : Type*} [One R] {n : ℕ} (coeff : (Fin n → Bool) → R) :
    (normalForm coeff).IsClosed :=
  isClosed_normalFormWith Fin.val coeff

/-- Evaluating `MultSOP.normalForm coeff` yields `coeff`. -/
@[simp] theorem denote_normalForm {R : Type*} [CommRing R] {n : ℕ}
    (coeff : (Fin n → Bool) → R) : (normalForm coeff).denote = coeff := by
  rw [← denote_toUnbalancedSOP, toUnbalancedSOP_normalForm, UnbalancedSOP.denote_normalForm]

/-- Evaluation of a `MultSOP` with no bound variables at the default environment. -/
@[simp] theorem denote_nil {R : Type*} [CommRing R] {n : ℕ} (amp : FExpr R)
    (ket : Fin n → BoolExpr) (b : Fin n → Bool) :
    (MultSOP.mk [] amp ket).denote b =
      if (fun i => (ket i).eval (fun _ => false)) = b then amp.eval (fun _ => false) else 0 := by
  rw [← denote_toUnbalancedSOP]
  have h : (MultSOP.mk [] amp ket).toUnbalancedSOP = ⟨[], amp.toRExpr, ket⟩ := rfl
  rw [h, UnbalancedSOP.denote_nil, FExpr.eval_toRExpr]

@[simp] theorem eval_sumVar {R : Type*} [CommRing R] {n : ℕ} (y : ℕ) (Ψ : MultSOP R n)
    (env : ℕ → Bool) (b : Fin n → Bool) :
    (Ψ.sumVar y).eval env b =
      Ψ.eval (Function.update env y false) b + Ψ.eval (Function.update env y true) b := by
  have h : (Ψ.sumVar y).toUnbalancedSOP = Ψ.toUnbalancedSOP.sumVar y := by
    ext <;> simp
  rw [eval, h, UnbalancedSOP.eval_sumVar, eval, eval]

/-- Multiplication by `s` disjoint from `Ψ.boundVars` scales `Ψ.eval env` by `s.eval env`. -/
theorem eval_mulAmp {R : Type*} [CommRing R] {n : ℕ} (s : FExpr R) (Ψ : MultSOP R n)
    (hs : Disjoint s.fv Ψ.boundVars.toFinset) (env : ℕ → Bool) (b : Fin n → Bool) :
    (Ψ.mulAmp s).eval env b = s.eval env * Ψ.eval env b := by
  have hs' : Disjoint s.toRExpr.fv Ψ.toUnbalancedSOP.boundVars.toFinset := by
    simpa [FExpr.fv_toRExpr] using hs
  have hmk : (Ψ.mulAmp s).toUnbalancedSOP = Ψ.toUnbalancedSOP.mulAmp s.toRExpr := by
    ext <;> simp
  rw [eval, hmk, UnbalancedSOP.eval_mulAmp _ _ hs', FExpr.eval_toRExpr, eval]

end MultSOP

/-- Universality of the multiplicative fragment (`main.tex:538`): every linear operator
`R^{2^n} →ₗ[R] R^{2^m}` can be expressed as a multiplicative sum-over-paths. -/
theorem mult_universality {R : Type*} [CommRing R] {n m : ℕ}
    (A : ((Fin n → Bool) → R) →ₗ[R] ((Fin m → Bool) → R)) :
    ∃ Ψ : MultSOP R m,
      Ψ.fv ⊆ Finset.univ.image (Fin.val : Fin n → ℕ) ∧
      Ψ.toLinearMap (Fin.val : Fin n → ℕ) = A := by
  let coeff : (Fin (n + m) → Bool) → R := fun z =>
    A (Pi.single (fun i : Fin n => z (Fin.castAdd m i)) 1)
      (fun j : Fin m => z (Fin.natAdd n j))
  let outVars : Fin m → ℕ := fun j => n + j.val
  let Ψ : MultSOP R m :=
    ⟨(List.finRange m).map outVars,
     FExpr.normalForm (Fin.val : Fin (n + m) → ℕ) coeff,
     fun j => .var (outVars j)⟩
  have hout_inj : Function.Injective outVars := fun j₁ j₂ h =>
    Fin.ext (Nat.add_left_cancel h)
  refine ⟨Ψ, ?_, ?_⟩
  · intro v hv
    rw [MultSOP.mem_fv_iff] at hv
    simp only [Ψ, List.mem_map, List.mem_finRange, true_and, BoolExpr.fv_var,
      Finset.mem_singleton] at hv
    rcases hv with ⟨hamp | ⟨j, rfl⟩, hnot⟩
    · have hmem := FExpr.fv_normalForm_subset (Fin.val : Fin (n + m) → ℕ) coeff hamp
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hmem ⊢
      rcases hmem with ⟨k, rfl⟩
      by_cases hkn : k.val < n
      · exact ⟨⟨k.val, hkn⟩, rfl⟩
      · exfalso
        apply hnot
        refine ⟨⟨k.val - n, by omega⟩, ?_⟩
        simp only [outVars]
        omega
    · exact (hnot ⟨j, rfl⟩).elim
  · ext v b
    have hbasis : ∀ x : Fin n → Bool,
        Ψ.eval (UnbalancedSOP.inputEnv (Fin.val : Fin n → ℕ) x) b =
          A (Pi.single x 1) b := by
      intro x
      rw [MultSOP.eval, UnbalancedSOP.eval_eq_evalAux]
      simp only [MultSOP.boundVars_toUnbalancedSOP, MultSOP.amp_toUnbalancedSOP,
        MultSOP.ket_toUnbalancedSOP, Ψ, FExpr.toRExpr_normalForm]
      rw [UnbalancedSOP.evalAux_var_ket_list (List.finRange m) (List.nodup_finRange m)
        outVars hout_inj]
      have hall : ∀ j : Fin m, j ∉ List.finRange m →
          UnbalancedSOP.inputEnv (Fin.val : Fin n → ℕ) x (outVars j) = b j :=
        fun j hj => (hj (List.mem_finRange j)).elim
      rw [ite_eq_left hall, RExpr.eval_normalForm]
      have harg :
          (fun k : Fin (n + m) =>
            match (List.finRange m).find? (fun j => decide (outVars j = k.val)) with
            | some j => b j
            | none => UnbalancedSOP.inputEnv (Fin.val : Fin n → ℕ) x k.val) =
          Fin.append x b := by
        funext k
        by_cases hkn : k.val < n
        · have hk : k = Fin.castAdd m ⟨k.val, hkn⟩ := Fin.ext rfl
          have hnone : (List.finRange m).find? (fun j => decide (outVars j = k.val)) = none := by
            rw [List.find?_eq_none]
            intro j _
            simp only [decide_eq_true_eq, outVars]
            omega
          rw [hnone, hk]
          simp only [Fin.append_left]
          exact UnbalancedSOP.inputEnv_apply Fin.val_injective x ⟨k.val, hkn⟩
        · have hkm : k.val - n < m := by omega
          let j₀ : Fin m := ⟨k.val - n, hkm⟩
          have hk : k = Fin.natAdd n j₀ := Fin.ext (by dsimp [j₀]; omega)
          have hfind :
              (List.finRange m).find? (fun j => decide (outVars j = k.val)) = some j₀ := by
            cases hf : (List.finRange m).find? (fun j => decide (outVars j = k.val)) with
            | none =>
              have hnone := List.find?_eq_none.mp hf j₀ (List.mem_finRange j₀)
              simp only [decide_eq_true_eq, outVars, j₀] at hnone
              omega
            | some j =>
              have hsome := List.find?_some hf
              simp only [decide_eq_true_eq] at hsome
              congr 1
              apply hout_inj
              rw [hsome]
              dsimp [outVars, j₀]
              omega
          rw [hfind, hk, Fin.append_right]
      refine (congrArg coeff harg).trans ?_
      dsimp only [coeff]
      have hleft : (fun i : Fin n => Fin.append x b (Fin.castAdd m i)) = x := by
        funext i; exact Fin.append_left x b i
      have hright : (fun j : Fin m => Fin.append x b (Fin.natAdd n j)) = b := by
        funext j; exact Fin.append_right x b j
      rw [hleft, hright]
    have hv : v = ∑ x : Fin n → Bool, v x • Pi.single x (1 : R) := by
      funext y
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv]
    rw [MultSOP.toLinearMap, UnbalancedSOP.toLinearMap_apply]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    funext x
    exact congrArg (v x * ·) (hbasis x)

/-- Unique normal form in the multiplicative fragment (`main.tex:538`). -/
theorem mult_unique_normal_form {R : Type*} [CommRing R] {n : ℕ} (Ψ : (Fin n → Bool) → R) :
    ∃! S : MultSOP R n, S.IsNormalForm ∧ S.denote = Ψ := by
  refine ⟨MultSOP.normalForm Ψ, ⟨⟨Ψ, rfl⟩, MultSOP.denote_normalForm Ψ⟩, ?_⟩
  rintro S ⟨⟨coeff, rfl⟩, hden⟩
  rw [MultSOP.denote_normalForm] at hden
  rw [hden]

/-- Equivalence of the full unbalanced sum-over-paths and the multiplicative fragment
up to `REquiv` (`main.tex:538`): every closed unbalanced sum over a ring `R` with
`IsUnit (2 : R)` is `REquiv`-equivalent to the embedding of a closed multiplicative sum. -/
theorem unbalanced_equiv_multiplicative {R : Type*} [CommRing R] (h2 : IsUnit (2 : R)) {n : ℕ}
    (Ψ : UnbalancedSOP R n) (hΨ : Ψ.IsClosed) :
    ∃ Φ : MultSOP R n, Φ.IsClosed ∧ REquiv Ψ Φ.toUnbalancedSOP := by
  refine ⟨MultSOP.normalForm Ψ.denote, MultSOP.isClosed_normalForm Ψ.denote, ?_⟩
  rw [MultSOP.toUnbalancedSOP_normalForm]
  exact REquiv.to_normalForm h2 Ψ hΨ

/-- Equational theory `≡_ℱ` for multiplicative sums over a field `F`
(`fig:rewrite2`, `main.tex:540-576`), combining `BoolEquiv`, `FExprEquiv`,
bound-variable structural rules, congruences, Rule `(H)` (`eq:iii`),
Rule `(O)` (`eq:ooo`), and Rule `(A)` (`eq:aaa`, guarded by `(2 : F) ≠ 0` so
`(α + β) / 2` is well-defined and sound). -/
inductive FEquiv {F : Type*} [Field F] {n : ℕ} :
    MultSOP F n → MultSOP F n → Prop where
  /-- Reflexivity. -/
  | refl (Ψ : MultSOP F n) : FEquiv Ψ Ψ
  /-- Symmetry. -/
  | symm {Ψ Φ : MultSOP F n} : FEquiv Ψ Φ → FEquiv Φ Ψ
  /-- Transitivity. -/
  | trans {Ψ Φ Χ : MultSOP F n} : FEquiv Ψ Φ → FEquiv Φ Χ → FEquiv Ψ Χ
  /-- Congruence for `FExprEquiv` in the amplitude. -/
  | amp_congr (ys : List ℕ) {a₁ a₂ : FExpr F} (h : FExprEquiv a₁ a₂) (ket : Fin n → BoolExpr) :
      FEquiv ⟨ys, a₁, ket⟩ ⟨ys, a₂, ket⟩
  /-- Congruence for `BoolEquiv` in the output ket. -/
  | ket_congr (ys : List ℕ) (a : FExpr F) {ket₁ ket₂ : Fin n → BoolExpr}
      (h : ∀ i, BoolEquiv (ket₁ i) (ket₂ i)) :
      FEquiv ⟨ys, a, ket₁⟩ ⟨ys, a, ket₂⟩
  /-- Congruence under binding a summation variable. -/
  | sumVar_congr (y : ℕ) {Ψ Φ : MultSOP F n} :
      FEquiv Ψ Φ → FEquiv (Ψ.sumVar y) (Φ.sumVar y)
  /-- Congruence under multiplying by a capture-free amplitude. -/
  | mulAmp_congr (s : FExpr F) {Ψ Φ : MultSOP F n}
      (hΨ : Disjoint s.fv Ψ.boundVars.toFinset)
      (hΦ : Disjoint s.fv Φ.boundVars.toFinset) :
      FEquiv Ψ Φ → FEquiv (Ψ.mulAmp s) (Φ.mulAmp s)
  /-- Commutativity of adjacent summed variables. -/
  | swap_bound (x y : ℕ) (ys : List ℕ) (a : FExpr F) (ket : Fin n → BoolExpr) :
      FEquiv ⟨x :: y :: ys, a, ket⟩ ⟨y :: x :: ys, a, ket⟩
  /-- Alpha-renaming of a bound variable `x` to a fresh variable `y`. -/
  | alpha_rename (x y : ℕ) (ys : List ℕ) (a : FExpr F) (ket : Fin n → BoolExpr)
      (hx : x ∉ ys) (hy : y ∉ (MultSOP.mk ys a ket).allVars) :
      FEquiv ⟨x :: ys, a, ket⟩
        ⟨y :: ys, a.subst x (.var y), fun i => (ket i).subst x (.var y)⟩
  /-- **Rule `(H)`** (`eq:iii`, `main.tex:566`):
  `∑_{x,y} (-1)^{y(x ⊕ f)} |Ψ(x)⟩ ≡ 2 |Ψ(f)⟩`. -/
  | ruleH (x y : ℕ) (f : BoolExpr) (Ψ : MultSOP F n)
      (hxy : x ≠ y) (hfx : x ∉ f.fv) (hfy : y ∉ f.fv)
      (hyΨ : y ∉ Ψ.allVars) (hxΨ : x ∉ Ψ.boundVars)
      (hfΨ : Disjoint f.fv Ψ.boundVars.toFinset) :
      FEquiv
        ⟨x :: y :: Ψ.boundVars,
         .mul (.pow (.const (-1)) (.mul (.var y) (.xor (.var x) f))) Ψ.amp,
         Ψ.ket⟩
        ⟨Ψ.boundVars,
         .mul (.const 2) (Ψ.amp.subst x f),
         fun i => (Ψ.ket i).subst x f⟩
  /-- **Rule `(O)`** (`eq:ooo`, `main.tex:568-569`):
  `∑_{y, z} a₁^x(y) a₂^{¬ x}(z) |Ψ(x)⟩ ≡ 2 ∑_y a₁^x(y) a₂^{¬ x}(y) |Ψ(x)⟩`. -/
  | ruleO (x y z : ℕ) (a₁ a₂ : FExpr F) (Ψ : MultSOP F n)
      (hyz : y ≠ z) (hyx : y ≠ x) (hzx : z ≠ x)
      (hxΨ : x ∉ Ψ.boundVars) (hyΨ : y ∉ Ψ.allVars) (hzΨ : z ∉ Ψ.allVars)
      (hza₁ : z ∉ a₁.fv) (hya₂ : y ∉ a₂.fv)
      (ha₁Ψ : Disjoint a₁.fv Ψ.boundVars.toFinset)
      (ha₂Ψ : Disjoint a₂.fv Ψ.boundVars.toFinset) :
      FEquiv
        ⟨y :: z :: Ψ.boundVars,
         .mul (.mul (.pow a₁ (.var x)) (.pow a₂ (BoolExpr.var x).neg)) Ψ.amp,
         Ψ.ket⟩
        ⟨y :: Ψ.boundVars,
         .mul (.const 2)
           (.mul (.mul (.pow a₁ (.var x)) (.pow (a₂.subst z (.var y)) (BoolExpr.var x).neg))
             Ψ.amp),
         Ψ.ket⟩
  /-- **Rule `(A)`** (`eq:aaa`, `main.tex:571`, guarded by `(2 : F) ≠ 0`):
  `∑_y (α^y β^{¬ y})^f |Ψ⟩ ≡ 2 ((α + β) / 2)^f |Ψ⟩`. -/
  | ruleA (h2 : (2 : F) ≠ 0) (y : ℕ) (α β : F) (f : BoolExpr) (Ψ : MultSOP F n)
      (hyf : y ∉ f.fv) (hyΨ : y ∉ Ψ.allVars)
      (hfΨ : Disjoint f.fv Ψ.boundVars.toFinset) :
      FEquiv
        ⟨y :: Ψ.boundVars,
         .mul (.pow (.mul (.pow (.const α) (.var y)) (.pow (.const β) (BoolExpr.var y).neg)) f)
           Ψ.amp,
         Ψ.ket⟩
        ⟨Ψ.boundVars,
         .mul (.const 2) (.mul (.pow (.const ((α + β) / 2)) f) Ψ.amp),
         Ψ.ket⟩

namespace FEquiv

private theorem toRExpr_subst {R : Type*} (a : FExpr R) (x : ℕ) (g : BoolExpr) :
    (a.subst x g).toRExpr = a.toRExpr.subst x g := by
  induction a with
  | const α => simp
  | pow a f ih => simp [ih]
  | mul a₁ a₂ ih₁ ih₂ => simp [ih₁, ih₂]

private theorem eval_drop_var {F : Type*} [Field F] {n : ℕ} (Ψ : MultSOP F n) {y : ℕ}
    (hy : y ∉ Ψ.allVars) (env : ℕ → Bool) (c : Bool) :
    Ψ.eval (Function.update env y c) = Ψ.eval env := by
  apply UnbalancedSOP.eval_congr
  intro v hv
  rw [UnbalancedSOP.mem_fv_iff] at hv
  have hne : v ≠ y := by
    rintro rfl
    apply hy
    rw [MultSOP.mem_allVars_iff]
    rcases hv.1 with hamp | hket
    · exact Or.inl (by simpa [FExpr.fv_toRExpr] using hamp)
    · exact Or.inr (Or.inl hket)
  simp [Function.update_of_ne hne]

/-- Soundness of `FEquiv`: equivalent multiplicative sums denote the exact same
function of free variable assignments over every field `F`. -/
theorem sound {F : Type*} [Field F] {n : ℕ} {Ψ Φ : MultSOP F n}
    (h : FEquiv Ψ Φ) (env : ℕ → Bool) : Ψ.eval env = Φ.eval env := by
  induction h generalizing env with
  | refl => rfl
  | symm _ ih => exact (ih env).symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ env).trans (ih₂ env)
  | @amp_congr ys a₁ a₂ ha ket =>
    have hR : RExprEquiv a₁.toRExpr a₂.toRExpr := RExprEquiv.complete fun e => by
      simpa [FExpr.eval_toRExpr] using ha.sound e
    exact (REquiv.amp_congr ys hR ket).sound env
  | ket_congr ys a hket =>
    exact (REquiv.ket_congr ys a.toRExpr hket).sound env
  | sumVar_congr y _ ih =>
    funext b
    simp only [MultSOP.eval_sumVar, ih]
  | mulAmp_congr s hΨ hΦ _ ih =>
    funext b
    simp only [MultSOP.eval_mulAmp _ _ hΨ, MultSOP.eval_mulAmp _ _ hΦ, ih]
  | swap_bound x y ys a ket =>
    exact (REquiv.swap_bound x y ys a.toRExpr ket).sound env
  | alpha_rename x y ys a ket hx hy =>
    have hy' : y ∉ (UnbalancedSOP.mk ys a.toRExpr ket).allVars := by
      rw [UnbalancedSOP.mem_allVars_iff]
      intro hmem
      apply hy
      rw [MultSOP.mem_allVars_iff]
      simpa [FExpr.fv_toRExpr] using hmem
    have hR := (REquiv.alpha_rename x y ys a.toRExpr ket hx hy').sound env
    simpa [MultSOP.eval, MultSOP.toUnbalancedSOP, toRExpr_subst] using hR
  | ruleH x y f Ψ hxy hfx hfy hyΨ hxΨ hfΨ =>
    have hy' : y ∉ Ψ.toUnbalancedSOP.allVars := by
      rw [UnbalancedSOP.mem_allVars_iff]
      intro hmem
      apply hyΨ
      rw [MultSOP.mem_allVars_iff]
      simpa [FExpr.fv_toRExpr] using hmem
    have hR := (REquiv.ruleH x y f Ψ.toUnbalancedSOP hxy hfx hfy hy' hxΨ hfΨ).sound env
    simpa [MultSOP.eval, MultSOP.toUnbalancedSOP, toRExpr_subst] using hR
  | ruleO x y z a₁ a₂ Ψ hyz hyx hzx hxΨ hyΨ hzΨ hza₁ hya₂ ha₁Ψ ha₂Ψ =>
    funext b
    have hdisj₁ : Disjoint (FExpr.mul (.pow a₁ (.var x)) (.pow a₂ (BoolExpr.var x).neg)).fv
        Ψ.boundVars.toFinset := by
      rw [Finset.disjoint_left]
      intro v hv hvb
      simp only [FExpr.fv_mul, FExpr.fv_pow, BoolExpr.fv_var, BoolExpr.fv_neg,
        Finset.mem_union, Finset.mem_singleton] at hv
      rw [List.mem_toFinset] at hvb
      rcases hv with (hv1 | rfl) | (hv2 | rfl)
      · exact Finset.disjoint_left.mp ha₁Ψ hv1 (by simpa using hvb)
      · exact hxΨ hvb
      · exact Finset.disjoint_left.mp ha₂Ψ hv2 (by simpa using hvb)
      · exact hxΨ hvb
    have hdisj₂ : Disjoint
        (FExpr.mul (.pow a₁ (.var x)) (.pow (a₂.subst z (.var y)) (BoolExpr.var x).neg)).fv
        Ψ.boundVars.toFinset := by
      rw [Finset.disjoint_left]
      intro v hv hvb
      simp only [FExpr.fv_mul, FExpr.fv_pow, BoolExpr.fv_var, BoolExpr.fv_neg,
        Finset.mem_union, Finset.mem_singleton] at hv
      rw [List.mem_toFinset] at hvb
      rcases hv with (hv1 | rfl) | (hv2 | rfl)
      · exact Finset.disjoint_left.mp ha₁Ψ hv1 (by simpa using hvb)
      · exact hxΨ hvb
      · have hsub := FExpr.fv_subst_subset z (.var y) a₂ hv2
        simp only [BoolExpr.fv_var, Finset.mem_union, Finset.mem_erase,
          Finset.mem_singleton] at hsub
        rcases hsub with ⟨_, hva₂⟩ | rfl
        · exact Finset.disjoint_left.mp ha₂Ψ hva₂ (by simpa using hvb)
        · exact hyΨ (MultSOP.mem_allVars_iff.mpr (Or.inr (Or.inr hvb)))
      · exact hxΨ hvb
    have hlhs_eq : (MultSOP.mk (y :: z :: Ψ.boundVars)
        (.mul (.mul (.pow a₁ (.var x)) (.pow a₂ (BoolExpr.var x).neg)) Ψ.amp) Ψ.ket) =
        ((Ψ.mulAmp (.mul (.pow a₁ (.var x)) (.pow a₂ (BoolExpr.var x).neg))).sumVar z).sumVar y :=
      by ext <;> simp
    have hrhs_eq : (MultSOP.mk (y :: Ψ.boundVars)
        (.mul (.const 2)
          (.mul (.mul (.pow a₁ (.var x)) (.pow (a₂.subst z (.var y)) (BoolExpr.var x).neg))
            Ψ.amp)) Ψ.ket) =
        ((Ψ.mulAmp (.mul (.pow a₁ (.var x))
          (.pow (a₂.subst z (.var y)) (BoolExpr.var x).neg))).mulAmp (.const 2)).sumVar y := by
      ext <;> simp
    rw [hlhs_eq, hrhs_eq]
    have h2disj : Disjoint (FExpr.const (2 : F)).fv
        (Ψ.mulAmp (.mul (.pow a₁ (.var x))
          (.pow (a₂.subst z (.var y)) (BoolExpr.var x).neg))).boundVars.toFinset := by
      simp
    simp only [MultSOP.eval_sumVar, MultSOP.eval_mulAmp _ _ h2disj,
      MultSOP.eval_mulAmp _ _ hdisj₁, MultSOP.eval_mulAmp _ _ hdisj₂]
    have hΨyz (cy cz : Bool) :
        Ψ.eval (Function.update (Function.update env y cy) z cz) b = Ψ.eval env b := by
      rw [eval_drop_var Ψ hzΨ, eval_drop_var Ψ hyΨ]
    have hΨy (cy : Bool) : Ψ.eval (Function.update env y cy) b = Ψ.eval env b := by
      rw [eval_drop_var Ψ hyΨ]
    rw [hΨyz false false, hΨyz false true, hΨyz true false, hΨyz true true,
      hΨy false, hΨy true]
    simp only [FExpr.eval_mul, FExpr.eval_const, FExpr.eval_pow, BoolExpr.eval_var,
      BoolExpr.eval_neg, Function.update_of_ne (Ne.symm hzx),
      Function.update_of_ne (Ne.symm hyx), FExpr.eval_subst,
      FExpr.eval_update_of_notMem hza₁, Function.update_self]
    have ha₂_eq (cy cz : Bool) :
        a₂.eval (Function.update (Function.update env y cy) z cz) =
        a₂.eval (Function.update env z cz) := by
      rw [Function.update_comm hyz]
      exact FExpr.eval_update_of_notMem hya₂ cy
    rw [ha₂_eq false false, ha₂_eq false true, ha₂_eq true false, ha₂_eq true true]
    cases hx : env x
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, one_mul]
      ring
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, mul_one]
      ring
  | ruleA h2 y α β f Ψ hyf hyΨ hfΨ =>
    funext b
    have hdisj₁ : Disjoint
        (FExpr.pow (.mul (.pow (.const α) (.var y)) (.pow (.const β) (BoolExpr.var y).neg)) f).fv
        Ψ.boundVars.toFinset := by
      rw [Finset.disjoint_left]
      intro v hv hvb
      simp only [FExpr.fv_pow, FExpr.fv_mul, FExpr.fv_const, Finset.empty_union,
        BoolExpr.fv_var, BoolExpr.fv_neg, Finset.mem_union, Finset.mem_singleton, or_self] at hv
      rw [List.mem_toFinset] at hvb
      rcases hv with rfl | hvf
      · exact hyΨ (MultSOP.mem_allVars_iff.mpr (Or.inr (Or.inr hvb)))
      · exact Finset.disjoint_left.mp hfΨ hvf (by simpa using hvb)
    have hdisj₂ : Disjoint (FExpr.pow (.const ((α + β) / 2)) f).fv
        Ψ.boundVars.toFinset := by
      rw [Finset.disjoint_left]
      intro v hv hvb
      simp only [FExpr.fv_pow, FExpr.fv_const, Finset.empty_union] at hv
      exact Finset.disjoint_left.mp hfΨ hv hvb
    have hlhs_eq : (MultSOP.mk (y :: Ψ.boundVars)
        (.mul (.pow (.mul (.pow (.const α) (.var y))
          (.pow (.const β) (BoolExpr.var y).neg)) f) Ψ.amp) Ψ.ket) =
        (Ψ.mulAmp (.pow (.mul (.pow (.const α) (.var y))
          (.pow (.const β) (BoolExpr.var y).neg)) f)).sumVar y := by
      ext <;> simp
    have hrhs_eq : (MultSOP.mk Ψ.boundVars
        (.mul (.const 2) (.mul (.pow (.const ((α + β) / 2)) f) Ψ.amp)) Ψ.ket) =
        (Ψ.mulAmp (.pow (.const ((α + β) / 2)) f)).mulAmp (.const 2) := by
      ext <;> simp
    rw [hlhs_eq, hrhs_eq]
    have h2disj : Disjoint (FExpr.const (2 : F)).fv
        (Ψ.mulAmp (.pow (.const ((α + β) / 2)) f)).boundVars.toFinset := by
      simp
    simp only [MultSOP.eval_sumVar, MultSOP.eval_mulAmp _ _ h2disj,
      MultSOP.eval_mulAmp _ _ hdisj₁, MultSOP.eval_mulAmp _ _ hdisj₂]
    rw [eval_drop_var Ψ hyΨ, eval_drop_var Ψ hyΨ]
    simp only [FExpr.eval_pow, FExpr.eval_mul, FExpr.eval_const, BoolExpr.eval_var,
      BoolExpr.eval_neg, Function.update_self, BoolExpr.eval_update_of_notMem hyf]
    cases hf : f.eval env
    · simp only [Bool.false_eq_true, ↓reduceIte]
      ring
    · simp only [↓reduceIte, Bool.false_eq_true, Bool.not_false, Bool.not_true, one_mul, mul_one]
      have hdiv : (2 : F) * ((α + β) / 2) = α + β := mul_div_cancel₀ (α + β) h2
      rw [← mul_assoc, hdiv]
      ring

/-- Soundness for closed multiplicative sums: `FEquiv Ψ Φ → Ψ.denote = Φ.denote`. -/
theorem sound_denote {F : Type*} [Field F] {n : ℕ} {Ψ Φ : MultSOP F n}
    (h : FEquiv Ψ Φ) : Ψ.denote = Φ.denote :=
  h.sound (fun _ => false)

/-- Permuting bound summation variables preserves `FEquiv`. -/
theorem perm_bound {F : Type*} [Field F] {n : ℕ} {l₁ l₂ : List ℕ} (hp : l₁.Perm l₂)
    (a : FExpr F) (ket : Fin n → BoolExpr) :
    FEquiv ⟨l₁, a, ket⟩ ⟨l₂, a, ket⟩ := by
  induction hp with
  | nil => exact refl _
  | cons x _ ih => exact sumVar_congr x ih
  | swap x y l => exact swap_bound y x l a ket
  | trans _ _ ih₁ ih₂ => exact trans ih₁ ih₂

/-- Wrapping a list of outer bound variables preserves `FEquiv`. -/
theorem sumVars_congr {F : Type*} [Field F] {n : ℕ} (ws : List ℕ)
    {Ψ Φ : MultSOP F n} (h : FEquiv Ψ Φ) :
    FEquiv ⟨ws ++ Ψ.boundVars, Ψ.amp, Ψ.ket⟩ ⟨ws ++ Φ.boundVars, Φ.amp, Φ.ket⟩ := by
  induction ws with
  | nil => exact h
  | cons w ws ih => exact sumVar_congr w ih

end FEquiv

end Papers.arxiv_2306_16369
