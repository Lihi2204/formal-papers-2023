module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adolfo Ballester-Bolinches, Ramón Esteban-Romero, Maria Ferrara, Vicent Pérez-Calabuig, and
Marco Trombetti, "Central nilpotency of left skew braces and solutions of the Yang–Baxter
equation", arXiv:2310.07474, https://arxiv.org/abs/2310.07474 (Pacific J. Math. 335 (2025), 1,
https://doi.org/10.2140/pjm.2025.335.1). Original paper copyright (c) 2023-2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2310_07474.Defs
public import Mathlib.GroupTheory.Commutator.Basic

import Mathlib.Tactic.FinCases

/-!
# Unifying Universal Algebra Commutators of Ideals in Skew Left Braces

Formalization of Section 3 (`\label{sec:unif}`, lines 219–335) of arXiv:2310.07474, proving that
the Bourn–Facchini–Pompili ideal commutator $[I, J]^A$ coincides with the Bonatto–Jedlička
absorbing-polynomial commutator $\llbracket I, J \rrbracket^A$ (Theorem
`\ref{teo:commutador=ast}`, answering Problem `\ref{quest:commutadors}` (1) affirmatively).
Example `\ref{ExampleBonatto}` (`SmallBrace(16, 73)`, lines 339–372) is developed in
`Papers.arxiv_2310_07474.ExampleBonatto`.

## Main declarations

- `Papers.arxiv_2310_07474.BraceTerm`, `Papers.arxiv_2310_07474.BraceTerm.eval`,
  `Papers.arxiv_2310_07474.IsBracePoly`, `Papers.arxiv_2310_07474.IsAbsorbing`,
  `Papers.arxiv_2310_07474.isBracePoly_and_isAbsorbing_addComm`,
  `Papers.arxiv_2310_07474.isBracePoly_and_isAbsorbing_mulComm`,
  `Papers.arxiv_2310_07474.isBracePoly_and_isAbsorbing_mul_sub_add`,
  `Papers.arxiv_2310_07474.polyCommutator`.
- `Papers.arxiv_2310_07474.addCommElt`, `Papers.arxiv_2310_07474.addConjElt`,
  `Papers.arxiv_2310_07474.add_commutator_remark`,
  `Papers.arxiv_2310_07474.commLeftIdeal`, `Papers.arxiv_2310_07474.isLeftIdeal_commLeftIdeal`,
  `Papers.arxiv_2310_07474.coe_commLeftIdeal_eq_add`, `Papers.arxiv_2310_07474.commGenSet`.
- `Papers.arxiv_2310_07474.commLeftIdeal_isLeast_leftIdeal_containing_commGenSet`,
  `Papers.arxiv_2310_07474.idealCommutator_eq_closure_commGenSet`,
  `Papers.arxiv_2310_07474.idealCommutator_eq_closure_commLeftIdeal`,
  `Papers.arxiv_2310_07474.idealCommutator_toSubbrace_eq_commLeftIdeal_iff`,
  `Papers.arxiv_2310_07474.idealCommutator_eq_polyCommutator`.

## Source correspondence

- `main.tex` (arXiv:2310.07474, L219–335):
  `BraceTerm`, `IsBracePoly`, `IsAbsorbing`, `polyCommutator`, `add_commutator_remark`,
  `commLeftIdeal_isLeast_leftIdeal_containing_commGenSet`,
  `idealCommutator_eq_closure_commGenSet`, `idealCommutator_eq_closure_commLeftIdeal`,
  `idealCommutator_toSubbrace_eq_commLeftIdeal_iff`, `idealCommutator_eq_polyCommutator`.

## Formalization Notes

None in lines 219–335 (see `Papers.arxiv_2310_07474.ExampleBonatto` for lines 339–372).
-/

public section

open scoped Pointwise commutatorElement

namespace Papers.arxiv_2310_07474

open PaperLib SkewLeftBrace PaperLib.SkewLeftBrace

/-! ### 1. Brace Terms, Absorbing Polynomials, and the Polynomial Commutator -/

section BracePolynomials

/-- Syntax tree for an $n$-ary skew left brace term built from variables, the common identity
$0 = 1$, addition, additive negation, multiplication, and multiplicative inversion. -/
inductive BraceTerm (n : ℕ) : Type
  | var : Fin n → BraceTerm n
  | zero : BraceTerm n
  | add : BraceTerm n → BraceTerm n → BraceTerm n
  | neg : BraceTerm n → BraceTerm n
  | mul : BraceTerm n → BraceTerm n → BraceTerm n
  | inv : BraceTerm n → BraceTerm n

namespace BraceTerm

variable {n : ℕ} {A : Type*} [SkewLeftBrace A]

/-- Evaluate an $n$-ary brace term `t` in a skew left brace $A$ at variable assignment `v`. -/
def eval : BraceTerm n → (Fin n → A) → A
  | .var i, v => v i
  | .zero, _ => 0
  | .add t₁ t₂, v => t₁.eval v + t₂.eval v
  | .neg t, v => -(t.eval v)
  | .mul t₁ t₂, v => t₁.eval v * t₂.eval v
  | .inv t, v => (t.eval v)⁻¹

@[simp, grind =] theorem eval_var (i : Fin n) (v : Fin n → A) :
    (BraceTerm.var i).eval v = v i := by rfl
@[simp, grind =] theorem eval_zero (v : Fin n → A) :
    (BraceTerm.zero : BraceTerm n).eval v = 0 := by rfl
@[simp, grind =] theorem eval_add (t₁ t₂ : BraceTerm n) (v : Fin n → A) :
    (t₁.add t₂).eval v = t₁.eval v + t₂.eval v := by rfl
@[simp, grind =] theorem eval_neg (t : BraceTerm n) (v : Fin n → A) :
    t.neg.eval v = -(t.eval v) := by rfl
@[simp, grind =] theorem eval_mul (t₁ t₂ : BraceTerm n) (v : Fin n → A) :
    (t₁.mul t₂).eval v = t₁.eval v * t₂.eval v := by rfl
@[simp, grind =] theorem eval_inv (t : BraceTerm n) (v : Fin n → A) :
    t.inv.eval v = (t.eval v)⁻¹ := by rfl

/-- Every subbrace is closed under evaluating brace terms on tuples from the subbrace. -/
theorem eval_mem_subbrace {S : Subbrace A} (t : BraceTerm n) {v : Fin n → A}
    (hv : ∀ i : Fin n, v i ∈ S) : t.eval v ∈ S := by
  induction t with
  | var i => exact hv i
  | zero => exact S.zero_mem'
  | add _ _ ih₁ ih₂ => exact S.add_mem' ih₁ ih₂
  | neg _ ih => exact S.neg_mem' ih
  | mul _ _ ih₁ ih₂ => exact S.mul_mem' ih₁ ih₂
  | inv _ ih => exact S.inv_mem' ih

end BraceTerm

variable {A : Type*} [SkewLeftBrace A]

/-- A map $p : A^n \to A$ is an **$n$-polynomial** (`p ∈ Pol_n(A)`) if it is represented by some
$n$-ary brace term. -/
def IsBracePoly (n : ℕ) (p : (Fin n → A) → A) : Prop :=
  ∃ t : BraceTerm n, ∀ v : Fin n → A, p v = t.eval v

theorem isBracePoly_def (n : ℕ) (p : (Fin n → A) → A) :
    IsBracePoly n p = (∃ t : BraceTerm n, ∀ v : Fin n → A, p v = t.eval v) := by rfl

@[simp, grind =] theorem isBracePoly_iff {n : ℕ} {p : (Fin n → A) → A} :
    IsBracePoly n p ↔ ∃ t : BraceTerm n, ∀ v : Fin n → A, p v = t.eval v := Iff.rfl

/-- An $n$-ary map $p : A^n \to A$ is **absorbing** if replacing any single coordinate by $0$
yields $0$. -/
def IsAbsorbing {n : ℕ} (p : (Fin n → A) → A) : Prop :=
  ∀ (i : Fin n) (v : Fin n → A), p (Function.update v i 0) = 0

theorem isAbsorbing_def {n : ℕ} (p : (Fin n → A) → A) :
    IsAbsorbing p = (∀ (i : Fin n) (v : Fin n → A), p (Function.update v i 0) = 0) := by rfl

@[simp, grind =] theorem isAbsorbing_iff {n : ℕ} {p : (Fin n → A) → A} :
    IsAbsorbing p ↔ ∀ (i : Fin n) (v : Fin n → A), p (Function.update v i 0) = 0 := Iff.rfl

/-- Binary characterization of `IsAbsorbing`. -/
theorem isAbsorbing_fin2_iff {p : (Fin 2 → A) → A} :
    IsAbsorbing p ↔ (∀ b : A, p ![0, b] = 0) ∧ (∀ a : A, p ![a, 0] = 0) := by
  refine ⟨fun h ↦ ⟨fun b ↦ ?_, fun a ↦ ?_⟩, fun ⟨h0, h1⟩ i v ↦ ?_⟩
  · have h0 : Function.update ![0, b] 0 0 = ![0, b] := by ext k; fin_cases k <;> rfl
    simpa only [h0] using h 0 ![0, b]
  · have h1 : Function.update ![a, 0] 1 0 = ![a, 0] := by ext k; fin_cases k <;> rfl
    simpa only [h1] using h 1 ![a, 0]
  · fin_cases i <;> dsimp only
    · have hu : Function.update v 0 0 = ![0, v 1] := by ext k; fin_cases k <;> rfl
      exact (congrArg p hu).trans (h0 (v 1))
    · have hu : Function.update v 1 0 = ![v 0, 0] := by ext k; fin_cases k <;> rfl
      exact (congrArg p hu).trans (h1 (v 0))

/-- **Example `\ref{exampleabs}` (1)**: $(b_1, b_2) \mapsto b_1 + b_2 - b_1 - b_2$ is an
absorbing $2$-polynomial. -/
theorem isBracePoly_and_isAbsorbing_addComm :
    IsBracePoly (A := A) 2 (fun v ↦ v 0 + v 1 - v 0 - v 1) ∧
      IsAbsorbing (A := A) (fun v : Fin 2 → A ↦ v 0 + v 1 - v 0 - v 1) :=
  ⟨⟨((BraceTerm.var 0).add (.var 1)).add (.neg (.var 0)) |>.add (.neg (.var 1)),
      fun _ ↦ by simp [sub_eq_add_neg]⟩,
    isAbsorbing_fin2_iff.mpr ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩⟩

/-- **Example `\ref{exampleabs}` (2)**: $(b_1, b_2) \mapsto b_1 b_2 b_1^{-1} b_2^{-1} =
[b_1, b_2]_\cdot$ is an absorbing $2$-polynomial. -/
theorem isBracePoly_and_isAbsorbing_mulComm :
    IsBracePoly (A := A) 2 (fun v ↦ ⁅v 0, v 1⁆) ∧
      IsAbsorbing (A := A) (fun v : Fin 2 → A ↦ ⁅v 0, v 1⁆) :=
  ⟨⟨(((BraceTerm.var 0).mul (.var 1)).mul (.inv (.var 0))).mul (.inv (.var 1)),
      fun _ ↦ by simp [commutatorElement_def]⟩,
    isAbsorbing_fin2_iff.mpr ⟨fun _ ↦ by simp [commutatorElement_def, ← one_eq_zero],
      fun _ ↦ by simp [commutatorElement_def, ← one_eq_zero]⟩⟩

/-- **Example `\ref{exampleabs}` (3)**: $(b_1, b_2) \mapsto b_1 b_2 - (b_1 + b_2)$ is an absorbing
$2$-polynomial. -/
theorem isBracePoly_and_isAbsorbing_mul_sub_add :
    IsBracePoly (A := A) 2 (fun v ↦ v 0 * v 1 - (v 0 + v 1)) ∧
      IsAbsorbing (A := A) (fun v : Fin 2 → A ↦ v 0 * v 1 - (v 0 + v 1)) := by
  refine ⟨⟨((BraceTerm.var 0).mul (.var 1)).add (.neg ((BraceTerm.var 0).add (.var 1))),
      fun _ ↦ by simp [sub_eq_add_neg]⟩,
    isAbsorbing_fin2_iff.mpr ⟨fun b ↦ ?_, fun a ↦ ?_⟩⟩
  · change 0 * b - (0 + b) = 0; rw [← one_eq_zero, one_mul, one_eq_zero, zero_add, sub_self]
  · change a * 0 - (a + 0) = 0; rw [← one_eq_zero, mul_one, one_eq_zero, add_zero, sub_self]

/-- The **Bonatto–Jedlička absorbing-polynomial commutator** $\llbracket I, J \rrbracket^A$ of two
ideals $I, J$ of $A$. -/
def polyCommutator (I J : Ideal A) : Ideal A :=
  Ideal.closure {x : A | ∃ p : (Fin 2 → A) → A, IsBracePoly 2 p ∧ IsAbsorbing p ∧
    ∃ i ∈ I, ∃ j ∈ J, p ![i, j] = x}

theorem polyCommutator_def (I J : Ideal A) :
    polyCommutator I J = Ideal.closure {x : A | ∃ p : (Fin 2 → A) → A,
      IsBracePoly 2 p ∧ IsAbsorbing p ∧ ∃ i ∈ I, ∃ j ∈ J, p ![i, j] = x} := by rfl

@[simp, grind =] theorem polyCommutator_le_iff {I J K : Ideal A} :
    polyCommutator I J ≤ K ↔ ∀ p : (Fin 2 → A) → A, IsBracePoly 2 p → IsAbsorbing p →
      ∀ i ∈ I, ∀ j ∈ J, p ![i, j] ∈ K := by
  rw [polyCommutator_def, Ideal.closure_le]
  exact ⟨fun h p hp ha i hi j hj ↦ h ⟨p, hp, ha, i, hi, j, hj, rfl⟩,
    by rintro h _ ⟨p, hp, ha, i, hi, j, hj, rfl⟩; exact h p hp ha i hi j hj⟩

/-- Evaluating an absorbing $2$-polynomial on $i \in I, j \in J$ lands in `polyCommutator I J`. -/
theorem eval_mem_polyCommutator {I J : Ideal A} {p : (Fin 2 → A) → A}
    (hp : IsBracePoly 2 p) (habs : IsAbsorbing p) {i j : A} (hi : i ∈ I) (hj : j ∈ J) :
    p ![i, j] ∈ polyCommutator I J :=
  polyCommutator_le_iff.mp le_rfl p hp habs i hi j hj

end BracePolynomials

/-! ### 2. Commutator Identity (Remark `\ref{eq:commutadors}`) and $I \ast J + J \ast I +
[I, J]_+$ -/

section CommutatorLeftIdeal

/-- Additive commutator `[a, b]_+ = -a - b + a + b` (GAP/Robinson convention). -/
def addCommElt {G : Type*} [AddGroup G] (a b : G) : G := -a - b + a + b

@[simp, grind =] theorem addCommElt_def {G : Type*} [AddGroup G] (a b : G) :
    addCommElt a b = -a - b + a + b := by rfl

/-- Right-action additive conjugation `u^{v, +} = -v + u + v`. -/
def addConjElt {G : Type*} [AddGroup G] (u v : G) : G := -v + u + v

@[simp, grind =] theorem addConjElt_def {G : Type*} [AddGroup G] (u v : G) :
    addConjElt u v = -v + u + v := by rfl

/-- **Remark `\ref{eq:commutadors}`**: universal additive-group commutator rearrangement
identity. -/
theorem add_commutator_remark {G : Type*} [AddGroup G] (i j x y z : G) :
    i + x + j + y - i + z - j =
      addCommElt (-i) (-x) + x + addCommElt (-i) (-j) +
        addConjElt (addCommElt (-i) (-y)) (-j) +
        addCommElt (-j) (-y) + y + addCommElt (-j) (-z) + z := by
  simp only [addCommElt_def, addConjElt_def, neg_neg, sub_eq_add_neg, add_assoc,
    neg_add_cancel_left, neg_add_cancel, add_zero]

variable {A : Type*} [SkewLeftBrace A]

private lemma addCommElt_mem_addCommSubgroup {I J : Ideal A} {a b : A} (ha : a ∈ I) (hb : b ∈ J) :
    addCommElt a b ∈ addCommSubgroup (I : Set A) J := by
  simpa only [addCommElt_def, sub_eq_add_neg, neg_neg, add_assoc] using
    addComm_mem_addCommSubgroup (X := (I : Set A)) (Y := (J : Set A)) (neg_mem ha) (neg_mem hb)

/-- Equivariance of the star product: $\lambda_a(i \ast j) = (a i a^{-1}) \ast \lambda_a(j)$. -/
theorem lambdaFun_star_eq (a i j : A) :
    lambdaFun a (star i j) = star (a * i * a⁻¹) (lambdaFun a j) := by
  rw [star_eq_lambdaFun_sub, lambdaFun_sub, ← lambdaFun_mul, star_eq_lambdaFun_sub,
    ← lambdaFun_mul, mul_assoc, inv_mul_cancel, mul_one]

/-- For ideals $I, J$ of $A$, the star subgroup $I \ast J$ is $\lambda$-invariant. -/
theorem starSubgroup_isLambdaInvariant (I J : Ideal A) (a : A) {x : A}
    (hx : x ∈ starSubgroup (I : Set A) J) : lambdaFun a x ∈ starSubgroup (I : Set A) J :=
  (starSubgroup_le_iff.mpr fun i hi j hj ↦ by
    change lambdaFun a (star i j) ∈ starSubgroup (I : Set A) J; rw [lambdaFun_star_eq]
    exact star_mem_starSubgroup (I.mul_conj_mem hi a) (J.lambdaFun_mem a hj) :
    starSubgroup (I : Set A) J ≤
      (starSubgroup (I : Set A) J).comap (lambdaAddAut a).toAddMonoidHom) hx

/-- For ideals $I, J$ of $A$, $[I, J]_+$ is $\lambda$-invariant. -/
theorem addCommSubgroup_isLambdaInvariant (I J : Ideal A) (a : A) {x : A}
    (hx : x ∈ addCommSubgroup (I : Set A) J) : lambdaFun a x ∈ addCommSubgroup (I : Set A) J :=
  ((addCommSubgroup_coe_le_iff I.toAddSubgroup J.toAddSubgroup
      ((addCommSubgroup (I : Set A) J).comap
        (lambdaAddAut a).toAddMonoidHom)).mpr fun i hi j hj ↦ by
    change lambdaFun a (i + j - i - j) ∈ addCommSubgroup (I : Set A) J
    rw [lambdaFun_sub, lambdaFun_sub, lambdaFun_add]
    exact addComm_mem_addCommSubgroup (I.lambdaFun_mem a hi) (J.lambdaFun_mem a hj)) hx

/-- For ideals $I, J$ of $A$, $[I, J]_+$ is normal in $(A, +)$. -/
theorem addCommSubgroup_normal_of_ideals (I J : Ideal A) :
    (addCommSubgroup (I : Set A) J).Normal :=
  ⟨fun _ hn g ↦
    let φ : A →+ A := ⟨⟨fun x ↦ g + x + -g, by simp⟩, fun _ _ ↦ by simp [add_assoc]⟩
    ((addCommSubgroup_coe_le_iff I.toAddSubgroup J.toAddSubgroup
        ((addCommSubgroup (I : Set A) J).comap φ)).mpr fun i hi j hj ↦ by
      change φ (i + j - i - j) ∈ addCommSubgroup (I : Set A) J
      rw [map_sub, map_sub, map_add]
      exact addComm_mem_addCommSubgroup (I.add_conj_mem hi g) (J.add_conj_mem hj g)) hn⟩

/-- The additive subgroup $I \ast J + J \ast I + [I, J]_+$ is $\lambda$-invariant. -/
theorem commLeftIdeal_isLambdaInvariant (I J : Ideal A) (a : A) {x : A}
    (hx : x ∈ starSubgroup (I : Set A) J ⊔ starSubgroup (J : Set A) I ⊔
      addCommSubgroup (I : Set A) J) :
    lambdaFun a x ∈ starSubgroup (I : Set A) J ⊔ starSubgroup (J : Set A) I ⊔
      addCommSubgroup (I : Set A) J := by
  let L := starSubgroup (I : Set A) J ⊔ starSubgroup (J : Set A) I ⊔ addCommSubgroup (I : Set A) J
  exact (sup_le
    (sup_le (fun _ h ↦ AddSubgroup.mem_sup_left
        (AddSubgroup.mem_sup_left (starSubgroup_isLambdaInvariant I J a h)))
      (fun _ h ↦ AddSubgroup.mem_sup_left
        (AddSubgroup.mem_sup_right (starSubgroup_isLambdaInvariant J I a h))))
    (fun _ h ↦ AddSubgroup.mem_sup_right (addCommSubgroup_isLambdaInvariant I J a h)) :
    L ≤ L.comap (lambdaAddAut a).toAddMonoidHom) hx

/-- The left ideal $I \ast J + J \ast I + [I, J]_+$ (`commLeftIdeal I J : Subbrace A`). -/
def commLeftIdeal (I J : Ideal A) : Subbrace A :=
  Subbrace.ofLambdaInvariant
    (starSubgroup (I : Set A) J ⊔ starSubgroup (J : Set A) I ⊔ addCommSubgroup (I : Set A) J)
    (commLeftIdeal_isLambdaInvariant I J)

theorem commLeftIdeal_def (I J : Ideal A) :
    commLeftIdeal I J = Subbrace.ofLambdaInvariant
      (starSubgroup (I : Set A) J ⊔ starSubgroup (J : Set A) I ⊔ addCommSubgroup (I : Set A) J)
      (commLeftIdeal_isLambdaInvariant I J) := by rfl

@[simp, grind =] theorem toAddSubgroup_commLeftIdeal (I J : Ideal A) :
    (commLeftIdeal I J).toAddSubgroup =
      starSubgroup (I : Set A) J ⊔ starSubgroup (J : Set A) I ⊔
        addCommSubgroup (I : Set A) J := by rfl

@[simp, grind =] theorem mem_commLeftIdeal_iff {I J : Ideal A} {x : A} :
    x ∈ commLeftIdeal I J ↔ x ∈ starSubgroup (I : Set A) J ⊔ starSubgroup (J : Set A) I ⊔
      addCommSubgroup (I : Set A) J := Iff.rfl

/-- `commLeftIdeal I J` is a left ideal of $A$ (Bonatto–Jedlička Prop. 1.4). -/
theorem isLeftIdeal_commLeftIdeal (I J : Ideal A) : (commLeftIdeal I J).IsLeftIdeal :=
  Subbrace.isLeftIdeal_ofLambdaInvariant _ _

private lemma conj_mem_starSubgroup_of_mem_right {I J : Ideal A} {g x : A}
    (hg : g ∈ J) (hx : x ∈ starSubgroup (I : Set A) J) :
    g + x + -g ∈ starSubgroup (I : Set A) J := by
  let φ : A →+ A := ⟨⟨fun u ↦ g + u + -g, by simp⟩, fun _ _ ↦ by simp [add_assoc]⟩
  exact (starSubgroup_le_iff.mpr fun i hi j hj ↦ by
    change g + star i j + -g ∈ starSubgroup (I : Set A) J
    have heq : g + star i j + -g = -(star i g) + star i (g + j) := by
      rw [star_add i g j, sub_eq_add_neg, ← add_assoc, ← add_assoc, neg_add_cancel_left]
    exact heq ▸ add_mem (neg_mem (star_mem_starSubgroup hi hg))
      (star_mem_starSubgroup hi (J.add_mem' hg hj)) :
    starSubgroup (I : Set A) J ≤ (starSubgroup (I : Set A) J).comap φ) hx

private lemma coe_star_sup_star_eq_add (I J : Ideal A) :
    ((starSubgroup (I : Set A) J ⊔ starSubgroup (J : Set A) I : AddSubgroup A) : Set A) =
      (starSubgroup (I : Set A) J : Set A) + (starSubgroup (J : Set A) I : Set A) := by
  have hJI : starSubgroup (J : Set A) I ≤ J.toAddSubgroup :=
    starSubgroup_le_iff.mpr fun j hj i _ ↦ J.star_mem_right hj i
  let H : AddSubgroup A :=
    { carrier := (starSubgroup (I : Set A) J : Set A) + (starSubgroup (J : Set A) I : Set A)
      zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, zero_add 0⟩
      add_mem' := fun ⟨u₁, hu₁, v₁, hv₁, h₁⟩ ⟨u₂, hu₂, v₂, hv₂, h₂⟩ ↦
        ⟨u₁ + (v₁ + u₂ + -v₁), add_mem hu₁ (conj_mem_starSubgroup_of_mem_right (hJI hv₁) hu₂),
          v₁ + v₂, add_mem hv₁ hv₂, by subst h₁ h₂; simp [add_assoc]⟩
      neg_mem' := fun ⟨u, hu, v, hv, h⟩ ↦
        ⟨(-v) + (-u) + -(-v),
          conj_mem_starSubgroup_of_mem_right (J.neg_mem' (hJI hv)) (neg_mem hu),
          -v, neg_mem hv, by subst h; simp [neg_add_rev, add_assoc]⟩ }
  exact congrArg SetLike.coe (le_antisymm
    (sup_le (fun x hx ↦ ⟨x, hx, 0, zero_mem _, add_zero x⟩)
      (fun y hy ↦ ⟨0, zero_mem _, y, hy, zero_add y⟩))
    (by rintro _ ⟨u, hu, v, hv, rfl⟩
        exact add_mem (AddSubgroup.mem_sup_left hu) (AddSubgroup.mem_sup_right hv)) :
    starSubgroup (I : Set A) J ⊔ starSubgroup (J : Set A) I = H)

/-- The underlying set of `commLeftIdeal I J` equals $(I \ast J) + (J \ast I) + [I, J]_+$. -/
theorem coe_commLeftIdeal_eq_add (I J : Ideal A) :
    ((commLeftIdeal I J : Subbrace A) : Set A) =
      (starSubgroup (I : Set A) J : Set A) + (starSubgroup (J : Set A) I : Set A) +
        (addCommSubgroup (I : Set A) J : Set A) := by
  have : (addCommSubgroup (I : Set A) J).Normal := addCommSubgroup_normal_of_ideals I J
  change ((starSubgroup (I : Set A) J ⊔ starSubgroup (J : Set A) I ⊔
    addCommSubgroup (I : Set A) J : AddSubgroup A) : Set A) = _
  rw [AddSubgroup.add_normal, coe_star_sup_star_eq_add]

/-- The commutator generating set
$X_{I, J} = [I, J]_+ \cup [I, J]_\cdot \cup \{ij - (i + j) \mid i \in I,\, j \in J\}$. -/
def commGenSet (I J : Ideal A) : Set A :=
  (addCommSubgroup (I : Set A) J : Set A) ∪ ((⁅I.toSubgroup, J.toSubgroup⁆ : Subgroup A) : Set A) ∪
    {x : A | ∃ i ∈ I, ∃ j ∈ J, i * j - (i + j) = x}

theorem commGenSet_def (I J : Ideal A) :
    commGenSet I J = (addCommSubgroup (I : Set A) J : Set A) ∪
      ((⁅I.toSubgroup, J.toSubgroup⁆ : Subgroup A) : Set A) ∪
      {x : A | ∃ i ∈ I, ∃ j ∈ J, i * j - (i + j) = x} := by rfl

end CommutatorLeftIdeal

/-! ### 3. Theorem `\ref{teo:commutador=ast}`: Unifying Ideal Commutators -/

section MainTheorem

variable {A : Type*} [SkewLeftBrace A]

private lemma star_self_inv_add_inv (a : A) : star a a⁻¹ + a⁻¹ = -a := by
  rw [star_apply, mul_inv_cancel, one_eq_zero, add_zero, sub_add_cancel]

private lemma star_self_inv (a : A) : star a a⁻¹ = -a - a⁻¹ := by
  rw [star_apply, mul_inv_cancel, one_eq_zero, add_zero]

private lemma mul_comm_mem_commLeftIdeal {I J : Ideal A} {i j : A} (hi : i ∈ I) (hj : j ∈ J) :
    ⁅i, j⁆ ∈ commLeftIdeal I J := by
  let L := commLeftIdeal I J
  have hC_norm : (addCommSubgroup (I : Set A) J).Normal := addCommSubgroup_normal_of_ideals I J
  have hSI : ∀ {u v : A}, u ∈ I → v ∈ J → star u v ∈ L := fun hu hv ↦
    AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_left (star_mem_starSubgroup hu hv))
  have hSJ : ∀ {v u : A}, v ∈ J → u ∈ I → star v u ∈ L := fun hv hu ↦
    AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_right (star_mem_starSubgroup hv hu))
  have hAC : ∀ {u v : A}, u ∈ I → v ∈ J → addCommElt u v ∈ L := fun hu hv ↦
    AddSubgroup.mem_sup_right (addCommElt_mem_addCommSubgroup hu hv)
  have hAC' : ∀ {v u : A}, v ∈ J → u ∈ I → addCommElt v u ∈ L := fun hv hu ↦
    AddSubgroup.mem_sup_right
      (addCommSubgroup_symm (I : Set A) J ▸ addCommElt_mem_addCommSubgroup hv hu)
  have hi' : i⁻¹ ∈ I := I.inv_mem' hi; have hj' : j⁻¹ ∈ J := J.inv_mem' hj
  let x : A := star i j; let y : A := star i (star j i⁻¹) + star j i⁻¹
  let w : A := star i⁻¹ j⁻¹
  let z : A := star i (star j w) + star j w + star i w + w + star i (star j j⁻¹)
  have hyI : y ∈ I := I.add_mem' (I.star_mem_right hi _) (I.star_mem_left j hi')
  have hyJ : y ∈ J :=
    J.add_mem' (J.star_mem_left i (J.star_mem_right hj i⁻¹)) (J.star_mem_right hj _)
  have hwI : w ∈ I := I.star_mem_right hi' j⁻¹; have hwJ : w ∈ J := J.star_mem_left i⁻¹ hj'
  have hzI : z ∈ I :=
    I.add_mem' (I.add_mem' (I.add_mem' (I.add_mem' (I.star_mem_right hi _) (I.star_mem_left j hwI))
      (I.star_mem_right hi w)) hwI) (I.star_mem_right hi _)
  have hzL : z ∈ L :=
    L.add_mem' (L.add_mem' (L.add_mem' (L.add_mem' (hSI hi (J.star_mem_right hj w)) (hSJ hj hwI))
      (hSI hi hwJ)) (hSI hi' hj')) (hSI hi (J.star_mem_left j hj'))
  have hexp : ⁅i, j⁆ = (i + x + j + y - i + z - j) + (-j⁻¹ + star i j⁻¹ + j⁻¹) := by
    have h1 : ⁅i, j⁆ = i * j * i⁻¹ + star (i * j * i⁻¹) j⁻¹ + j⁻¹ := by
      rw [commutatorElement_def, mul_eq_add_star_add (i * j * i⁻¹) j⁻¹]
    have h2 : star (i * j * i⁻¹) j⁻¹ =
        z + star j j⁻¹ + star i j⁻¹ := by
      dsimp only [z, w]; rw [mul_star (i * j) i⁻¹ j⁻¹, mul_star i j (star i⁻¹ j⁻¹),
        mul_star i j j⁻¹]; simp only [add_assoc]
    have h3 : i * j * i⁻¹ = i + x + j + (y + star i i⁻¹) + i⁻¹ := by
      dsimp only [x, y]; rw [mul_eq_add_star_add (i * j) i⁻¹, mul_star i j i⁻¹,
        mul_eq_add_star_add i j]
    rw [h1, h2, h3]
    calc i + x + j + (y + star i i⁻¹) + i⁻¹ + (z + star j j⁻¹ + star i j⁻¹) + j⁻¹
        = i + x + j + y + (star i i⁻¹ + i⁻¹) + z + star j j⁻¹ + star i j⁻¹ + j⁻¹ := by
          simp only [add_assoc]
      _ = (i + x + j + y - i + z - j) + (-j⁻¹ + star i j⁻¹ + j⁻¹) := by
          rw [star_self_inv_add_inv i, star_self_inv j]; simp only [sub_eq_add_neg, add_assoc]
  rw [hexp, add_commutator_remark i j x y z]
  have hconj : addConjElt (addCommElt (-i) (-y)) (-j) ∈ L :=
    AddSubgroup.mem_sup_right ((by simp only [addConjElt_def, neg_neg] :
      addConjElt (addCommElt (-i) (-y)) (-j) = j + addCommElt (-i) (-y) + -j) ▸
      hC_norm.conj_mem _ (addCommElt_mem_addCommSubgroup (I.neg_mem' hi) (J.neg_mem' hyJ)) j)
  have hmain : addCommElt (-i) (-x) + x + addCommElt (-i) (-j) +
      addConjElt (addCommElt (-i) (-y)) (-j) + addCommElt (-j) (-y) + y +
      addCommElt (-j) (-z) + z ∈ L :=
    L.add_mem' (L.add_mem' (L.add_mem' (L.add_mem' (L.add_mem' (L.add_mem' (L.add_mem'
      (hAC (I.neg_mem' hi) (J.neg_mem' (J.star_mem_left i hj))) (hSI hi hj))
      (hAC (I.neg_mem' hi) (J.neg_mem' hj))) hconj)
      (hAC' (J.neg_mem' hj) (I.neg_mem' hyI)))
      (L.add_mem' (hSI hi (J.star_mem_right hj i⁻¹)) (hSJ hj hi')))
      (hAC' (J.neg_mem' hj) (I.neg_mem' hzI))) hzL
  have htail : -j⁻¹ + star i j⁻¹ + j⁻¹ = addCommElt j⁻¹ (-(star i j⁻¹)) + star i j⁻¹ := by
    simp only [addCommElt_def, sub_eq_add_neg, neg_neg, add_assoc, neg_add_cancel, add_zero]
  exact L.add_mem' hmain (htail ▸
    L.add_mem' (hAC' hj' (I.neg_mem' (I.star_mem_right hi j⁻¹))) (hSI hi hj'))

/-- Inclusion $X_{I, J} \subseteq I \ast J + J \ast I + [I, J]_+$ from Theorem
`\ref{teo:commutador=ast}` (1). -/
theorem commGenSet_subset_commLeftIdeal (I J : Ideal A) :
    commGenSet I J ⊆ commLeftIdeal I J := by
  rintro x ((hx | hx) | ⟨i, hi, j, hj, rfl⟩)
  · exact AddSubgroup.mem_sup_right hx
  · exact (Subgroup.commutator_le.mpr fun i hi j hj ↦ mul_comm_mem_commLeftIdeal hi hj :
      ⁅I.toSubgroup, J.toSubgroup⁆ ≤ (commLeftIdeal I J).toSubgroup) hx
  · have heq : i * j - (i + j) = (i + star i j - i - star i j) + star i j := by
      rw [mul_eq_add_star_add]; simp [sub_eq_add_neg, neg_add_rev, add_assoc]
    exact heq ▸ (commLeftIdeal I J).add_mem'
      (AddSubgroup.mem_sup_right (addComm_mem_addCommSubgroup hi (J.star_mem_left i hj)))
      (AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_left (star_mem_starSubgroup hi hj)))

/-- Minimality in Theorem `\ref{teo:commutador=ast}` (1): every left ideal containing $X_{I, J}$
contains $I \ast J + J \ast I + [I, J]_+$. -/
theorem commLeftIdeal_le_of_isLeftIdeal_of_commGenSet_subset {I J : Ideal A} {M : Subbrace A}
    (hM : M.IsLeftIdeal) (hXM : commGenSet I J ⊆ M) : commLeftIdeal I J ≤ M := by
  have hC_norm : (addCommSubgroup (I : Set A) J).Normal := addCommSubgroup_normal_of_ideals I J
  have hAC_M : addCommSubgroup (I : Set A) J ≤ M.toAddSubgroup := fun _ hx ↦ hXM (.inl (.inl hx))
  have hMC_M : ⁅I.toSubgroup, J.toSubgroup⁆ ≤ M.toSubgroup := fun _ hx ↦ hXM (.inl (.inr hx))
  have hIJ_M : starSubgroup (I : Set A) J ≤ M.toAddSubgroup :=
    starSubgroup_le_iff.mpr fun i hi j hj ↦ by
      have heq : star i j = -(i + star i j - i - star i j) + (i * j - (i + j)) := by
        rw [mul_eq_add_star_add]; simp [sub_eq_add_neg, neg_add_rev, add_assoc]
      exact heq ▸ M.add_mem'
        (M.neg_mem' (hAC_M (addComm_mem_addCommSubgroup hi (J.star_mem_left i hj))))
        (hXM (.inr ⟨i, hi, j, hj, rfl⟩))
  have hJI_M : starSubgroup (J : Set A) I ≤ M.toAddSubgroup :=
    starSubgroup_le_iff.mpr fun j hj i hi ↦ by
      have hji_eq : star j i = addCommElt (-(star j i)) (-j) + (j * i - i - j) := by
        rw [star_apply]; simp [addCommElt_def, sub_eq_add_neg, neg_add_rev, add_assoc]
      let c : A := ⁅j⁻¹, i⁻¹⁆
      have hc_mem : c ∈ ⁅I.toSubgroup, J.toSubgroup⁆ := by
        rw [Subgroup.commutator_comm]
        exact Subgroup.commutator_mem_commutator (J.inv_mem' hj) (I.inv_mem' hi)
      let x : A := lambdaFun (i * j) c
      have hxI : x ∈ I := I.lambdaFun_mem (i * j)
        (Subgroup.commutator_le_left I.toSubgroup J.toSubgroup hc_mem)
      have hxJ : x ∈ J := J.lambdaFun_mem (i * j)
        (Subgroup.commutator_le_right I.toSubgroup J.toSubgroup hc_mem)
      have hji_mul : j * i = i * j + x := by
        have hprod : j * i = (i * j) * c := by
          dsimp only [c]; rw [commutatorElement_def, inv_inv, inv_inv]; group
        rw [hprod, mul_eq_add_lambdaFun]
      have hsplit : j * i - i - j =
          (i * j - (i + j)) + addCommElt (-(i + j)) (-x) + x + addCommElt (-i) (-j) := by
        rw [hji_mul]; simp [addCommElt_def, sub_eq_add_neg, neg_add_rev, add_assoc]
      have hcx : addCommElt (-(i + j)) (-x) ∈ addCommSubgroup (I : Set A) J := by
        have hdecomp : addCommElt (-(i + j)) (-x) =
            (i + (j + x - j - x) + -i) + (i + x - i - x) := by
          simp [addCommElt_def, sub_eq_add_neg, neg_add_rev, add_assoc]
        have hjx : j + x - j - x ∈ addCommSubgroup (I : Set A) J :=
          addCommSubgroup_symm (I : Set A) J ▸ addComm_mem_addCommSubgroup hj hxI
        exact hdecomp ▸ (addCommSubgroup (I : Set A) J).add_mem (hC_norm.conj_mem _ hjx i)
          (addComm_mem_addCommSubgroup hi hxJ)
      exact hji_eq ▸ M.add_mem'
        (hAC_M (addCommElt_mem_addCommSubgroup (I.neg_mem' (I.star_mem_left j hi)) (J.neg_mem' hj)))
        (hsplit ▸ M.add_mem' (M.add_mem' (M.add_mem' (hXM (.inr ⟨i, hi, j, hj, rfl⟩)) (hAC_M hcx))
          (hM (i * j) c (hMC_M hc_mem)))
          (hAC_M (addCommElt_mem_addCommSubgroup (I.neg_mem' hi) (J.neg_mem' hj))))
  change (commLeftIdeal I J).toAddSubgroup ≤ M.toAddSubgroup
  rw [toAddSubgroup_commLeftIdeal]; exact sup_le (sup_le hIJ_M hJI_M) hAC_M

/-- **Theorem `\ref{teo:commutador=ast}` (1)**: $I \ast J + J \ast I + [I, J]_+$ is the least
left ideal of $A$ containing $X_{I, J}$. -/
theorem commLeftIdeal_isLeast_leftIdeal_containing_commGenSet (I J : Ideal A) :
    IsLeast {L : Subbrace A | L.IsLeftIdeal ∧ commGenSet I J ⊆ L} (commLeftIdeal I J) :=
  ⟨⟨isLeftIdeal_commLeftIdeal I J, commGenSet_subset_commLeftIdeal I J⟩,
    fun _ ⟨hL, hXL⟩ ↦ commLeftIdeal_le_of_isLeftIdeal_of_commGenSet_subset hL hXL⟩

/-- **Theorem `\ref{teo:commutador=ast}` (2a)**: $[I, J]^A = \langle X_{I, J} \rangle^A$. -/
theorem idealCommutator_eq_closure_commGenSet (I J : Ideal A) :
    idealCommutator I J = Ideal.closure (commGenSet I J) :=
  le_antisymm
    (by rw [idealCommutator_def, Ideal.closure_le]
        exact commLeftIdeal_le_of_isLeftIdeal_of_commGenSet_subset
          (Ideal.closure (commGenSet I J)).isIdeal_toSubbrace.1.1 Ideal.subset_closure)
    (Ideal.closure_le.mpr ((commGenSet_subset_commLeftIdeal I J).trans
      (by rw [idealCommutator_def]; exact Ideal.subset_closure)))

/-- **Theorem `\ref{teo:commutador=ast}` (2b)**:
$[I, J]^A = \langle I \ast J + J \ast I + [I, J]_+ \rangle^A$. -/
theorem idealCommutator_eq_closure_commLeftIdeal (I J : Ideal A) :
    idealCommutator I J = Ideal.closure (commLeftIdeal I J : Set A) := by rfl

/-- **Theorem `\ref{teo:commutador=ast}` (2c)**:
$[I, J]^A = I \ast J + J \ast I + [I, J]_+$ iff $I \ast J + J \ast I + [I, J]_+$ is an ideal. -/
theorem idealCommutator_toSubbrace_eq_commLeftIdeal_iff (I J : Ideal A) :
    (idealCommutator I J).toSubbrace = commLeftIdeal I J ↔ (commLeftIdeal I J).IsIdeal :=
  ⟨fun h ↦ h ▸ (idealCommutator I J).isIdeal_toSubbrace, fun h ↦ le_antisymm
    (by change idealCommutator I J ≤ Ideal.ofSubbrace (commLeftIdeal I J) h
        rw [idealCommutator_eq_closure_commLeftIdeal, Ideal.closure_le]; exact le_rfl)
    (by rw [idealCommutator_eq_closure_commLeftIdeal]; exact Ideal.subset_closure)⟩

private lemma quotient_comm_add_mul {I J : Ideal A}
    {a b : A ⧸ (idealCommutator I J).toAddSubgroup}
    (ha : a ∈ I.map (Ideal.Quotient.mk_surjective (idealCommutator I J)))
    (hb : b ∈ J.map (Ideal.Quotient.mk_surjective (idealCommutator I J))) :
    a + b = b + a ∧ a * b = a + b ∧ b * a = a + b := by
  obtain ⟨i, hi, rfl⟩ := ha; obtain ⟨j, hj, rfl⟩ := hb
  let q := Ideal.Quotient.mk (idealCommutator I J)
  have hadd : q i + q j = q j + q i := by
    have h0 : q (i + j - i - j) = 0 :=
      (Ideal.Quotient.mk_eq_zero_iff _).mpr (addComm_mem_idealCommutator hi hj)
    rwa [q.map_sub, q.map_sub, q.map_add, sub_eq_zero, sub_eq_iff_eq_add] at h0
  have hmul1 : q i * q j = q i + q j := by
    rw [mul_eq_add_star_add, ← q.map_star,
      (Ideal.Quotient.mk_eq_zero_iff _).mpr (star_mem_idealCommutator_left hi hj), add_zero]
  have hmul2 : q j * q i = q i + q j := by
    rw [mul_eq_add_star_add, ← q.map_star,
      (Ideal.Quotient.mk_eq_zero_iff _).mpr (star_mem_idealCommutator_right hi hj), add_zero, hadd]
  exact ⟨hadd, hmul1, hmul2⟩

private lemma quotient_eval_braceTerm_split {I J : Ideal A} (t : BraceTerm 2)
    {i j : A} (hi : i ∈ I) (hj : j ∈ J) :
    Ideal.Quotient.mk (idealCommutator I J) (t.eval ![i, j]) =
      Ideal.Quotient.mk (idealCommutator I J) (t.eval ![i, 0]) +
        Ideal.Quotient.mk (idealCommutator I J) (t.eval ![0, j]) := by
  let K := idealCommutator I J; let q := Ideal.Quotient.mk K
  let Ibar := I.map (Ideal.Quotient.mk_surjective K)
  let Jbar := J.map (Ideal.Quotient.mk_surjective K)
  have hI : ∀ s : BraceTerm 2, q (s.eval ![i, 0]) ∈ Ibar := fun s ↦
    ⟨s.eval ![i, 0], s.eval_mem_subbrace (S := I.toSubbrace)
      (fun k ↦ by fin_cases k; (· exact hi); exact I.zero_mem'), rfl⟩
  have hJ : ∀ s : BraceTerm 2, q (s.eval ![0, j]) ∈ Jbar := fun s ↦
    ⟨s.eval ![0, j], s.eval_mem_subbrace (S := J.toSubbrace)
      (fun k ↦ by fin_cases k; (· exact J.zero_mem'); exact hj), rfl⟩
  induction t with
  | var k =>
    fin_cases k
    · change q i = q i + q 0; rw [q.map_zero, add_zero]
    · change q j = q 0 + q j; rw [q.map_zero, zero_add]
  | zero => change q 0 = q 0 + q 0; rw [q.map_zero, add_zero]
  | add t₁ t₂ ih₁ ih₂ =>
    change q (t₁.eval ![i, j] + t₂.eval ![i, j]) =
      q (t₁.eval ![i, 0] + t₂.eval ![i, 0]) + q (t₁.eval ![0, j] + t₂.eval ![0, j])
    rw [q.map_add, q.map_add, q.map_add, ih₁, ih₂]
    set a₁ := q (t₁.eval ![i, 0]); set b₁ := q (t₁.eval ![0, j])
    set a₂ := q (t₂.eval ![i, 0]); set b₂ := q (t₂.eval ![0, j])
    calc a₁ + b₁ + (a₂ + b₂) = a₁ + (b₁ + a₂) + b₂ := by simp only [add_assoc]
      _ = a₁ + (a₂ + b₁) + b₂ := by rw [← (quotient_comm_add_mul (hI t₂) (hJ t₁)).1]
      _ = a₁ + a₂ + (b₁ + b₂) := by simp only [add_assoc]
  | neg t ih =>
    change q (-(t.eval ![i, j])) = q (-(t.eval ![i, 0])) + q (-(t.eval ![0, j]))
    rw [q.map_neg, q.map_neg, q.map_neg, ih, neg_add_rev]
    exact (quotient_comm_add_mul (Ibar.neg_mem' (hI t)) (Jbar.neg_mem' (hJ t))).1.symm
  | mul t₁ t₂ ih₁ ih₂ =>
    change q (t₁.eval ![i, j] * t₂.eval ![i, j]) =
      q (t₁.eval ![i, 0] * t₂.eval ![i, 0]) + q (t₁.eval ![0, j] * t₂.eval ![0, j])
    rw [q.map_mul, q.map_mul, q.map_mul, ih₁, ih₂]
    set a₁ := q (t₁.eval ![i, 0]); set b₁ := q (t₁.eval ![0, j])
    set a₂ := q (t₂.eval ![i, 0]); set b₂ := q (t₂.eval ![0, j])
    have hmid := quotient_comm_add_mul (hI t₂) (hJ t₁)
    rw [← (quotient_comm_add_mul (hI t₁) (hJ t₁)).2.1,
      ← (quotient_comm_add_mul (hI t₂) (hJ t₂)).2.1,
      ← (quotient_comm_add_mul (Ibar.mul_mem' (hI t₁) (hI t₂)) (Jbar.mul_mem' (hJ t₁) (hJ t₂))).2.1]
    calc a₁ * b₁ * (a₂ * b₂) = a₁ * (b₁ * a₂) * b₂ := by simp only [mul_assoc]
      _ = a₁ * (a₂ * b₁) * b₂ := by rw [hmid.2.2, ← hmid.2.1]
      _ = a₁ * a₂ * (b₁ * b₂) := by simp only [mul_assoc]
  | inv t ih =>
    change q (t.eval ![i, j])⁻¹ = q (t.eval ![i, 0])⁻¹ + q (t.eval ![0, j])⁻¹
    rw [q.map_inv, q.map_inv, q.map_inv, ih, ← (quotient_comm_add_mul (hI t) (hJ t)).2.1,
      mul_inv_rev, (quotient_comm_add_mul (Ibar.inv_mem' (hI t)) (Jbar.inv_mem' (hJ t))).2.2]

/-- **Theorem `\ref{teo:commutador=ast}` (3)**: the ideal commutator $[I, J]^A$ coincides with
the absorbing-polynomial commutator $\llbracket I, J \rrbracket^A$, answering Problem
`\ref{quest:commutadors}` (1) affirmatively. -/
theorem idealCommutator_eq_polyCommutator (I J : Ideal A) :
    idealCommutator I J = polyCommutator I J := by
  refine le_antisymm ?_ ?_
  · rw [idealCommutator_eq_closure_commGenSet, Ideal.closure_le]
    rintro x ((hx | hx) | ⟨i, hi, j, hj, rfl⟩)
    · exact (addCommSubgroup_coe_le_iff I.toAddSubgroup J.toAddSubgroup
        (polyCommutator I J).toAddSubgroup |>.mpr fun i hi j hj ↦
          eval_mem_polyCommutator isBracePoly_and_isAbsorbing_addComm.1
            isBracePoly_and_isAbsorbing_addComm.2 hi hj) hx
    · exact (Subgroup.commutator_le.mpr fun i hi j hj ↦
        eval_mem_polyCommutator isBracePoly_and_isAbsorbing_mulComm.1
          isBracePoly_and_isAbsorbing_mulComm.2 hi hj :
        ⁅I.toSubgroup, J.toSubgroup⁆ ≤ (polyCommutator I J).toSubgroup) hx
    · exact eval_mem_polyCommutator isBracePoly_and_isAbsorbing_mul_sub_add.1
        isBracePoly_and_isAbsorbing_mul_sub_add.2 hi hj
  · rw [polyCommutator_le_iff]
    rintro p ⟨t, ht⟩ habs i hi j hj
    rw [← Ideal.Quotient.mk_eq_zero_iff, ht ![i, j], quotient_eval_braceTerm_split t hi hj]
    have h0 : t.eval ![i, 0] = 0 := by rw [← ht ![i, 0]]; exact (isAbsorbing_fin2_iff.mp habs).2 i
    have h1 : t.eval ![0, j] = 0 := by rw [← ht ![0, j]]; exact (isAbsorbing_fin2_iff.mp habs).1 j
    rw [h0, h1, (Ideal.Quotient.mk _).map_zero, add_zero]

end MainTheorem

end Papers.arxiv_2310_07474
