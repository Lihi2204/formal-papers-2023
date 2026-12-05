module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Kronqvist, Boda Li, Jan Rolfes, "A
   mixed-integer approximation of robust optimization problems with mixed-integer adjustments",
   arXiv:2302.13962, https://arxiv.org/abs/2302.13962v1, DOI:
   https://doi.org/10.1007/s11081-023-09843-7. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13962.PowerSystemsModel

/-!
# Concrete Power-System Constraint Matrices (Section 3)

Section 3 (`powersystems_theory.tex`) concrete matrix instantiation
$A', a_{DG}, b = B_x x + b_0, c$, matrix-to-schedule embeddings `powerY'OfIntraDay` /
`intraDayOfPowerY'`, and exact row-wise `mulVec` evaluation.

## Main declarations

- `PowerContVar`, `PowerBinVar`, `PowerY'`, `PowerRow`, `powerProjμch`, `powerProjμdch`,
  `powerProjμch_apply`, `powerProjμdch_apply`, `sum_powerContVar`, `sum_powerY'`,
  `sum_powerRow`
- `powerA'`, `poweraDG`, `powerb`, `powerBx`, `powerb0`, `powerb_eq_add_mulVec`, `powerc`,
  `powerY'OfIntraDay`, `intraDayOfPowerY'`, `powerc_dotProduct_eq`
-/

public section

namespace Papers.arxiv_2302_13962

open Matrix LinearProgramming Optimization

section Indices
open Sum (inl inr)
variable {B L N_G N_DG N_S : Type*} {nT : ℕ}

/-- Continuous third-level decision variable indices on discrete time horizon `Fin nT`. -/
inductive PowerContVar (N_G N_DG N_S L B : Type*) (nT : ℕ) : Type _
  | pgReg (g : N_G) (t : Fin nT) | pgPlus (g : N_G) (t : Fin nT) | pgMinus (g : N_G) (t : Fin nT)
  | pdgPlus (i : N_DG) (t : Fin nT) | pdgMinus (i : N_DG) (t : Fin nT) | deltaPsl (t : Fin nT)
  | pch (s : N_S) (t : Fin nT) | pdch (s : N_S) (t : Fin nT) | pBranch (e : L) (t : Fin nT)
  | theta (b : B) (t : Fin nT) | soc (s : N_S) (t : Fin nT) deriving DecidableEq

/-- Equivalence between `PowerContVar` and a nested sum of product types. -/
def powerContVarEquiv (N_G N_DG N_S L B : Type*) (nT : ℕ) :
    PowerContVar N_G N_DG N_S L B nT ≃
      (((N_G × Fin nT) ⊕ (N_G × Fin nT) ⊕ (N_G × Fin nT)) ⊕
        ((N_DG × Fin nT) ⊕ (N_DG × Fin nT) ⊕ Fin nT)) ⊕
      (((N_S × Fin nT) ⊕ (N_S × Fin nT)) ⊕ ((L × Fin nT) ⊕ (B × Fin nT) ⊕ (N_S × Fin nT))) where
  toFun
    | .pgReg g t => inl (inl (inl (g, t))) | .pgPlus g t => inl (inl (inr (inl (g, t))))
    | .pgMinus g t => inl (inl (inr (inr (g, t)))) | .pdgPlus i t => inl (inr (inl (i, t)))
    | .pdgMinus i t => inl (inr (inr (inl (i, t)))) | .deltaPsl t => inl (inr (inr (inr t)))
    | .pch s t => inr (inl (inl (s, t))) | .pdch s t => inr (inl (inr (s, t)))
    | .pBranch e t => inr (inr (inl (e, t))) | .theta b t => inr (inr (inr (inl (b, t))))
    | .soc s t => inr (inr (inr (inr (s, t))))
  invFun
    | inl (inl (inl (g, t))) => .pgReg g t | inl (inl (inr (inl (g, t)))) => .pgPlus g t
    | inl (inl (inr (inr (g, t)))) => .pgMinus g t | inl (inr (inl (i, t))) => .pdgPlus i t
    | inl (inr (inr (inl (i, t)))) => .pdgMinus i t | inl (inr (inr (inr t))) => .deltaPsl t
    | inr (inl (inl (s, t))) => .pch s t | inr (inl (inr (s, t))) => .pdch s t
    | inr (inr (inl (e, t))) => .pBranch e t | inr (inr (inr (inl (b, t)))) => .theta b t
    | inr (inr (inr (inr (s, t)))) => .soc s t
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ((_ | _ | _) | (_ | _ | _)) | ((_ | _) | (_ | _ | _)) <;> rfl

instance instFintypePowerContVar [Fintype N_G] [Fintype N_DG] [Fintype N_S] [Fintype L]
    [Fintype B] : Fintype (PowerContVar N_G N_DG N_S L B nT) :=
  Fintype.ofEquiv _ (powerContVarEquiv N_G N_DG N_S L B nT).symm

/-- Decompose a sum over `PowerContVar` into the 11 component sums. -/
theorem sum_powerContVar {M : Type*} [AddCommMonoid M] [Fintype N_G] [Fintype N_DG] [Fintype N_S]
    [Fintype L] [Fintype B] (f : PowerContVar N_G N_DG N_S L B nT → M) :
    ∑ v : PowerContVar N_G N_DG N_S L B nT, f v =
      (∑ g, ∑ t, f (.pgReg g t)) + (∑ g, ∑ t, f (.pgPlus g t)) + (∑ g, ∑ t, f (.pgMinus g t)) +
      (∑ i, ∑ t, f (.pdgPlus i t)) + (∑ i, ∑ t, f (.pdgMinus i t)) + (∑ t, f (.deltaPsl t)) +
      (∑ s, ∑ t, f (.pch s t)) + (∑ s, ∑ t, f (.pdch s t)) + (∑ e, ∑ t, f (.pBranch e t)) +
      (∑ b, ∑ t, f (.theta b t)) + (∑ s, ∑ t, f (.soc s t)) := by
  rw [← (powerContVarEquiv N_G N_DG N_S L B nT).symm.sum_comp f]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, powerContVarEquiv, Equiv.coe_fn_symm_mk,
    add_assoc]

/-- Binary switching variable indices $(\mu_{ch}, \mu_{dch})$ for storage units. -/
abbrev PowerBinVar (N_S : Type*) (nT : ℕ) := (N_S × Fin nT) ⊕ (N_S × Fin nT)

/-- Combined column index type $Y'$ of `A'` in (16)–(17). -/
abbrev PowerY' (N_G N_DG N_S L B : Type*) (nT : ℕ) :=
  PowerContVar N_G N_DG N_S L B nT ⊕ PowerBinVar N_S nT

/-- Projection embedding $\mu_{ch}$ into `PowerY'`. -/
@[expose] def powerProjμch {N_G N_DG N_S L B : Type*} {nT : ℕ} :
    N_S × Fin nT → PowerY' N_G N_DG N_S L B nT := inr ∘ inl

/-- Projection embedding $\mu_{dch}$ into `PowerY'`. -/
@[expose] def powerProjμdch {N_G N_DG N_S L B : Type*} {nT : ℕ} :
    N_S × Fin nT → PowerY' N_G N_DG N_S L B nT := inr ∘ inr

lemma powerProjμch_apply {N_G N_DG N_S L B : Type*} {nT : ℕ} (st : N_S × Fin nT) :
    (powerProjμch (N_G := N_G) (N_DG := N_DG) (L := L) (B := B) (nT := nT) st) =
      inr (inl st) := rfl

lemma powerProjμdch_apply {N_G N_DG N_S L B : Type*} {nT : ℕ} (st : N_S × Fin nT) :
    (powerProjμdch (N_G := N_G) (N_DG := N_DG) (L := L) (B := B) (nT := nT) st) =
      inr (inr st) := rfl

/-- Decompose a sum over `PowerY'` into its 13 component sums. -/
theorem sum_powerY' {M : Type*} [AddCommMonoid M] [Fintype N_G] [Fintype N_DG] [Fintype N_S]
    [Fintype L] [Fintype B] (f : PowerY' N_G N_DG N_S L B nT → M) :
    ∑ col : PowerY' N_G N_DG N_S L B nT, f col =
      (∑ g, ∑ t, f (inl (.pgReg g t))) + (∑ g, ∑ t, f (inl (.pgPlus g t))) +
      (∑ g, ∑ t, f (inl (.pgMinus g t))) + (∑ i, ∑ t, f (inl (.pdgPlus i t))) +
      (∑ i, ∑ t, f (inl (.pdgMinus i t))) + (∑ t, f (inl (.deltaPsl t))) +
      (∑ s, ∑ t, f (inl (.pch s t))) + (∑ s, ∑ t, f (inl (.pdch s t))) +
      (∑ e, ∑ t, f (inl (.pBranch e t))) + (∑ b, ∑ t, f (inl (.theta b t))) +
      (∑ s, ∑ t, f (inl (.soc s t))) + (∑ s, ∑ t, f (inr (inl (s, t)))) +
      (∑ s, ∑ t, f (inr (inr (s, t)))) := by
  rw [Fintype.sum_sum_type, sum_powerContVar, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_prod_type]; simp only [add_assoc]

/-- Inequality row index type for constraints (11a)–(15g). -/
inductive PowerRow (B L N_G N_DG N_S : Type*) (nT : ℕ) : Type _
  | eq11a (pos : Bool) (g : N_G) (t : Fin nT) | bnd11b (upper : Bool) (g : N_G) (t : Fin nT)
  | eq11c (pos : Bool) (i : N_DG) (t : Fin nT) | lb11d (i : N_DG) (t : Fin nT)
  | eq11e (pos : Bool) (t : Fin nT) | bnd12a (upper : Bool) (g : N_G) (t : Fin nT)
  | bnd12b (upper : Bool) (g : N_G) (t : Fin nT) | lb12c (i : N_DG) (t : Fin nT)
  | ub12d (i : N_DG) (t : Fin nT) | eq13ab (pos : Bool) (k : B) (t : Fin nT)
  | eq13c (pos : Bool) (e : L) (t : Fin nT) | bnd14a (upper : Bool) (e : L) (t : Fin nT)
  | bnd15a (upper : Bool) (s : N_S) (t : Fin nT) | eq15b (pos : Bool) (s : N_S) (t : Fin nT)
  | nonneg15c (ch : Bool) (s : N_S) (t : Fin nT)
  | unit15d (upper : Bool) (ch : Bool) (s : N_S) (t : Fin nT)
  | bnd15e (upper : Bool) (s : N_S) (t : Fin nT) | bnd15f (upper : Bool) (s : N_S) (t : Fin nT)
  | ub15g (s : N_S) (t : Fin nT) deriving DecidableEq

/-- Equivalence between `PowerRow` and a nested sum of product types. -/
def powerRowEquiv (B L N_G N_DG N_S : Type*) (nT : ℕ) :
    PowerRow B L N_G N_DG N_S nT ≃
      (((Bool × N_G × Fin nT) ⊕ (Bool × N_G × Fin nT) ⊕ (Bool × N_DG × Fin nT) ⊕
        (N_DG × Fin nT) ⊕ (Bool × Fin nT)) ⊕ ((Bool × N_G × Fin nT) ⊕ (Bool × N_G × Fin nT) ⊕
        (N_DG × Fin nT) ⊕ (N_DG × Fin nT) ⊕ (Bool × B × Fin nT))) ⊕
      (((Bool × L × Fin nT) ⊕ (Bool × L × Fin nT) ⊕ (Bool × N_S × Fin nT) ⊕
        (Bool × N_S × Fin nT) ⊕ (Bool × N_S × Fin nT)) ⊕ ((Bool × Bool × N_S × Fin nT) ⊕
        (Bool × N_S × Fin nT) ⊕ (Bool × N_S × Fin nT) ⊕ (N_S × Fin nT))) where
  toFun
    | .eq11a p g t => inl (inl (inl (p, g, t))) | .bnd11b u g t => inl (inl (inr (inl (u, g, t))))
    | .eq11c p i t => inl (inl (inr (inr (inl (p, i, t)))))
    | .lb11d i t => inl (inl (inr (inr (inr (inl (i, t))))))
    | .eq11e p t => inl (inl (inr (inr (inr (inr (p, t))))))
    | .bnd12a u g t => inl (inr (inl (u, g, t))) | .bnd12b u g t => inl (inr (inr (inl (u, g, t))))
    | .lb12c i t => inl (inr (inr (inr (inl (i, t)))))
    | .ub12d i t => inl (inr (inr (inr (inr (inl (i, t))))))
    | .eq13ab p k t => inl (inr (inr (inr (inr (inr (p, k, t))))))
    | .eq13c p e t => inr (inl (inl (p, e, t))) | .bnd14a u e t => inr (inl (inr (inl (u, e, t))))
    | .bnd15a u s t => inr (inl (inr (inr (inl (u, s, t)))))
    | .eq15b p s t => inr (inl (inr (inr (inr (inl (p, s, t))))))
    | .nonneg15c c s t => inr (inl (inr (inr (inr (inr (c, s, t))))))
    | .unit15d u c s t => inr (inr (inl (u, c, s, t)))
    | .bnd15e u s t => inr (inr (inr (inl (u, s, t))))
    | .bnd15f u s t => inr (inr (inr (inr (inl (u, s, t)))))
    | .ub15g s t => inr (inr (inr (inr (inr (s, t)))))
  invFun
    | inl (inl (inl (p, g, t))) => .eq11a p g t | inl (inl (inr (inl (u, g, t)))) => .bnd11b u g t
    | inl (inl (inr (inr (inl (p, i, t))))) => .eq11c p i t
    | inl (inl (inr (inr (inr (inl (i, t)))))) => .lb11d i t
    | inl (inl (inr (inr (inr (inr (p, t)))))) => .eq11e p t
    | inl (inr (inl (u, g, t))) => .bnd12a u g t | inl (inr (inr (inl (u, g, t)))) => .bnd12b u g t
    | inl (inr (inr (inr (inl (i, t))))) => .lb12c i t
    | inl (inr (inr (inr (inr (inl (i, t)))))) => .ub12d i t
    | inl (inr (inr (inr (inr (inr (p, k, t)))))) => .eq13ab p k t
    | inr (inl (inl (p, e, t))) => .eq13c p e t | inr (inl (inr (inl (u, e, t)))) => .bnd14a u e t
    | inr (inl (inr (inr (inl (u, s, t))))) => .bnd15a u s t
    | inr (inl (inr (inr (inr (inl (p, s, t)))))) => .eq15b p s t
    | inr (inl (inr (inr (inr (inr (c, s, t)))))) => .nonneg15c c s t
    | inr (inr (inl (u, c, s, t))) => .unit15d u c s t
    | inr (inr (inr (inl (u, s, t)))) => .bnd15e u s t
    | inr (inr (inr (inr (inl (u, s, t))))) => .bnd15f u s t
    | inr (inr (inr (inr (inr (s, t))))) => .ub15g s t
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (((_|_|_|_|_)|(_|_|_|_|_))|((_|_|_|_|_)|(_|_|_|_))) <;> rfl

instance instFintypePowerRow [Fintype B] [Fintype L] [Fintype N_G] [Fintype N_DG] [Fintype N_S] :
    Fintype (PowerRow B L N_G N_DG N_S nT) :=
  Fintype.ofEquiv _ (powerRowEquiv B L N_G N_DG N_S nT).symm

/-- Decompose a sum over `PowerRow` into the 19 row-family sums. -/
theorem sum_powerRow {M : Type*} [AddCommMonoid M] [Fintype B] [Fintype L] [Fintype N_G]
    [Fintype N_DG] [Fintype N_S] (f : PowerRow B L N_G N_DG N_S nT → M) :
    ∑ r : PowerRow B L N_G N_DG N_S nT, f r =
      (∑ p, ∑ g, ∑ t, f (.eq11a p g t)) + (∑ u, ∑ g, ∑ t, f (.bnd11b u g t)) +
      (∑ p, ∑ i, ∑ t, f (.eq11c p i t)) + (∑ i, ∑ t, f (.lb11d i t)) +
      (∑ p, ∑ t, f (.eq11e p t)) + (∑ u, ∑ g, ∑ t, f (.bnd12a u g t)) +
      (∑ u, ∑ g, ∑ t, f (.bnd12b u g t)) + (∑ i, ∑ t, f (.lb12c i t)) +
      (∑ i, ∑ t, f (.ub12d i t)) + (∑ p, ∑ k, ∑ t, f (.eq13ab p k t)) +
      (∑ p, ∑ e, ∑ t, f (.eq13c p e t)) + (∑ u, ∑ e, ∑ t, f (.bnd14a u e t)) +
      (∑ u, ∑ s, ∑ t, f (.bnd15a u s t)) + (∑ p, ∑ s, ∑ t, f (.eq15b p s t)) +
      (∑ c, ∑ s, ∑ t, f (.nonneg15c c s t)) + (∑ u, ∑ c, ∑ s, ∑ t, f (.unit15d u c s t)) +
      (∑ u, ∑ s, ∑ t, f (.bnd15e u s t)) + (∑ u, ∑ s, ∑ t, f (.bnd15f u s t)) +
      (∑ s, ∑ t, f (.ub15g s t)) := by
  rw [← (powerRowEquiv B L N_G N_DG N_S nT).symm.sum_comp f]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, powerRowEquiv, Equiv.coe_fn_symm_mk,
    add_assoc]

end Indices

section ConcreteMatrices
open Sum (inl inr)
variable {B L N_G N_DG N_S : Type*} {nT : ℕ}

private lemma sum_ite_eq_mul {α : Type*} [Fintype α] [DecidableEq α] (a : α) (c : ℝ)
    (v : α → ℝ) : (∑ x : α, (if x = a then c else 0) * v x) = c * v a := by
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma sum_ite_and_mul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (a : α) (b : β) (c : ℝ) (v : α → β → ℝ) :
    (∑ x : α, ∑ y : β, (if x = a ∧ y = b then c else 0) * v x y) = c * v a b := by
  rw [Finset.sum_eq_single a (fun _ _ h ↦ by simp [h]) (fun h ↦ absurd (Finset.mem_univ a) h)]
  simp only [true_and, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Concrete matrix $A'$ encoding constraints (11a)–(15g) except $P_{DG}$ columns. -/
@[expose] noncomputable def powerA' [DecidableEq B] [DecidableEq L] [DecidableEq N_G]
    [DecidableEq N_DG] [DecidableEq N_S] (rootBus : B) (genBus : N_G → B) (storageBus : N_S → B)
    (src dst : L → B) (reactance : L → ℝ) (E : N_S → ℝ) (ΔT : ℝ)
    (PchMin PchMax PdchMin PdchMax : N_S → Fin nT → ℝ) :
    Matrix (PowerRow B L N_G N_DG N_S nT) (PowerY' N_G N_DG N_S L B nT) ℝ :=
  Matrix.of fun r col ↦
    let sgn (p : Bool) : ℝ := if p then 1 else -1; let usgn (u : Bool) : ℝ := if u then -1 else 1
    match r with
    | .eq11a p g t =>
      match col with
      | inl (.pgReg g' t') => if g' = g ∧ t' = t then sgn p else 0
      | inl (.pgPlus g' t') | inl (.pgMinus g' t') => if g' = g ∧ t' = t then -sgn p else 0
      | _ => 0
    | .bnd11b u g t =>
      match col with
      | inl (.pgReg g' t') => if g' = g ∧ t' = t then usgn u else 0
      | _ => 0
    | .eq11c p i t =>
      match col with
      | inl (.pdgPlus i' t') | inl (.pdgMinus i' t') => if i' = i ∧ t' = t then -sgn p else 0
      | _ => 0
    | .lb11d _ _ => 0
    | .eq11e p t =>
      match col with
      | inl (.deltaPsl t') | inl (.pgPlus _ t') | inl (.pgMinus _ t') | inl (.pdgPlus _ t')
      | inl (.pdgMinus _ t') | inl (.pdch _ t') => if t' = t then sgn p else 0
      | inl (.pch _ t') => if t' = t then -(sgn p) else 0
      | _ => 0
    | .bnd12a u g t =>
      match col with
      | inl (.pgPlus g' t') => if g' = g ∧ t' = t then usgn u else 0
      | _ => 0
    | .bnd12b u g t =>
      match col with
      | inl (.pgMinus g' t') => if g' = g ∧ t' = t then usgn u else 0
      | _ => 0
    | .lb12c i t =>
      match col with
      | inl (.pdgPlus i' t') => if i' = i ∧ t' = t then 1 else 0
      | _ => 0
    | .ub12d i t =>
      match col with
      | inl (.pdgMinus i' t') => if i' = i ∧ t' = t then -1 else 0
      | _ => 0
    | .eq13ab p k t =>
      match col with
      | inl (.pgReg g t') => if t' = t then (if genBus g = k then sgn p else 0) else 0
      | inl (.pch s t') => if t' = t then (if storageBus s = k then -(sgn p) else 0) else 0
      | inl (.pdch s t') => if t' = t then (if storageBus s = k then sgn p else 0) else 0
      | inl (.deltaPsl t') => if t' = t then (if k = rootBus then sgn p else 0) else 0
      | inl (.pBranch e t') => if t' = t then
          sgn p * (-(if src e = k then 1 else 0) + (if dst e = k then 1 else 0)) else 0
      | _ => 0
    | .eq13c p e t =>
      match col with
      | inl (.pBranch e' t') => if e' = e ∧ t' = t then sgn p else 0
      | inl (.theta b t') => if t' = t then sgn p * (-(1 / reactance e) *
          (if src e = b then 1 else 0) + (1 / reactance e) * (if dst e = b then 1 else 0)) else 0
      | _ => 0
    | .bnd14a u e t =>
      match col with
      | inl (.pBranch e' t') => if e' = e ∧ t' = t then usgn u else 0
      | _ => 0
    | .bnd15a u s t =>
      match col with
      | inl (.soc s' t') => if s' = s ∧ t' = t then usgn u else 0
      | _ => 0
    | .eq15b p s t =>
      match col with
      | inl (.soc s' t') => if s' = s then sgn p * ((if t' = t then 1 else 0) - (if 0 < t.val then
          (if t' = ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ then 1 else 0) else 0))
          else 0
      | inl (.pch s' t') => if s' = s ∧ t' = t then -(sgn p) * (ΔT / E s) else 0
      | inl (.pdch s' t') => if s' = s ∧ t' = t then sgn p * (ΔT / E s) else 0
      | _ => 0
    | .nonneg15c ch s t =>
      if ch then (match col with | inl (.pch s' t') => if s' = s ∧ t' = t then 1 else 0 | _ => 0)
      else (match col with | inl (.pdch s' t') => if s' = s ∧ t' = t then 1 else 0 | _ => 0)
    | .unit15d u ch s t =>
      if ch then (match col with
        | inr (inl (s', t')) => if s' = s ∧ t' = t then usgn u else 0
        | _ => 0)
      else (match col with
        | inr (inr (s', t')) => if s' = s ∧ t' = t then usgn u else 0
        | _ => 0)
    | .bnd15e u s t =>
      match col with
      | inl (.pch s' t') => if s' = s ∧ t' = t then usgn u else 0
      | inr (inl (s', t')) =>
        if s' = s ∧ t' = t then (if u then PchMax s t else -PchMin s t) else 0
      | _ => 0
    | .bnd15f u s t =>
      match col with
      | inl (.pdch s' t') => if s' = s ∧ t' = t then usgn u else 0
      | inr (inr (s', t')) =>
        if s' = s ∧ t' = t then (if u then PdchMax s t else -PdchMin s t) else 0
      | _ => 0
    | .ub15g s t =>
      match col with
      | inr (inl (s', t')) | inr (inr (s', t')) => if s' = s ∧ t' = t then -1 else 0
      | _ => 0

/-- Concrete matrix $a_{DG}$ giving the $P_{DG}$ columns of $A = [A'\ \ a_{DG}]$. -/
@[expose] def poweraDG [DecidableEq B] [DecidableEq N_DG] (dgBus : N_DG → B) :
    Matrix (PowerRow B L N_G N_DG N_S nT) (N_DG × Fin nT) ℝ :=
  Matrix.of fun r it ↦ match r with
    | .eq11c pos i t => if it.1 = i ∧ it.2 = t then (if pos then 1 else -1) else 0
    | .lb11d i t => if it.1 = i ∧ it.2 = t then 1 else 0
    | .eq13ab pos k t =>
      if it.2 = t then (if dgBus it.1 = k then (if pos then 1 else -1) else 0) else 0
    | _ => 0

/-- Concrete right-hand side vector $b(P_G, P_{fl})$ for (11a)–(15g). -/
@[expose] def powerb [DecidableEq B] (rootBus : B) (Pd : B → Fin nT → ℝ)
    (PGmin PGmax PGplusMax PGminusMin : N_G → Fin nT → ℝ) (Pforecast PdgMin : N_DG → Fin nT → ℝ)
    (sMax : L → ℝ) (socMin socMax : N_S → Fin nT → ℝ) (socInit : N_S → ℝ)
    (PG : N_G → Fin nT → ℝ) (Pfl : Fin nT → ℝ) : PowerRow B L N_G N_DG N_S nT → ℝ
  | .eq11a pos g t => (if pos then 1 else -1) * PG g t
  | .bnd11b u g t => if u then -PGmax g t else PGmin g t
  | .eq11c pos i t => (if pos then 1 else -1) * Pforecast i t | .lb11d i t => PdgMin i t
  | .eq11e _ _ | .lb12c _ _ | .ub12d _ _ | .eq13c _ _ _ | .nonneg15c _ _ _ | .bnd15e _ _ _
  | .bnd15f _ _ _ => 0
  | .bnd12a u g t => if u then -PGplusMax g t else 0
  | .bnd12b u g t => if u then 0 else PGminusMin g t
  | .eq13ab pos k t => (if pos then 1 else -1) * (Pd k t - if k = rootBus then Pfl t else 0)
  | .bnd14a _ e _ => -sMax e | .bnd15a u s t => if u then -socMax s t else socMin s t
  | .eq15b pos s t => (if pos then 1 else -1) * (if 0 < t.val then 0 else socInit s)
  | .unit15d u _ _ _ => if u then -1 else 0 | .ub15g _ _ => -1

/-- Day-ahead decision coupling matrix $B_x$ in $b(P_G, P_{fl}) = B_x x + b_0$. -/
@[expose] def powerBx [DecidableEq B] [DecidableEq N_G] (rootBus : B) :
    Matrix (PowerRow B L N_G N_DG N_S nT) ((N_G × Fin nT) ⊕ Fin nT) ℝ :=
  Matrix.of fun r xcol ↦ match r, xcol with
    | .eq11a pos g t, inl (g', t') => if g' = g ∧ t' = t then (if pos then 1 else -1) else 0
    | .eq13ab pos k t, inr t' =>
      if t' = t then (if k = rootBus then (if pos then -1 else 1) else 0) else 0
    | _, _ => 0

/-- Constant right-hand side vector $b_0$ in $b(P_G, P_{fl}) = B_x x + b_0$. -/
@[expose] def powerb0 (Pd : B → Fin nT → ℝ) (PGmin PGmax PGplusMax PGminusMin : N_G → Fin nT → ℝ)
    (Pforecast PdgMin : N_DG → Fin nT → ℝ) (sMax : L → ℝ)
    (socMin socMax : N_S → Fin nT → ℝ) (socInit : N_S → ℝ) : PowerRow B L N_G N_DG N_S nT → ℝ
  | .eq11a _ _ _ | .eq11e _ _ | .lb12c _ _ | .ub12d _ _ | .eq13c _ _ _ | .nonneg15c _ _ _
  | .bnd15e _ _ _ | .bnd15f _ _ _ => 0
  | .bnd11b u g t => if u then -PGmax g t else PGmin g t
  | .eq11c pos i t => (if pos then 1 else -1) * Pforecast i t | .lb11d i t => PdgMin i t
  | .bnd12a u g t => if u then -PGplusMax g t else 0
  | .bnd12b u g t => if u then 0 else PGminusMin g t
  | .eq13ab pos k t => (if pos then 1 else -1) * Pd k t
  | .bnd14a _ e _ => -sMax e | .bnd15a u s t => if u then -socMax s t else socMin s t
  | .eq15b pos s t => (if pos then 1 else -1) * (if 0 < t.val then 0 else socInit s)
  | .unit15d u _ _ _ => if u then -1 else 0 | .ub15g _ _ => -1

/-- Exact affine decomposition $b(P_G, P_{fl}) = B_x x + b_0$. -/
theorem powerb_eq_add_mulVec [Fintype N_G] [DecidableEq B] [DecidableEq N_G]
    (rootBus : B) (Pd : B → Fin nT → ℝ) (PGmin PGmax PGplusMax PGminusMin : N_G → Fin nT → ℝ)
    (Pforecast PdgMin : N_DG → Fin nT → ℝ) (sMax : L → ℝ) (socMin socMax : N_S → Fin nT → ℝ)
    (socInit : N_S → ℝ) (PG : N_G → Fin nT → ℝ) (Pfl : Fin nT → ℝ) :
    powerb rootBus Pd PGmin PGmax PGplusMax PGminusMin Pforecast PdgMin sMax socMin socMax
        socInit PG Pfl = powerBx rootBus *ᵥ Sum.elim (Function.uncurry PG) Pfl +
      powerb0 Pd PGmin PGmax PGplusMax PGminusMin Pforecast PdgMin sMax socMin socMax socInit := by
  ext r; simp only [Pi.add_apply, mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
  cases r with
  | eq11a p g t =>
    simp only [powerb, powerBx, powerb0, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero,
      Sum.elim_inl, Function.uncurry_apply_pair]; rw [sum_ite_and_mul g t _ PG]
  | eq13ab p k t =>
    simp only [powerb, powerBx, powerb0, Matrix.of_apply, zero_mul, Finset.sum_const_zero, zero_add,
      Sum.elim_inr, sum_ite_eq_mul]; split_ifs <;> ring
  | _ => simp [powerb, powerBx, powerb0]

/-- Concrete intra-day cost vector $c \in \mathbb{R}^{Y'}$. -/
@[expose] def powerc (rPlus rMinus : N_G → Fin nT → ℝ) (psl : Fin nT → ℝ) (fPlus fMinus : N_DG →
  ℝ) :
    PowerY' N_G N_DG N_S L B nT → ℝ
  | inl (.pgPlus g t) => rPlus g t | inl (.pgMinus g t) => rMinus g t | inl (.deltaPsl t) => psl t
  | inl (.pdgPlus i _) => fPlus i | inl (.pdgMinus i _) => fMinus i | _ => 0

/-- Embed an `IntraDaySchedule` into `PowerY' → ℝ`, shifting $P_{sl}^t$ to $\Delta P_{sl}^t$. -/
@[expose] def powerY'OfIntraDay (z : IntraDaySchedule N_G N_DG N_S L B nT) (Pfl : Fin nT → ℝ) :
    PowerY' N_G N_DG N_S L B nT → ℝ
  | inl (.pgReg g t) => z.PGreg g t | inl (.pgPlus g t) => z.PGplus g t
  | inl (.pgMinus g t) => z.PGminus g t | inl (.pdgPlus i t) => z.PdgPlus i t
  | inl (.pdgMinus i t) => z.PdgMinus i t | inl (.deltaPsl t) => z.Psl t - Pfl t
  | inl (.pch s t) => z.Pch s t | inl (.pdch s t) => z.Pdch s t
  | inl (.pBranch e t) => z.pBranch e t | inl (.theta b t) => z.θ b t | inl (.soc s t) => z.soc s t
  | inr (inl (s, t)) => z.μch s t | inr (inr (s, t)) => z.μdch s t

/-- Reconstruct an `IntraDaySchedule` from `(y', Pdg)` and day-ahead trade `Pfl`. -/
@[expose, simps] def intraDayOfPowerY' (Pfl : Fin nT → ℝ) (y' : PowerY' N_G N_DG N_S L B nT → ℝ)
    (Pdg : N_DG × Fin nT → ℝ) : IntraDaySchedule N_G N_DG N_S L B nT where
  PGreg g t := y' (inl (.pgReg g t)); PGplus g t := y' (inl (.pgPlus g t))
  PGminus g t := y' (inl (.pgMinus g t)); Pdg i t := Pdg (i, t)
  PdgPlus i t := y' (inl (.pdgPlus i t)); PdgMinus i t := y' (inl (.pdgMinus i t))
  Psl t := y' (inl (.deltaPsl t)) + Pfl t; Pch s t := y' (inl (.pch s t))
  Pdch s t := y' (inl (.pdch s t)); soc s t := y' (inl (.soc s t))
  μch s t := y' (inr (inl (s, t))); μdch s t := y' (inr (inr (s, t)))
  pBranch e t := y' (inl (.pBranch e t)); θ b t := y' (inl (.theta b t))

@[simp] lemma powerY'OfIntraDay_intraDayOfPowerY' (Pfl : Fin nT → ℝ)
    (y' : PowerY' N_G N_DG N_S L B nT → ℝ) (Pdg : N_DG × Fin nT → ℝ) :
    powerY'OfIntraDay (intraDayOfPowerY' Pfl y' Pdg) Pfl = y' := by
  ext col; rcases col with v | ⟨s, t⟩ | ⟨s, t⟩
  · cases v <;> first | rfl | exact add_sub_cancel_right _ _
  · rfl
  · rfl

@[simp] lemma intraDayOfPowerY'_powerY'OfIntraDay
    (z : IntraDaySchedule N_G N_DG N_S L B nT) (Pfl : Fin nT → ℝ) :
    intraDayOfPowerY' Pfl (powerY'OfIntraDay z Pfl) (Function.uncurry z.Pdg) = z := by
  ext <;> first | rfl | exact sub_add_cancel _ _

/-- Exact evaluation of `powerc ⬝ᵥ y'` as a time-indexed sum matching `intraDayObj`. -/
theorem powerc_dotProduct_eq [Fintype N_G] [Fintype N_DG] [Fintype N_S] [Fintype L] [Fintype B]
    (rPlus rMinus : N_G → Fin nT → ℝ) (psl : Fin nT → ℝ) (fPlus fMinus : N_DG → ℝ)
    (y' : PowerY' N_G N_DG N_S L B nT → ℝ) : powerc rPlus rMinus psl fPlus fMinus ⬝ᵥ y' =
      ∑ t : Fin nT, ((∑ g : N_G, (rPlus g t * y' (inl (.pgPlus g t)) +
        rMinus g t * y' (inl (.pgMinus g t)))) + psl t * y' (inl (.deltaPsl t)) +
        ∑ i : N_DG, (fPlus i * y' (inl (.pdgPlus i t)) + fMinus i * y' (inl (.pdgMinus i t)))) := by
  rw [dotProduct, sum_powerY']
  simp only [powerc, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  rw [Finset.sum_comm (s := (Finset.univ : Finset N_G)),
    Finset.sum_comm (s := (Finset.univ : Finset N_G)),
    Finset.sum_comm (s := (Finset.univ : Finset N_DG)),
    Finset.sum_comm (s := (Finset.univ : Finset N_DG))]
  simp only [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]; ring

/-- `powerc ⬝ᵥ powerY'OfIntraDay z Pfl` equals the intra-day schedule objective `z.obj`. -/
theorem powerc_dotProduct_powerY'OfIntraDay [Fintype N_G] [Fintype N_DG] [Fintype N_S] [Fintype L]
    [Fintype B] (rPlus rMinus : N_G → Fin nT → ℝ) (psl Pfl : Fin nT → ℝ) (fPlus fMinus : N_DG → ℝ)
    (z : IntraDaySchedule N_G N_DG N_S L B nT) :
    powerc rPlus rMinus psl fPlus fMinus ⬝ᵥ powerY'OfIntraDay z Pfl =
      z.obj rPlus rMinus psl Pfl fPlus fMinus := by
  rw [powerc_dotProduct_eq, IntraDaySchedule.obj_apply, intraDayObj_apply]; rfl

/-- `intraDayOfPowerY'` has objective `powerc ⬝ᵥ y'`. -/
theorem intraDayOfPowerY'_obj_eq [Fintype N_G] [Fintype N_DG] [Fintype N_S] [Fintype L] [Fintype B]
    (rPlus rMinus : N_G → Fin nT → ℝ) (psl Pfl : Fin nT → ℝ) (fPlus fMinus : N_DG → ℝ)
    (y' : PowerY' N_G N_DG N_S L B nT → ℝ) (Pdg : N_DG × Fin nT → ℝ) :
    (intraDayOfPowerY' Pfl y' Pdg).obj rPlus rMinus psl Pfl fPlus fMinus =
      powerc rPlus rMinus psl fPlus fMinus ⬝ᵥ y' := by
  rw [IntraDaySchedule.obj_apply, intraDayObj_apply, powerc_dotProduct_eq]; simp

section PoweraDGAPIs
variable [DecidableEq B] [DecidableEq N_DG]

private lemma sum_ite_t_mul {α : Type*} [Fintype α] (t : Fin nT) (f : α → ℝ) (v : α → Fin nT → ℝ) :
    (∑ a : α, ∑ t' : Fin nT, (if t' = t then f a else 0) * v a t') = ∑ a : α, f a * v a t :=
  Finset.sum_congr rfl fun _ _ ↦ sum_ite_eq_mul t _ _

private lemma sum_ite_scale {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (c : ℝ) (f : α → ℝ) :
    (∑ a : α, (if P a then c else 0) * f a) = c * ∑ a : α, if P a then f a else 0 := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

/-- Exact evaluation of `poweraDG *ᵥ Pdg` by constraint row. -/
theorem poweraDG_mulVec [Fintype N_DG] (dgBus : N_DG → B) (Pdg : N_DG × Fin nT → ℝ)
    (r : PowerRow B L N_G N_DG N_S nT) :
    (poweraDG (L := L) (N_G := N_G) (N_S := N_S) dgBus *ᵥ Pdg) r = match r with
      | .eq11c pos i t => (if pos then (1 : ℝ) else -1) * Pdg (i, t) | .lb11d i t => Pdg (i, t)
      | .eq13ab pos k t => (if pos then (1 : ℝ) else -1) *
          ∑ i : N_DG, if dgBus i = k then Pdg (i, t) else 0 | _ => 0 := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type]; cases r with
  | eq11c p i t =>
    simp only [poweraDG, Matrix.of_apply]; exact sum_ite_and_mul i t _ (fun x y ↦ Pdg (x, y))
  | lb11d i t =>
    simp only [poweraDG, Matrix.of_apply]; rw [sum_ite_and_mul i t 1 (fun x y ↦ Pdg (x, y)),
      one_mul]
  | eq13ab p k t =>
    simp only [poweraDG, Matrix.of_apply]
    rw [sum_ite_t_mul t (fun i ↦ if dgBus i = k then if p then (1 : ℝ) else -1 else 0)
      (fun x y ↦ Pdg (x, y)), sum_ite_scale (fun i ↦ dgBus i = k)]
  | _ => simp only [poweraDG, Matrix.of_apply, zero_mul, Finset.sum_const_zero]

end PoweraDGAPIs

section PowerbAPIs
variable [DecidableEq B]
variable (rootBus : B) (sMax : L → ℝ) (Pd : B → Fin nT → ℝ)
variable (PG PGmin PGmax PGplusMax PGminusMin : N_G → Fin nT → ℝ) (Pfl : Fin nT → ℝ)
variable (Pforecast PdgMin : N_DG → Fin nT → ℝ)
variable (socMin socMax : N_S → Fin nT → ℝ) (socInit : N_S → ℝ)

theorem powerb_eq11a (pos : Bool) (g : N_G) (t : Fin nT) :
    powerb (L := L) (N_DG := N_DG) (N_S := N_S) rootBus Pd PGmin PGmax PGplusMax PGminusMin
        Pforecast PdgMin sMax socMin socMax socInit PG Pfl (.eq11a pos g t) =
      (if pos then 1 else -1) * PG g t := rfl

theorem powerb_eq11c (pos : Bool) (i : N_DG) (t : Fin nT) :
    powerb (L := L) (N_G := N_G) (N_S := N_S) rootBus Pd PGmin PGmax PGplusMax PGminusMin
        Pforecast PdgMin sMax socMin socMax socInit PG Pfl (.eq11c pos i t) =
      (if pos then 1 else -1) * Pforecast i t := rfl

theorem powerb_eq11e (pos : Bool) (t : Fin nT) :
    powerb (L := L) (N_G := N_G) (N_S := N_S) rootBus Pd PGmin PGmax PGplusMax PGminusMin
        Pforecast PdgMin sMax socMin socMax socInit PG Pfl (.eq11e pos t) = 0 := rfl

theorem powerb_bnd12b (u : Bool) (g : N_G) (t : Fin nT) :
    powerb (L := L) (N_G := N_G) (N_S := N_S) rootBus Pd PGmin PGmax PGplusMax PGminusMin
        Pforecast PdgMin sMax socMin socMax socInit PG Pfl (.bnd12b u g t) =
      if u then 0 else PGminusMin g t := rfl

theorem powerb_ub12d (i : N_DG) (t : Fin nT) :
    powerb (L := L) (N_G := N_G) (N_S := N_S) rootBus Pd PGmin PGmax PGplusMax PGminusMin
        Pforecast PdgMin sMax socMin socMax socInit PG Pfl (.ub12d i t) = 0 := rfl

theorem powerb_eq13ab (pos : Bool) (k : B) (t : Fin nT) :
    powerb (L := L) (N_G := N_G) (N_S := N_S) rootBus Pd PGmin PGmax PGplusMax PGminusMin
        Pforecast PdgMin sMax socMin socMax socInit PG Pfl (.eq13ab pos k t) =
      (if pos then 1 else -1) * (Pd k t - if k = rootBus then Pfl t else 0) := rfl

theorem powerb_eq13c (pos : Bool) (e : L) (t : Fin nT) :
    powerb (L := L) (N_G := N_G) (N_S := N_S) rootBus Pd PGmin PGmax PGplusMax PGminusMin
        Pforecast PdgMin sMax socMin socMax socInit PG Pfl (.eq13c pos e t) = 0 := rfl

theorem powerb_bnd14a (u : Bool) (e : L) (t : Fin nT) :
    powerb (L := L) (N_G := N_G) (N_S := N_S) rootBus Pd PGmin PGmax PGplusMax PGminusMin
        Pforecast PdgMin sMax socMin socMax socInit PG Pfl (.bnd14a u e t) = -sMax e := rfl

theorem powerb_eq15b (pos : Bool) (s : N_S) (t : Fin nT) :
    powerb (L := L) (N_G := N_G) (N_S := N_S) rootBus Pd PGmin PGmax PGplusMax PGminusMin
        Pforecast PdgMin sMax socMin socMax socInit PG Pfl (.eq15b pos s t) =
      (if pos then 1 else -1) * (if 0 < t.val then 0 else socInit s) := rfl

theorem powerb_nonneg15c (ch : Bool) (s : N_S) (t : Fin nT) :
    powerb (L := L) (N_G := N_G) (N_S := N_S) rootBus Pd PGmin PGmax PGplusMax PGminusMin
        Pforecast PdgMin sMax socMin socMax socInit PG Pfl (.nonneg15c ch s t) = 0 := rfl

theorem powerb_bnd15e (u : Bool) (s : N_S) (t : Fin nT) :
    powerb (L := L) (N_G := N_G) (N_S := N_S) rootBus Pd PGmin PGmax PGplusMax PGminusMin
        Pforecast PdgMin sMax socMin socMax socInit PG Pfl (.bnd15e u s t) = 0 := rfl

theorem powerb_bnd15f (u : Bool) (s : N_S) (t : Fin nT) :
    powerb (L := L) (N_G := N_G) (N_S := N_S) rootBus Pd PGmin PGmax PGplusMax PGminusMin
        Pforecast PdgMin sMax socMin socMax socInit PG Pfl (.bnd15f u s t) = 0 := rfl

theorem powerb_ub15g (s : N_S) (t : Fin nT) :
    powerb (L := L) (N_G := N_G) (N_S := N_S) rootBus Pd PGmin PGmax PGplusMax PGminusMin
        Pforecast PdgMin sMax socMin socMax socInit PG Pfl (.ub15g s t) = -1 := rfl

end PowerbAPIs

section PowerA'APIs
variable [DecidableEq B] [DecidableEq L] [DecidableEq N_G] [DecidableEq N_DG] [DecidableEq N_S]
variable (rootBus : B) (genBus : N_G → B) (storageBus : N_S → B)
variable (src dst : L → B) (reactance : L → ℝ) (E : N_S → ℝ) (ΔT : ℝ)
variable (PchMin PchMax PdchMin PdchMax : N_S → Fin nT → ℝ)

theorem powerA'_eq11a (pos : Bool) (g : N_G) (t : Fin nT) (col : PowerY' N_G N_DG N_S L B nT) :
    powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax PdchMin PdchMax
        (.eq11a pos g t) col =
      match col with
      | inl (.pgReg g' t') => if g' = g ∧ t' = t then (if pos then 1 else -1) else 0
      | inl (.pgPlus g' t') | inl (.pgMinus g' t') =>
        if g' = g ∧ t' = t then -(if pos then 1 else -1) else 0
      | _ => 0 := rfl

theorem powerA'_bnd11b (u : Bool) (g : N_G) (t : Fin nT) (col : PowerY' N_G N_DG N_S L B nT) :
    powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax PdchMin PdchMax
        (.bnd11b u g t) col =
      match col with
      | inl (.pgReg g' t') => if g' = g ∧ t' = t then (if u then -1 else 1) else 0
      | _ => 0 := rfl

theorem powerA'_eq11c (pos : Bool) (i : N_DG) (t : Fin nT) (col : PowerY' N_G N_DG N_S L B nT) :
    powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax PdchMin PdchMax
        (.eq11c pos i t) col =
      match col with
      | inl (.pdgPlus i' t') | inl (.pdgMinus i' t') =>
        if i' = i ∧ t' = t then -(if pos then 1 else -1) else 0
      | _ => 0 := rfl

theorem powerA'_lb11d (i : N_DG) (t : Fin nT) (col : PowerY' N_G N_DG N_S L B nT) :
    powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax PdchMin PdchMax
        (.lb11d i t) col = 0 := rfl

theorem powerA'_eq11e (pos : Bool) (t : Fin nT) (col : PowerY' N_G N_DG N_S L B nT) :
    powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax PdchMin PdchMax
        (.eq11e pos t) col =
      match col with
      | inl (.deltaPsl t') | inl (.pgPlus _ t') | inl (.pgMinus _ t') | inl (.pdgPlus _ t')
      | inl (.pdgMinus _ t') | inl (.pdch _ t') =>
        if t' = t then (if pos then 1 else -1) else 0
      | inl (.pch _ t') => if t' = t then -(if pos then 1 else -1) else 0
      | _ => 0 := rfl

theorem powerA'_bnd12a (u : Bool) (g : N_G) (t : Fin nT) (col : PowerY' N_G N_DG N_S L B nT) :
    powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax PdchMin PdchMax
        (.bnd12a u g t) col =
      match col with
      | inl (.pgPlus g' t') => if g' = g ∧ t' = t then (if u then -1 else 1) else 0
      | _ => 0 := rfl

theorem powerA'_bnd12b (u : Bool) (g : N_G) (t : Fin nT) (col : PowerY' N_G N_DG N_S L B nT) :
    powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax PdchMin PdchMax
        (.bnd12b u g t) col =
      match col with
      | inl (.pgMinus g' t') => if g' = g ∧ t' = t then (if u then -1 else 1) else 0
      | _ => 0 := rfl

theorem powerA'_lb12c (i : N_DG) (t : Fin nT) (col : PowerY' N_G N_DG N_S L B nT) :
    powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax PdchMin PdchMax
        (.lb12c i t) col =
      match col with
      | inl (.pdgPlus i' t') => if i' = i ∧ t' = t then 1 else 0
      | _ => 0 := rfl

theorem powerA'_ub12d (i : N_DG) (t : Fin nT) (col : PowerY' N_G N_DG N_S L B nT) :
    powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax PdchMin PdchMax
        (.ub12d i t) col =
      match col with
      | inl (.pdgMinus i' t') => if i' = i ∧ t' = t then -1 else 0
      | _ => 0 := rfl

theorem powerA'_eq13ab (pos : Bool) (k : B) (t : Fin nT) (col : PowerY' N_G N_DG N_S L B nT) :
    powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax PdchMin PdchMax
        (.eq13ab pos k t) col =
      let sgn : ℝ := if pos then 1 else -1
      match col with
      | inl (.pgReg g t') => if t' = t then (if genBus g = k then sgn else 0) else 0
      | inl (.pch s t') => if t' = t then (if storageBus s = k then -sgn else 0) else 0
      | inl (.pdch s t') => if t' = t then (if storageBus s = k then sgn else 0) else 0
      | inl (.deltaPsl t') => if t' = t then (if k = rootBus then sgn else 0) else 0
      | inl (.pBranch e t') => if t' = t then
          sgn * (-(if src e = k then 1 else 0) + (if dst e = k then 1 else 0)) else 0
      | _ => 0 := rfl

theorem powerA'_eq13c (pos : Bool) (e : L) (t : Fin nT) (col : PowerY' N_G N_DG N_S L B nT) :
    powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax PdchMin PdchMax
        (.eq13c pos e t) col =
      let sgn : ℝ := if pos then 1 else -1
      match col with
      | inl (.pBranch e' t') => if e' = e ∧ t' = t then sgn else 0
      | inl (.theta b t') => if t' = t then sgn * (-(1 / reactance e) *
          (if src e = b then 1 else 0) + (1 / reactance e) * (if dst e = b then 1 else 0)) else 0
      | _ => 0 := rfl

theorem powerA'_bnd14a (u : Bool) (e : L) (t : Fin nT) (col : PowerY' N_G N_DG N_S L B nT) :
    powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax PdchMin PdchMax
        (.bnd14a u e t) col =
      match col with
      | inl (.pBranch e' t') => if e' = e ∧ t' = t then (if u then -1 else 1) else 0
      | _ => 0 := rfl

theorem powerA'_bnd15a (u : Bool) (s : N_S) (t : Fin nT) (col : PowerY' N_G N_DG N_S L B nT) :
    powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax PdchMin PdchMax
        (.bnd15a u s t) col =
      match col with
      | inl (.soc s' t') => if s' = s ∧ t' = t then (if u then -1 else 1) else 0
      | _ => 0 := rfl

theorem powerA'_eq15b (pos : Bool) (s : N_S) (t : Fin nT) (col : PowerY' N_G N_DG N_S L B nT) :
    powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax PdchMin PdchMax
        (.eq15b pos s t) col =
      let sgn : ℝ := if pos then 1 else -1
      match col with
      | inl (.soc s' t') => if s' = s then sgn * ((if t' = t then 1 else 0) - (if 0 < t.val then
          (if t' = ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ then 1 else 0) else 0))
          else 0
      | inl (.pch s' t') => if s' = s ∧ t' = t then -sgn * (ΔT / E s) else 0
      | inl (.pdch s' t') => if s' = s ∧ t' = t then sgn * (ΔT / E s) else 0
      | _ => 0 := rfl

theorem powerA'_nonneg15c (ch : Bool) (s : N_S) (t : Fin nT) (col : PowerY' N_G N_DG N_S L B nT) :
    powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax PdchMin PdchMax
        (.nonneg15c ch s t) col =
      if ch then (match col with | inl (.pch s' t') => if s' = s ∧ t' = t then 1 else 0 | _ => 0)
      else (match col with | inl (.pdch s' t') => if s' = s ∧ t' = t then 1 else 0 | _ => 0) := rfl

theorem powerA'_unit15d (u ch : Bool) (s : N_S) (t : Fin nT) (col : PowerY' N_G N_DG N_S L B nT) :
    powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax PdchMin PdchMax
        (.unit15d u ch s t) col =
      let usgn : ℝ := if u then -1 else 1
      if ch then (match col with
        | inr (inl (s', t')) => if s' = s ∧ t' = t then usgn else 0 | _ => 0)
      else (match col with
        | inr (inr (s', t')) => if s' = s ∧ t' = t then usgn else 0 | _ => 0) := rfl

theorem powerA'_bnd15e (u : Bool) (s : N_S) (t : Fin nT) (col : PowerY' N_G N_DG N_S L B nT) :
    powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax PdchMin PdchMax
        (.bnd15e u s t) col =
      match col with
      | inl (.pch s' t') => if s' = s ∧ t' = t then (if u then -1 else 1) else 0
      | inr (inl (s', t')) =>
        if s' = s ∧ t' = t then (if u then PchMax s t else -PchMin s t) else 0
      | _ => 0 := rfl

theorem powerA'_bnd15f (u : Bool) (s : N_S) (t : Fin nT) (col : PowerY' N_G N_DG N_S L B nT) :
    powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax PdchMin PdchMax
        (.bnd15f u s t) col =
      match col with
      | inl (.pdch s' t') => if s' = s ∧ t' = t then (if u then -1 else 1) else 0
      | inr (inr (s', t')) =>
        if s' = s ∧ t' = t then (if u then PdchMax s t else -PdchMin s t) else 0
      | _ => 0 := rfl

theorem powerA'_ub15g (s : N_S) (t : Fin nT) (col : PowerY' N_G N_DG N_S L B nT) :
    powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax PdchMin PdchMax
        (.ub15g s t) col =
      match col with
      | inr (inl (s', t')) | inr (inr (s', t')) => if s' = s ∧ t' = t then -1 else 0
      | _ => 0 := rfl

end PowerA'APIs

end ConcreteMatrices

end Papers.arxiv_2302_13962
