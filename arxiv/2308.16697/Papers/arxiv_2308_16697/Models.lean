module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Pacheco, "Game semantics for the
   constructive $\mu$-calculus", arXiv:2308.16697v1, https://arxiv.org/abs/2308.16697v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_16697.Syntax
public import Papers.arxiv_2308_16697.FixedPointCalculus
public import Mathlib.Basic.Rel
public import Mathlib.SetTheory.Ordinal.FixedPointApproximants

/-!
# Bi-Relational $\mathsf{CK}$-Models, Semantics, Ordinal Approximants, and $\mathsf{IS5}$ Models

Mendler--de Paiva bi-relational $\mathsf{CK}$-models, literal and fallible-world semantics, polarity
monotonicity, ordinal approximants and stabilization, and $\mathsf{IS5}$ relational key lemmas.

## Main declarations

- `CKModel`, `CKModel.IsPersistent`, `CKModel.IsMdPAdmissible`, `CKModel.setEnv`, `CKModel.comap`,
  `CKModel.IsEquivRel`, `CKModel.IsForwardConfluent`, `CKModel.IsBackwardConfluent`,
  `CKModel.isForwardConfluent_iff_isBackwardConfluent`.
- `Formula.truthSet`, `Formula.truthSetMdP`, `Formula.truthSet_eq_truthSetMdP_of_fallible_eq_empty`,
  `Formula.truthSet_mono_of_occursPos`, `Formula.truthSet_anti_of_occursNeg`,
  `Formula.truthSetMdP_mono_of_occursPos`, `Formula.truthSetMdP_anti_of_occursNeg`, unfolding and
  induction/coinduction rules, persistence, admissibility, substitution, and `mapProp`.
- `lfpApproxFrom`, `gfpApproxFrom`, `lfpApprox`, `gfpApprox`, agreement with `OrdinalApprox`,
  limit continuity, and stabilization (`exists_lfpApprox_eq_lfp`, `exists_gfpApprox_eq_gfp`).
- `IS5Model`, `IS5Model.ofClassicalS5`, `IS5Model.compRel`, `IS5Model.compRel_trans`,
  `IS5Model.IsSaturated`, `IS5Model.truthSet_modOp_mono_compRel`,
  `IS5Model.truthSet_modOp_equiv_iff`, `IS5Model.classicalS5_modOp_equiv_iff`,
  `IS5Model.truthSet_modOp_isSaturated`, `IS5Model.truthSet_dia_iff_exists_rel`,
  `IS5Model.truthSet_box_iff_forall_compRel`.
- `exampleFallibleCKModel`, `exampleIS5Model`, and `IsWf` sharpness witness.

## Source correspondence

- `mu-game-semantics.tex`:
  - Bi-relational $\mathsf{CK}$-models, augmented valuations, and semantics (L190–218): `CKModel`,
    `CKModel.setEnv`, `Formula.truthSet`, `Formula.truthSetMdP`.
  - `\label{prop::monotoness_of_Gamma_varphi}` (L224–258) & approximants (L260–275):
    `Formula.truthSet_mono_of_occursPos`, `Formula.truthSetMdP_mono_of_occursPos`, `lfpApprox`,
    `gfpApprox`, `exists_lfpApprox_eq_lfp`, `exists_gfpApprox_eq_gfp`.
  - $\mathsf{IS5}$ models,
    `\label{prop::confluences-are-equivalent}` (L309–375): `IS5Model`, `IS5Model.compRel`,
    `IS5Model.compRel_trans`, `CKModel.isForwardConfluent_iff_isBackwardConfluent`.
- `mu-game-semantics.tex` (`\label{sec::collapse}`, L766–806):
  - Classical $\mathsf{S5}$ modal invariance (Proposition 9, L768–771):
    `IS5Model.ofClassicalS5`, `IS5Model.classicalS5_modOp_equiv_iff`.
  - `\label{lem::glue_lemma-intuitionistic}`: `IS5Model.truthSet_modOp_mono_compRel`,
    `IS5Model.truthSet_modOp_equiv_iff`, `IS5Model.truthSet_modOp_isSaturated`,
    `IS5Model.truthSet_dia_iff_exists_rel`, `IS5Model.truthSet_box_iff_forall_compRel`.

## Formalization Notes

- Semantic clauses (L210–211, L214) contain typos $\|\psi\|^M \cap \|\psi\|^M$,
  $\|\psi\|^M \cup \|\psi\|^M$, and bound $v, w$ instead of $v, u$; `Formula.truthSet` uses the
  intended $\varphi, \psi$ and $v, u$ clauses.
- Forward confluence (L311) prints "$v \preceq w' \equiv v'$" for "$v \preceq v'$ and
  $w' \equiv v'$", matching Figure 1 and L371.
- Literal L213/L215 negation and diamond clauses do not preserve fallible worlds across all
  formulas when $W^\bot \neq \emptyset$ (`exampleFallibleCKModel_truthSet_vs_truthSetMdP`);
  `Formula.truthSetMdP` gives the fallible-world semantics, agreeing with `truthSet` when
  $W^\bot = \emptyset$.
-/

@[expose] public section

namespace Papers.arxiv_2308_16697

universe u v w

/-! ### Constructive $\mathsf{CK}$-Models, Persistence, Admissibility, and Confluence -/

/-- Mendler--de Paiva bi-relational $\mathsf{CK}$-model over proposition symbols `P`. -/
structure CKModel (P : Type u) : Type (max u (w + 1)) where
  /-- Type of possible worlds $W$. -/
  W : Type w
  /-- Set of fallible (inconsistent) worlds $W^\bot \subseteq W$. -/
  fallible : Set W
  /-- Intuitionistic persistence preorder $\preceq$ on worlds. -/
  le : W → W → Prop
  le_refl : ∀ w : W, le w w
  le_trans : ∀ {w v u : W}, le w v → le v u → le w u
  /-- Modal accessibility relation $R$ on worlds. -/
  rel : SetRel W W
  /-- Persistent atomic valuation $V$ mapping proposition symbols to sets of worlds. -/
  val : P → Set W
  val_mono : ∀ ⦃p : P⦄ ⦃w v : W⦄, le w v → w ∈ val p → v ∈ val p
  fallible_subset_val : ∀ p : P, fallible ⊆ val p
  fallible_closed_le : ∀ ⦃w v : W⦄, le w v → w ∈ fallible → v ∈ fallible
  fallible_closed_rel : ∀ ⦃w v : W⦄, (w, v) ∈ rel → w ∈ fallible → v ∈ fallible

namespace CKModel

variable {P : Type u} {Q : Type*}

/-- Pull back a `CKModel Q` along a proposition-symbol renaming `f : P → Q`. -/
def comap (f : P → Q) (M : CKModel Q) : CKModel P where
  W := M.W; fallible := M.fallible; le := M.le; le_refl := M.le_refl; le_trans := M.le_trans
  rel := M.rel; val p := M.val (f p); val_mono _ _ _ hle hw := M.val_mono hle hw
  fallible_subset_val p := M.fallible_subset_val (f p)
  fallible_closed_le := M.fallible_closed_le; fallible_closed_rel := M.fallible_closed_rel

@[simp] lemma comap_W (f : P → Q) (M : CKModel Q) : (M.comap f).W = M.W := rfl
@[simp] lemma comap_fallible (f : P → Q) (M : CKModel Q) : (M.comap f).fallible = M.fallible := rfl
@[simp] lemma comap_le (f : P → Q) (M : CKModel Q) : (M.comap f).le = M.le := rfl
@[simp] lemma comap_rel (f : P → Q) (M : CKModel Q) : (M.comap f).rel = M.rel := rfl
@[simp] lemma comap_val (f : P → Q) (M : CKModel Q) (p : P) :
    (M.comap f).val p = M.val (f p) := rfl

/-- A set of worlds is persistent iff it is upward closed under `M.le`. -/
def IsPersistent (M : CKModel P) (A : Set M.W) : Prop :=
  ∀ ⦃w v : M.W⦄, M.le w v → w ∈ A → v ∈ A

lemma isPersistent_def (M : CKModel P) (A : Set M.W) :
    M.IsPersistent A ↔ ∀ ⦃w v : M.W⦄, M.le w v → w ∈ A → v ∈ A := Iff.rfl
lemma IsPersistent.mono {M : CKModel P} {A : Set M.W} (hA : M.IsPersistent A)
    {w v : M.W} (hle : M.le w v) (hw : w ∈ A) : v ∈ A := hA hle hw

@[simp] lemma isPersistent_empty (M : CKModel P) : M.IsPersistent ∅ := fun _ _ _ h ↦ h.elim
@[simp] lemma isPersistent_univ (M : CKModel P) : M.IsPersistent Set.univ := fun _ _ _ _ ↦ trivial
@[simp] lemma isPersistent_fallible (M : CKModel P) : M.IsPersistent M.fallible :=
  M.fallible_closed_le
@[simp] lemma isPersistent_val (M : CKModel P) (p : P) : M.IsPersistent (M.val p) :=
  fun _ _ hle hw ↦ M.val_mono hle hw
lemma isPersistent_inter {M : CKModel P} {A B : Set M.W}
    (hA : M.IsPersistent A) (hB : M.IsPersistent B) : M.IsPersistent (A ∩ B) :=
  fun _ _ hle ⟨ha, hb⟩ ↦ ⟨hA hle ha, hB hle hb⟩
lemma isPersistent_union {M : CKModel P} {A B : Set M.W}
    (hA : M.IsPersistent A) (hB : M.IsPersistent B) : M.IsPersistent (A ∪ B) :=
  fun _ _ hle h ↦ h.elim (fun ha ↦ Or.inl (hA hle ha)) (fun hb ↦ Or.inr (hB hle hb))
lemma isPersistent_iInter {M : CKModel P} {ι : Sort*} {f : ι → Set M.W}
    (hf : ∀ i, M.IsPersistent (f i)) : M.IsPersistent (⋂ i, f i) :=
  fun _ _ hle hw ↦ Set.mem_iInter.2 fun i ↦ hf i hle (Set.mem_iInter.1 hw i)
lemma isPersistent_iUnion {M : CKModel P} {ι : Sort*} {f : ι → Set M.W}
    (hf : ∀ i, M.IsPersistent (f i)) : M.IsPersistent (⋃ i, f i) :=
  fun _ _ hle hw ↦ let ⟨i, hi⟩ := Set.mem_iUnion.1 hw; Set.mem_iUnion.2 ⟨i, hf i hle hi⟩

/-- Mendler--de Paiva admissibility: persistent and containing all fallible worlds. -/
def IsMdPAdmissible (M : CKModel P) (A : Set M.W) : Prop :=
  M.IsPersistent A ∧ M.fallible ⊆ A

@[grind =] lemma isMdPAdmissible_iff (M : CKModel P) (A : Set M.W) :
    M.IsMdPAdmissible A ↔ M.IsPersistent A ∧ M.fallible ⊆ A := Iff.rfl
lemma IsMdPAdmissible.isPersistent {M : CKModel P} {A : Set M.W} (h : M.IsMdPAdmissible A) :
    M.IsPersistent A := h.1
lemma IsMdPAdmissible.fallible_subset {M : CKModel P} {A : Set M.W} (h : M.IsMdPAdmissible A) :
    M.fallible ⊆ A := h.2
@[simp] lemma isMdPAdmissible_univ (M : CKModel P) : M.IsMdPAdmissible Set.univ :=
  ⟨isPersistent_univ M, Set.subset_univ _⟩
@[simp] lemma isMdPAdmissible_fallible (M : CKModel P) : M.IsMdPAdmissible M.fallible :=
  ⟨isPersistent_fallible M, Set.Subset.rfl⟩
@[simp] lemma isMdPAdmissible_val (M : CKModel P) (p : P) : M.IsMdPAdmissible (M.val p) :=
  ⟨isPersistent_val M p, M.fallible_subset_val p⟩
lemma isMdPAdmissible_inter {M : CKModel P} {A B : Set M.W}
    (hA : M.IsMdPAdmissible A) (hB : M.IsMdPAdmissible B) : M.IsMdPAdmissible (A ∩ B) :=
  ⟨isPersistent_inter hA.1 hB.1, Set.subset_inter hA.2 hB.2⟩
lemma isMdPAdmissible_union {M : CKModel P} {A B : Set M.W}
    (hA : M.IsMdPAdmissible A) (hB : M.IsMdPAdmissible B) : M.IsMdPAdmissible (A ∪ B) :=
  ⟨isPersistent_union hA.1 hB.1, hA.2.trans Set.subset_union_left⟩
lemma isMdPAdmissible_iInter {M : CKModel P} {ι : Sort*} {f : ι → Set M.W}
    (hf : ∀ i, M.IsMdPAdmissible (f i)) : M.IsMdPAdmissible (⋂ i, f i) :=
  ⟨isPersistent_iInter fun i ↦ (hf i).1, Set.subset_iInter fun i ↦ (hf i).2⟩
lemma isMdPAdmissible_iUnion {M : CKModel P} {ι : Sort*} [Nonempty ι] {f : ι → Set M.W}
    (hf : ∀ i, M.IsMdPAdmissible (f i)) : M.IsMdPAdmissible (⋃ i, f i) :=
  let ⟨i₀⟩ := ‹Nonempty ι›
  ⟨isPersistent_iUnion fun i ↦ (hf i).1, (hf i₀).2.trans (Set.subset_iUnion f i₀)⟩

/-- Update a variable valuation `env` at variable `x` with truth set `A`. -/
abbrev setEnv {V : Type v} (M : CKModel P) [DecidableEq V]
    (env : V → Set M.W) (x : V) (A : Set M.W) : V → Set M.W :=
  Function.update env x A

section EnvHelpers
variable {V : Type v} [DecidableEq V]
lemma setEnv_self (M : CKModel P) (env : V → Set M.W) (x : V) (A : Set M.W) :
    M.setEnv env x A x = A := Function.update_self x A env
lemma setEnv_of_ne (M : CKModel P) (env : V → Set M.W) {x y : V}
    (hy : y ≠ x) (A : Set M.W) : M.setEnv env x A y = env y := Function.update_of_ne hy A env
lemma update_isPersistent {M : CKModel P} {env : V → Set M.W} {x : V} {A : Set M.W}
    {s : Finset V} (henv : ∀ y ∈ s.erase x, M.IsPersistent (env y)) (hA : M.IsPersistent A) :
    ∀ y ∈ s, M.IsPersistent (Function.update env x A y) := fun y hy ↦ by
  by_cases hyx : y = x
  · subst hyx; simpa using hA
  · simpa [hyx] using henv y (Finset.mem_erase.2 ⟨hyx, hy⟩)
lemma update_isMdPAdmissible {M : CKModel P} {env : V → Set M.W} {x : V} {A : Set M.W}
    {s : Finset V} (henv : ∀ y ∈ s.erase x, M.IsMdPAdmissible (env y))
    (hA : M.IsMdPAdmissible A) :
    ∀ y ∈ s, M.IsMdPAdmissible (Function.update env x A y) := fun y hy ↦ by
  by_cases hyx : y = x
  · subst hyx; simpa using hA
  · simpa [hyx] using henv y (Finset.mem_erase.2 ⟨hyx, hy⟩)
end EnvHelpers

/-- The modal relation `M.rel` is an equivalence relation on `M.W`. -/
def IsEquivRel (M : CKModel P) : Prop :=
  Equivalence (fun w v : M.W ↦ (w, v) ∈ M.rel)

lemma isEquivRel_iff (M : CKModel P) :
    M.IsEquivRel ↔ (∀ w : M.W, (w, w) ∈ M.rel) ∧
      (∀ ⦃w v : M.W⦄, (w, v) ∈ M.rel → (v, w) ∈ M.rel) ∧
      (∀ ⦃w v u : M.W⦄, (w, v) ∈ M.rel → (v, u) ∈ M.rel → (w, u) ∈ M.rel) :=
  ⟨fun h ↦ ⟨Equivalence.refl h, fun _ _ ↦ Equivalence.symm h, fun _ _ _ ↦ Equivalence.trans h⟩,
   fun ⟨hr, hs, ht⟩ ↦ ⟨hr, @hs, @ht⟩⟩
lemma IsEquivRel.refl {M : CKModel P} (h : M.IsEquivRel) (w : M.W) : (w, w) ∈ M.rel :=
  Equivalence.refl h w
lemma IsEquivRel.symm {M : CKModel P} (h : M.IsEquivRel) {w v : M.W} (hwv : (w, v) ∈ M.rel) :
    (v, w) ∈ M.rel := Equivalence.symm h hwv
lemma IsEquivRel.trans {M : CKModel P} (h : M.IsEquivRel) {w v u : M.W}
    (hwv : (w, v) ∈ M.rel) (hvu : (v, u) ∈ M.rel) : (w, u) ∈ M.rel :=
  Equivalence.trans h hwv hvu

/-- Forward confluence of `M.rel` wrt `M.le`. -/
def IsForwardConfluent (M : CKModel P) : Prop :=
  ∀ ⦃w v w' : M.W⦄, (w, v) ∈ M.rel → M.le w w' → ∃ v' : M.W, M.le v v' ∧ (w', v') ∈ M.rel

/-- Backward confluence of `M.rel` wrt `M.le`. -/
def IsBackwardConfluent (M : CKModel P) : Prop :=
  ∀ ⦃w v v' : M.W⦄, (w, v) ∈ M.rel → M.le v v' → ∃ w' : M.W, M.le w w' ∧ (w', v') ∈ M.rel

lemma isForwardConfluent_iff (M : CKModel P) : M.IsForwardConfluent ↔
    ∀ ⦃w v w' : M.W⦄, (w, v) ∈ M.rel → M.le w w' → ∃ v' : M.W, M.le v v' ∧ (w', v') ∈ M.rel :=
  Iff.rfl
lemma isBackwardConfluent_iff (M : CKModel P) : M.IsBackwardConfluent ↔
    ∀ ⦃w v v' : M.W⦄, (w, v) ∈ M.rel → M.le v v' → ∃ w' : M.W, M.le w w' ∧ (w', v') ∈ M.rel :=
  Iff.rfl

/-- When `M.rel` is an equivalence relation, forward and backward confluence coincide. -/
theorem isForwardConfluent_iff_isBackwardConfluent {M : CKModel P} (heq : M.IsEquivRel) :
    M.IsForwardConfluent ↔ M.IsBackwardConfluent :=
  ⟨fun hf _ _ _ hwv hvv' ↦ let ⟨w', hw, hr⟩ := hf (heq.symm hwv) hvv'; ⟨w', hw, heq.symm hr⟩,
   fun hb _ _ _ hwv hww' ↦ let ⟨v', hv, hr⟩ := hb (heq.symm hwv) hww'; ⟨v', hv, heq.symm hr⟩⟩

end CKModel

/-! ### Semantics of Constructive $\mu$-Formulas -/

namespace Formula

variable {P : Type u} {V : Type v} {Q : Type*}

/-- Literal bi-relational semantics $\| \varphi \|^M_{\mathrm{env}}$ on a `CKModel P`. -/
def truthSet (M : CKModel P) [DecidableEq V] : (V → Set M.W) → Formula P V → Set M.W
  | _, .prop p => M.val p
  | env, .var x => env x
  | _, .bot => M.fallible
  | _, .top => Set.univ
  | env, .neg φ => {w | ∀ v, M.le w v → v ∉ φ.truthSet M env}
  | env, .and φ ψ => φ.truthSet M env ∩ ψ.truthSet M env
  | env, .or φ ψ => φ.truthSet M env ∪ ψ.truthSet M env
  | env, .imp φ ψ => {w | ∀ v, M.le w v → v ∈ φ.truthSet M env → v ∈ ψ.truthSet M env}
  | env, .box φ => {w | ∀ v u, M.le w v → (v, u) ∈ M.rel → u ∈ φ.truthSet M env}
  | env, .dia φ => {w | ∀ v, M.le w v → ∃ u, (v, u) ∈ M.rel ∧ u ∈ φ.truthSet M env}
  | env, .mu x φ => Order.lfp (fun A ↦ φ.truthSet M (Function.update env x A))
  | env, .nu x φ => Order.gfp (fun A ↦ φ.truthSet M (Function.update env x A))

section TruthSetSimp
variable (M : CKModel P) [DecidableEq V] (env : V → Set M.W)
@[simp, grind =] lemma truthSet_prop (p : P) : (prop p : Formula P V).truthSet M env = M.val p :=
  rfl
@[simp, grind =] lemma truthSet_var (x : V) : (var x : Formula P V).truthSet M env = env x := rfl
@[simp, grind =] lemma truthSet_bot : (bot : Formula P V).truthSet M env = M.fallible := rfl
@[simp, grind =] lemma truthSet_top : (top : Formula P V).truthSet M env = Set.univ := rfl
@[simp, grind =] lemma truthSet_neg (φ : Formula P V) :
    φ.neg.truthSet M env = {w | ∀ v, M.le w v → v ∉ φ.truthSet M env} := rfl
@[simp, grind =] lemma truthSet_and (φ ψ : Formula P V) :
    (φ.and ψ).truthSet M env = φ.truthSet M env ∩ ψ.truthSet M env := rfl
@[simp, grind =] lemma truthSet_or (φ ψ : Formula P V) :
    (φ.or ψ).truthSet M env = φ.truthSet M env ∪ ψ.truthSet M env := rfl
@[simp, grind =] lemma truthSet_imp (φ ψ : Formula P V) : (φ.imp ψ).truthSet M env =
    {w | ∀ v, M.le w v → v ∈ φ.truthSet M env → v ∈ ψ.truthSet M env} := rfl
@[simp, grind =] lemma truthSet_box (φ : Formula P V) : φ.box.truthSet M env =
    {w | ∀ v u, M.le w v → (v, u) ∈ M.rel → u ∈ φ.truthSet M env} := rfl
@[simp, grind =] lemma truthSet_dia (φ : Formula P V) : φ.dia.truthSet M env =
    {w | ∀ v, M.le w v → ∃ u, (v, u) ∈ M.rel ∧ u ∈ φ.truthSet M env} := rfl
@[simp, grind =] lemma truthSet_mu (x : V) (φ : Formula P V) :
    (mu x φ).truthSet M env = Order.lfp (fun A ↦ φ.truthSet M (Function.update env x A)) := rfl
@[simp, grind =] lemma truthSet_nu (x : V) (φ : Formula P V) :
    (nu x φ).truthSet M env = Order.gfp (fun A ↦ φ.truthSet M (Function.update env x A)) := rfl
@[simp, grind =] lemma truthSet_fixOp (op : FixOp) (x : V) (φ : Formula P V) :
    (fixOp op x φ).truthSet M env = Order.fix (match op with | .mu => .mu | .nu => .nu)
      (fun A ↦ φ.truthSet M (Function.update env x A)) := by cases op <;> simp
@[simp, grind =] lemma truthSet_modOp (op : ModOp) (φ : Formula P V) :
    (modOp op φ).truthSet M env =
      match op with | .box => φ.box.truthSet M env | .dia => φ.dia.truthSet M env := by
  cases op <;> rfl
@[simp, grind =] lemma truthSet_biimp (φ ψ : Formula P V) :
    (φ.biimp ψ).truthSet M env = (φ.imp ψ).truthSet M env ∩ (ψ.imp φ).truthSet M env := rfl
end TruthSetSimp

/-- Mendler--de Paiva fallible-world semantics on a `CKModel P`. -/
def truthSetMdP (M : CKModel P) [DecidableEq V] : (V → Set M.W) → Formula P V → Set M.W
  | _, .prop p => M.val p
  | env, .var x => env x
  | _, .bot => M.fallible
  | _, .top => Set.univ
  | env, .neg φ => {w | ∀ v, M.le w v → v ∈ φ.truthSetMdP M env → v ∈ M.fallible}
  | env, .and φ ψ => φ.truthSetMdP M env ∩ ψ.truthSetMdP M env
  | env, .or φ ψ => φ.truthSetMdP M env ∪ ψ.truthSetMdP M env
  | env, .imp φ ψ => {w | ∀ v, M.le w v → v ∈ φ.truthSetMdP M env → v ∈ ψ.truthSetMdP M env}
  | env, .box φ => {w | ∀ v u, M.le w v → (v, u) ∈ M.rel → u ∈ φ.truthSetMdP M env}
  | env, .dia φ =>
      {w | ∀ v, M.le w v → v ∈ M.fallible ∨ ∃ u, (v, u) ∈ M.rel ∧ u ∈ φ.truthSetMdP M env}
  | env, .mu x φ => Order.lfp (fun A ↦ M.fallible ∪ φ.truthSetMdP M (Function.update env x A))
  | env, .nu x φ => Order.gfp (fun A ↦ M.fallible ∪ φ.truthSetMdP M (Function.update env x A))

section TruthSetMdPSimp
variable (M : CKModel P) [DecidableEq V] (env : V → Set M.W)
@[simp, grind =] lemma truthSetMdP_prop (p : P) :
    (prop p : Formula P V).truthSetMdP M env = M.val p := rfl
@[simp, grind =] lemma truthSetMdP_var (x : V) :
    (var x : Formula P V).truthSetMdP M env = env x := rfl
@[simp, grind =] lemma truthSetMdP_bot : (bot : Formula P V).truthSetMdP M env = M.fallible := rfl
@[simp, grind =] lemma truthSetMdP_top : (top : Formula P V).truthSetMdP M env = Set.univ := rfl
@[simp, grind =] lemma truthSetMdP_neg (φ : Formula P V) : φ.neg.truthSetMdP M env =
    {w | ∀ v, M.le w v → v ∈ φ.truthSetMdP M env → v ∈ M.fallible} := rfl
@[simp, grind =] lemma truthSetMdP_and (φ ψ : Formula P V) :
    (φ.and ψ).truthSetMdP M env = φ.truthSetMdP M env ∩ ψ.truthSetMdP M env := rfl
@[simp, grind =] lemma truthSetMdP_or (φ ψ : Formula P V) :
    (φ.or ψ).truthSetMdP M env = φ.truthSetMdP M env ∪ ψ.truthSetMdP M env := rfl
@[simp, grind =] lemma truthSetMdP_imp (φ ψ : Formula P V) : (φ.imp ψ).truthSetMdP M env =
    {w | ∀ v, M.le w v → v ∈ φ.truthSetMdP M env → v ∈ ψ.truthSetMdP M env} := rfl
@[simp, grind =] lemma truthSetMdP_box (φ : Formula P V) : φ.box.truthSetMdP M env =
    {w | ∀ v u, M.le w v → (v, u) ∈ M.rel → u ∈ φ.truthSetMdP M env} := rfl
@[simp, grind =] lemma truthSetMdP_dia (φ : Formula P V) : φ.dia.truthSetMdP M env =
    {w | ∀ v, M.le w v → v ∈ M.fallible ∨ ∃ u, (v, u) ∈ M.rel ∧ u ∈ φ.truthSetMdP M env} := rfl
@[simp, grind =] lemma truthSetMdP_mu (x : V) (φ : Formula P V) : (mu x φ).truthSetMdP M env =
    Order.lfp (fun A ↦ M.fallible ∪ φ.truthSetMdP M (Function.update env x A)) := rfl
@[simp, grind =] lemma truthSetMdP_nu (x : V) (φ : Formula P V) : (nu x φ).truthSetMdP M env =
    Order.gfp (fun A ↦ M.fallible ∪ φ.truthSetMdP M (Function.update env x A)) := rfl
@[simp, grind =] lemma truthSetMdP_fixOp (op : FixOp) (x : V) (φ : Formula P V) :
    (fixOp op x φ).truthSetMdP M env = Order.fix (match op with | .mu => .mu | .nu => .nu)
      (fun A ↦ M.fallible ∪ φ.truthSetMdP M (Function.update env x A)) := by cases op <;> simp
@[simp, grind =] lemma truthSetMdP_modOp (op : ModOp) (φ : Formula P V) :
    (modOp op φ).truthSetMdP M env =
      match op with | .box => φ.box.truthSetMdP M env | .dia => φ.dia.truthSetMdP M env := by
  cases op <;> rfl
@[simp, grind =] lemma truthSetMdP_biimp (φ ψ : Formula P V) :
    (φ.biimp ψ).truthSetMdP M env =
      (φ.imp ψ).truthSetMdP M env ∩ (ψ.imp φ).truthSetMdP M env := rfl
end TruthSetMdPSimp

private def evalSem (M : CKModel P) [DecidableEq V] (mdp : Bool) :
    (V → Set M.W) → Formula P V → Set M.W
  | _, .prop p => M.val p
  | env, .var x => env x
  | _, .bot => M.fallible
  | _, .top => Set.univ
  | env, .neg φ => {w | ∀ v, M.le w v → v ∈ evalSem M mdp env φ → mdp = true ∧ v ∈ M.fallible}
  | env, .and φ ψ => evalSem M mdp env φ ∩ evalSem M mdp env ψ
  | env, .or φ ψ => evalSem M mdp env φ ∪ evalSem M mdp env ψ
  | env, .imp φ ψ => {w | ∀ v, M.le w v → v ∈ evalSem M mdp env φ → v ∈ evalSem M mdp env ψ}
  | env, .box φ => {w | ∀ v u, M.le w v → (v, u) ∈ M.rel → u ∈ evalSem M mdp env φ}
  | env, .dia φ => {w | ∀ v, M.le w v →
      (mdp = true ∧ v ∈ M.fallible) ∨ ∃ u, (v, u) ∈ M.rel ∧ u ∈ evalSem M mdp env φ}
  | env, .mu x φ => Order.lfp (fun A ↦
      {w | mdp = true ∧ w ∈ M.fallible} ∪ evalSem M mdp (Function.update env x A) φ)
  | env, .nu x φ => Order.gfp (fun A ↦
      {w | mdp = true ∧ w ∈ M.fallible} ∪ evalSem M mdp (Function.update env x A) φ)

private lemma truthSet_eq_evalSem (M : CKModel P) [DecidableEq V]
    (env : V → Set M.W) (φ : Formula P V) : φ.truthSet M env = evalSem M false env φ := by
  induction φ generalizing env with
  | prop _ | var _ | bot | top => rfl
  | neg _ ih | box _ ih | dia _ ih => simp [evalSem, ih env]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [evalSem, ih₁ env, ih₂ env]
  | mu x _ ih =>
      simp only [truthSet_mu, evalSem, Bool.false_eq_true, false_and, Set.ofPred_false,
        Set.empty_union]; congr 1; funext A; exact ih _
  | nu x _ ih =>
      simp only [truthSet_nu, evalSem, Bool.false_eq_true, false_and, Set.ofPred_false,
        Set.empty_union]; congr 1; funext A; exact ih _

private lemma truthSetMdP_eq_evalSem (M : CKModel P) [DecidableEq V]
    (env : V → Set M.W) (φ : Formula P V) : φ.truthSetMdP M env = evalSem M true env φ := by
  induction φ generalizing env with
  | prop _ | var _ | bot | top => rfl
  | neg _ ih | box _ ih | dia _ ih => simp [evalSem, ih env]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [evalSem, ih₁ env, ih₂ env]
  | mu x _ ih =>
      simp only [truthSetMdP_mu, evalSem, true_and, Set.ofPred_mem_eq]
      congr 1; funext A; congr 1; exact ih _
  | nu x _ ih =>
      simp only [truthSetMdP_nu, evalSem, true_and, Set.ofPred_mem_eq]
      congr 1; funext A; congr 1; exact ih _

/-- When `M.fallible = ∅`, literal and Mendler--de Paiva semantics coincide. -/
theorem truthSet_eq_truthSetMdP_of_fallible_eq_empty {M : CKModel P} [DecidableEq V]
    (hbot : M.fallible = ∅) (env : V → Set M.W) (φ : Formula P V) :
    φ.truthSet M env = φ.truthSetMdP M env := by
  induction φ generalizing env with
  | prop _ | var _ | bot | top => simp
  | neg _ ih | box _ ih | dia _ ih => simp [hbot, ih env]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁ env, ih₂ env]
  | mu x _ ih =>
      simp only [truthSet_mu, truthSetMdP_mu, hbot, Set.empty_union]
      congr 1; funext A; exact ih _
  | nu x _ ih =>
      simp only [truthSet_nu, truthSetMdP_nu, hbot, Set.empty_union]
      congr 1; funext A; exact ih _

private lemma evalSem_congr (M : CKModel P) [DecidableEq V] (mdp : Bool)
    {env₁ env₂ : V → Set M.W} {φ : Formula P V} (h : ∀ y ∈ φ.freeVars, env₁ y = env₂ y) :
    evalSem M mdp env₁ φ = evalSem M mdp env₂ φ := by
  induction φ generalizing env₁ env₂ with
  | prop _ | bot | top => rfl
  | var x => exact h x (by simp)
  | neg _ ih | box _ ih | dia _ ih => simp only [evalSem]; simp [ih h]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
      simp only [evalSem]
      rw [ih₁ fun y hy ↦ h y (by simp [hy]), ih₂ fun y hy ↦ h y (by simp [hy])]
  | mu x _ ih | nu x _ ih =>
      simp only [evalSem]; congr 1; funext A; congr 1
      exact ih fun y hy ↦ by
        by_cases hyx : y = x
        · simp [hyx]
        · simp [hyx, h y (by simp [hyx, hy])]

/-- Literal semantics depends only on `env` at free variables of `φ`. -/
theorem truthSet_congr (M : CKModel P) [DecidableEq V] {env₁ env₂ : V → Set M.W}
    {φ : Formula P V} (h : ∀ y ∈ φ.freeVars, env₁ y = env₂ y) :
    φ.truthSet M env₁ = φ.truthSet M env₂ := by
  rw [truthSet_eq_evalSem, truthSet_eq_evalSem]; exact evalSem_congr M false h

/-- Mendler--de Paiva semantics depends only on `env` at free variables of `φ`. -/
theorem truthSetMdP_congr (M : CKModel P) [DecidableEq V] {env₁ env₂ : V → Set M.W}
    {φ : Formula P V} (h : ∀ y ∈ φ.freeVars, env₁ y = env₂ y) :
    φ.truthSetMdP M env₁ = φ.truthSetMdP M env₂ := by
  rw [truthSetMdP_eq_evalSem, truthSetMdP_eq_evalSem]; exact evalSem_congr M true h

/-! ### Polarity Monotonicity, Unfolding, and Induction Rules -/

private lemma evalSem_mono_anti (M : CKModel P) [DecidableEq V] (mdp : Bool)
    (x : V) (φ : Formula P V) :
    (OccursPos x φ → ∀ env A B, A ⊆ B →
      evalSem M mdp (Function.update env x A) φ ⊆ evalSem M mdp (Function.update env x B) φ) ∧
    (OccursNeg x φ → ∀ env A B, A ⊆ B →
      evalSem M mdp (Function.update env x B) φ ⊆ evalSem M mdp (Function.update env x A) φ) := by
  induction φ with
  | prop _ | bot | top => simp [evalSem]
  | var y =>
      refine ⟨fun _ env A B hAB ↦ ?_, fun hy env A B _ ↦ ?_⟩
      · by_cases hy : y = x
        · subst hy; simpa [evalSem] using hAB
        · simp [evalSem, hy]
      · simp only [occursNeg_var] at hy; simp [evalSem, hy]
  | neg _ ih =>
      simp only [occursPos_neg, occursNeg_neg, evalSem]
      exact ⟨fun h env A B hAB _ hw v hle hv ↦ hw v hle (ih.2 h env A B hAB hv),
        fun h env A B hAB _ hw v hle hv ↦ hw v hle (ih.1 h env A B hAB hv)⟩
  | and _ _ ih₁ ih₂ =>
      simp only [occursPos_and, occursNeg_and, evalSem]
      exact ⟨fun ⟨h₁, h₂⟩ env A B hAB ↦
          Set.inter_subset_inter (ih₁.1 h₁ env A B hAB) (ih₂.1 h₂ env A B hAB),
        fun ⟨h₁, h₂⟩ env A B hAB ↦
          Set.inter_subset_inter (ih₁.2 h₁ env A B hAB) (ih₂.2 h₂ env A B hAB)⟩
  | or _ _ ih₁ ih₂ =>
      simp only [occursPos_or, occursNeg_or, evalSem]
      exact ⟨fun ⟨h₁, h₂⟩ env A B hAB ↦
          Set.union_subset_union (ih₁.1 h₁ env A B hAB) (ih₂.1 h₂ env A B hAB),
        fun ⟨h₁, h₂⟩ env A B hAB ↦
          Set.union_subset_union (ih₁.2 h₁ env A B hAB) (ih₂.2 h₂ env A B hAB)⟩
  | imp _ _ ih₁ ih₂ =>
      simp only [occursPos_imp, occursNeg_imp, evalSem]
      exact ⟨fun ⟨h₁, h₂⟩ env A B hAB _ hw v hle hv ↦
          ih₂.1 h₂ env A B hAB (hw v hle (ih₁.2 h₁ env A B hAB hv)),
        fun ⟨h₁, h₂⟩ env A B hAB _ hw v hle hv ↦
          ih₂.2 h₂ env A B hAB (hw v hle (ih₁.1 h₁ env A B hAB hv))⟩
  | box _ ih =>
      simp only [occursPos_box, occursNeg_box, evalSem]
      exact ⟨fun h env A B hAB _ hw v u hle hr ↦ ih.1 h env A B hAB (hw v u hle hr),
        fun h env A B hAB _ hw v u hle hr ↦ ih.2 h env A B hAB (hw v u hle hr)⟩
  | dia _ ih =>
      simp only [occursPos_dia, occursNeg_dia, evalSem]
      exact ⟨fun h env A B hAB _ hw v hle ↦
          (hw v hle).imp_right fun ⟨u, hr, hu⟩ ↦ ⟨u, hr, ih.1 h env A B hAB hu⟩,
        fun h env A B hAB _ hw v hle ↦
          (hw v hle).imp_right fun ⟨u, hr, hu⟩ ↦ ⟨u, hr, ih.2 h env A B hAB hu⟩⟩
  | mu y _ ih =>
      simp only [occursPos_mu, occursNeg_mu, evalSem]
      constructor
      · intro hy env A B hAB
        rcases hy with rfl | hpos
        · simp [Function.update_idem]
        · by_cases hyx : y = x
          · subst hyx; simp [Function.update_idem]
          · refine Order.lfp_mono fun C ↦ Set.union_subset_union_right _ ?_
            rw [Function.update_comm (Ne.symm hyx), Function.update_comm (Ne.symm hyx)]
            exact ih.1 hpos _ _ _ hAB
      · intro hy env A B hAB
        rcases hy with rfl | hneg
        · simp [Function.update_idem]
        · by_cases hyx : y = x
          · subst hyx; simp [Function.update_idem]
          · refine Order.lfp_mono fun C ↦ Set.union_subset_union_right _ ?_
            rw [Function.update_comm (Ne.symm hyx), Function.update_comm (Ne.symm hyx)]
            exact ih.2 hneg _ _ _ hAB
  | nu y _ ih =>
      simp only [occursPos_nu, occursNeg_nu, evalSem]
      constructor
      · intro hy env A B hAB
        rcases hy with rfl | hpos
        · simp [Function.update_idem]
        · by_cases hyx : y = x
          · subst hyx; simp [Function.update_idem]
          · refine Order.gfp_mono fun C ↦ Set.union_subset_union_right _ ?_
            rw [Function.update_comm (Ne.symm hyx), Function.update_comm (Ne.symm hyx)]
            exact ih.1 hpos _ _ _ hAB
      · intro hy env A B hAB
        rcases hy with rfl | hneg
        · simp [Function.update_idem]
        · by_cases hyx : y = x
          · subst hyx; simp [Function.update_idem]
          · refine Order.gfp_mono fun C ↦ Set.union_subset_union_right _ ?_
            rw [Function.update_comm (Ne.symm hyx), Function.update_comm (Ne.symm hyx)]
            exact ih.2 hneg _ _ _ hAB

/-- Monotonicity of `truthSet` in positive variable `x`. -/
theorem truthSet_mono_of_occursPos (M : CKModel P) [DecidableEq V] (env : V → Set M.W)
    {x : V} {φ : Formula P V} (hpos : OccursPos x φ) {A B : Set M.W} (hAB : A ⊆ B) :
    φ.truthSet M (Function.update env x A) ⊆ φ.truthSet M (Function.update env x B) := by
  rw [truthSet_eq_evalSem, truthSet_eq_evalSem]
  exact (evalSem_mono_anti M false x φ).1 hpos env A B hAB

/-- Antitonicity of `truthSet` in negative variable `x`. -/
theorem truthSet_anti_of_occursNeg (M : CKModel P) [DecidableEq V] (env : V → Set M.W)
    {x : V} {φ : Formula P V} (hneg : OccursNeg x φ) {A B : Set M.W} (hAB : A ⊆ B) :
    φ.truthSet M (Function.update env x B) ⊆ φ.truthSet M (Function.update env x A) := by
  rw [truthSet_eq_evalSem, truthSet_eq_evalSem]
  exact (evalSem_mono_anti M false x φ).2 hneg env A B hAB

/-- `Monotone` form of positive-occurrence monotonicity for `truthSet`. -/
theorem truthSet_monotone_of_occursPos (M : CKModel P) [DecidableEq V] (env : V → Set M.W)
    {x : V} {φ : Formula P V} (hpos : OccursPos x φ) :
    Monotone (fun A ↦ φ.truthSet M (Function.update env x A)) :=
  fun _ _ hAB ↦ truthSet_mono_of_occursPos M env hpos hAB

/-- `Antitone` form of negative-occurrence antitonicity for `truthSet`. -/
theorem truthSet_antitone_of_occursNeg (M : CKModel P) [DecidableEq V] (env : V → Set M.W)
    {x : V} {φ : Formula P V} (hneg : OccursNeg x φ) :
    Antitone (fun A ↦ φ.truthSet M (Function.update env x A)) :=
  fun _ _ hAB ↦ truthSet_anti_of_occursNeg M env hneg hAB

/-- Monotonicity of `truthSetMdP` in positive variable `x`. -/
theorem truthSetMdP_mono_of_occursPos (M : CKModel P) [DecidableEq V] (env : V → Set M.W)
    {x : V} {φ : Formula P V} (hpos : OccursPos x φ) {A B : Set M.W} (hAB : A ⊆ B) :
    φ.truthSetMdP M (Function.update env x A) ⊆ φ.truthSetMdP M (Function.update env x B) := by
  rw [truthSetMdP_eq_evalSem, truthSetMdP_eq_evalSem]
  exact (evalSem_mono_anti M true x φ).1 hpos env A B hAB

/-- Antitonicity of `truthSetMdP` in negative variable `x`. -/
theorem truthSetMdP_anti_of_occursNeg (M : CKModel P) [DecidableEq V] (env : V → Set M.W)
    {x : V} {φ : Formula P V} (hneg : OccursNeg x φ) {A B : Set M.W} (hAB : A ⊆ B) :
    φ.truthSetMdP M (Function.update env x B) ⊆ φ.truthSetMdP M (Function.update env x A) := by
  rw [truthSetMdP_eq_evalSem, truthSetMdP_eq_evalSem]
  exact (evalSem_mono_anti M true x φ).2 hneg env A B hAB

/-- `Monotone` form of positive-occurrence monotonicity for `truthSetMdP`. -/
theorem truthSetMdP_monotone_of_occursPos (M : CKModel P) [DecidableEq V] (env : V → Set M.W)
    {x : V} {φ : Formula P V} (hpos : OccursPos x φ) :
    Monotone (fun A ↦ φ.truthSetMdP M (Function.update env x A)) :=
  fun _ _ hAB ↦ truthSetMdP_mono_of_occursPos M env hpos hAB

/-- `Antitone` form of negative-occurrence antitonicity for `truthSetMdP`. -/
theorem truthSetMdP_antitone_of_occursNeg (M : CKModel P) [DecidableEq V] (env : V → Set M.W)
    {x : V} {φ : Formula P V} (hneg : OccursNeg x φ) :
    Antitone (fun A ↦ φ.truthSetMdP M (Function.update env x A)) :=
  fun _ _ hAB ↦ truthSetMdP_anti_of_occursNeg M env hneg hAB

/-- Monotonicity of `fun A ↦ M.fallible ∪ φ.truthSetMdP M (Function.update env x A)`. -/
theorem truthSetMdP_op_monotone_of_occursPos (M : CKModel P) [DecidableEq V] (env : V → Set M.W)
    {x : V} {φ : Formula P V} (hpos : OccursPos x φ) :
    Monotone (fun A ↦ M.fallible ∪ φ.truthSetMdP M (Function.update env x A)) :=
  fun _ _ hAB ↦
    Set.union_subset_union_right M.fallible (truthSetMdP_mono_of_occursPos M env hpos hAB)

/-- Fixed-point unfolding for `μ` under literal semantics. -/
theorem truthSet_mu_unfold (M : CKModel P) [DecidableEq V] (env : V → Set M.W)
    {x : V} {φ : Formula P V} (hpos : OccursPos x φ) :
    (mu x φ).truthSet M env = φ.truthSet M (Function.update env x ((mu x φ).truthSet M env)) :=
  (Order.apply_lfp (truthSet_monotone_of_occursPos M env hpos)).symm

/-- Fixed-point unfolding for `ν` under literal semantics. -/
theorem truthSet_nu_unfold (M : CKModel P) [DecidableEq V] (env : V → Set M.W)
    {x : V} {φ : Formula P V} (hpos : OccursPos x φ) :
    (nu x φ).truthSet M env = φ.truthSet M (Function.update env x ((nu x φ).truthSet M env)) :=
  (Order.apply_gfp (truthSet_monotone_of_occursPos M env hpos)).symm

/-- Fixed-point unfolding for `fixOp` under literal semantics. -/
theorem truthSet_fixOp_unfold (M : CKModel P) [DecidableEq V] (env : V → Set M.W)
    (op : FixOp) {x : V} {φ : Formula P V} (hpos : OccursPos x φ) :
    (fixOp op x φ).truthSet M env =
      φ.truthSet M (Function.update env x ((fixOp op x φ).truthSet M env)) := by
  cases op <;> [exact truthSet_mu_unfold M env hpos; exact truthSet_nu_unfold M env hpos]

/-- Pre-fixed point induction rule for `μ` under literal semantics. -/
theorem truthSet_mu_le (M : CKModel P) [DecidableEq V] (env : V → Set M.W)
    {x : V} {φ : Formula P V} {A : Set M.W}
    (hpre : φ.truthSet M (Function.update env x A) ⊆ A) : (mu x φ).truthSet M env ⊆ A :=
  Order.lfp_le hpre

/-- Universal lower-bound characterization of `μ` under literal semantics. -/
theorem truthSet_le_mu (M : CKModel P) [DecidableEq V] (env : V → Set M.W)
    {x : V} {φ : Formula P V} {A : Set M.W}
    (h : ∀ B : Set M.W, φ.truthSet M (Function.update env x B) ⊆ B → A ⊆ B) :
    A ⊆ (mu x φ).truthSet M env := Order.le_lfp h

/-- Post-fixed point coinduction rule for `ν` under literal semantics. -/
theorem truthSet_le_nu (M : CKModel P) [DecidableEq V] (env : V → Set M.W)
    {x : V} {φ : Formula P V} {A : Set M.W}
    (hpost : A ⊆ φ.truthSet M (Function.update env x A)) : A ⊆ (nu x φ).truthSet M env :=
  Order.le_gfp hpost

/-- Universal upper-bound characterization of `ν` under literal semantics. -/
theorem truthSet_nu_le (M : CKModel P) [DecidableEq V] (env : V → Set M.W)
    {x : V} {φ : Formula P V} {A : Set M.W}
    (h : ∀ B : Set M.W, B ⊆ φ.truthSet M (Function.update env x B) → B ⊆ A) :
    (nu x φ).truthSet M env ⊆ A := Order.gfp_le h

/-- Operator unfolding for `μ` under Mendler--de Paiva semantics. -/
theorem truthSetMdP_mu_unfold_union (M : CKModel P) [DecidableEq V] (env : V → Set M.W)
    {x : V} {φ : Formula P V} (hpos : OccursPos x φ) : (mu x φ).truthSetMdP M env =
      M.fallible ∪ φ.truthSetMdP M (Function.update env x ((mu x φ).truthSetMdP M env)) :=
  (Order.apply_lfp (truthSetMdP_op_monotone_of_occursPos M env hpos)).symm

/-- Operator unfolding for `ν` under Mendler--de Paiva semantics. -/
theorem truthSetMdP_nu_unfold_union (M : CKModel P) [DecidableEq V] (env : V → Set M.W)
    {x : V} {φ : Formula P V} (hpos : OccursPos x φ) : (nu x φ).truthSetMdP M env =
      M.fallible ∪ φ.truthSetMdP M (Function.update env x ((nu x φ).truthSetMdP M env)) :=
  (Order.apply_gfp (truthSetMdP_op_monotone_of_occursPos M env hpos)).symm

/-- Pre-fixed point induction rule for `μ` under Mendler--de Paiva semantics. -/
theorem truthSetMdP_mu_le (M : CKModel P) [DecidableEq V] (env : V → Set M.W)
    {x : V} {φ : Formula P V} {A : Set M.W} (hbot : M.fallible ⊆ A)
    (hpre : φ.truthSetMdP M (Function.update env x A) ⊆ A) :
    (mu x φ).truthSetMdP M env ⊆ A := Order.lfp_le (Set.union_subset hbot hpre)

/-- Universal lower-bound characterization of `μ` under Mendler--de Paiva semantics. -/
theorem truthSetMdP_le_mu (M : CKModel P) [DecidableEq V] (env : V → Set M.W)
    {x : V} {φ : Formula P V} {A : Set M.W}
    (h : ∀ B : Set M.W, M.fallible ⊆ B → φ.truthSetMdP M (Function.update env x B) ⊆ B → A ⊆ B) :
    A ⊆ (mu x φ).truthSetMdP M env :=
  Order.le_lfp fun B hB ↦ h B (Set.subset_union_left.trans hB) (Set.subset_union_right.trans hB)

/-- Post-fixed point coinduction rule for `ν` under Mendler--de Paiva semantics. -/
theorem truthSetMdP_le_nu (M : CKModel P) [DecidableEq V] (env : V → Set M.W)
    {x : V} {φ : Formula P V} {A : Set M.W}
    (hpost : A ⊆ φ.truthSetMdP M (Function.update env x A)) :
    A ⊆ (nu x φ).truthSetMdP M env := Order.le_gfp (hpost.trans Set.subset_union_right)

/-! ### Persistence, Admissibility, Substitution, and Renaming -/

private lemma lfp_isPersistent_of {M : CKModel P} {F : Set M.W → Set M.W}
    (hF : Monotone F) (hpers : ∀ A, M.IsPersistent A → M.IsPersistent (F A)) :
    M.IsPersistent (Order.lfp F) := by
  let L := Order.lfp F; let L' : Set M.W := {w | ∀ v, M.le w v → v ∈ L}
  have hL'sub : L' ⊆ L := fun w hw ↦ hw w (M.le_refl w)
  have hL'pers : M.IsPersistent L' := fun _ _ hle hw v hle' ↦ hw v (M.le_trans hle hle')
  have hFL'sub : F L' ⊆ L := (hF hL'sub).trans (Order.apply_lfp hF).le
  have hLsub' : L ⊆ L' := Order.lfp_le fun _ hw _ hle ↦ hFL'sub (hpers L' hL'pers hle hw)
  exact fun _ _ hle hw ↦ (hLsub' hw) _ hle

private lemma gfp_isPersistent_of {M : CKModel P} {F : Set M.W → Set M.W}
    (hF : Monotone F) (hpers : ∀ A, M.IsPersistent A → M.IsPersistent (F A)) :
    M.IsPersistent (Order.gfp F) := by
  let G := Order.gfp F; let G' : Set M.W := {v | ∃ w ∈ G, M.le w v}
  have hGsub' : G ⊆ G' := fun w hw ↦ ⟨w, hw, M.le_refl w⟩
  have hG'pers : M.IsPersistent G' := fun _ _ hle ⟨u, hu, hle'⟩ ↦ ⟨u, hu, M.le_trans hle' hle⟩
  have hGsubFG' : G ⊆ F G' := (Order.apply_gfp hF).symm.le.trans (hF hGsub')
  have hG'subG : G' ⊆ G := Order.le_gfp fun _ ⟨_, hu, hle⟩ ↦ hpers G' hG'pers hle (hGsubFG' hu)
  exact fun _ _ hle hw ↦ hG'subG ⟨_, hw, hle⟩

private lemma evalSem_isPersistent (M : CKModel P) [DecidableEq V] (mdp : Bool)
    {env : V → Set M.W} {φ : Formula P V} (hwf : φ.IsWf)
    (henv : ∀ y ∈ φ.freeVars, M.IsPersistent (env y)) : M.IsPersistent (evalSem M mdp env φ) := by
  induction φ generalizing env with
  | prop _ | bot | top => simp [evalSem]
  | var x => exact henv x (by simp)
  | neg _ _ | imp _ _ _ _ | dia _ _ => exact fun _ _ hle hw v hle' ↦ hw v (M.le_trans hle hle')
  | box _ _ => exact fun _ _ hle hw v u hle' ↦ hw v u (M.le_trans hle hle')
  | and ψ₁ ψ₂ ih₁ ih₂ =>
      have hwf' : ψ₁.IsWf ∧ ψ₂.IsWf := by simpa using hwf
      exact M.isPersistent_inter (ih₁ hwf'.1 fun y hy ↦ henv y (by simp [hy]))
        (ih₂ hwf'.2 fun y hy ↦ henv y (by simp [hy]))
  | or ψ₁ ψ₂ ih₁ ih₂ =>
      have hwf' : ψ₁.IsWf ∧ ψ₂.IsWf := by simpa using hwf
      exact M.isPersistent_union (ih₁ hwf'.1 fun y hy ↦ henv y (by simp [hy]))
        (ih₂ hwf'.2 fun y hy ↦ henv y (by simp [hy]))
  | mu x ψ ih =>
      have hwf' : OccursPos x ψ ∧ ψ.IsWf := by simpa using hwf
      have henv' : ∀ y ∈ ψ.freeVars.erase x, M.IsPersistent (env y) :=
        fun y hy ↦ henv y (by simpa using hy)
      refine lfp_isPersistent_of (fun _ _ hAB ↦ Set.union_subset_union_right _
        ((evalSem_mono_anti M mdp x ψ).1 hwf'.1 env _ _ hAB)) fun _ hA ↦ M.isPersistent_union
          (fun _ _ hle ⟨hm, hf⟩ ↦ ⟨hm, M.fallible_closed_le hle hf⟩)
          (ih hwf'.2 (CKModel.update_isPersistent henv' hA))
  | nu x ψ ih =>
      have hwf' : OccursPos x ψ ∧ ψ.IsWf := by simpa using hwf
      have henv' : ∀ y ∈ ψ.freeVars.erase x, M.IsPersistent (env y) :=
        fun y hy ↦ henv y (by simpa using hy)
      refine gfp_isPersistent_of (fun _ _ hAB ↦ Set.union_subset_union_right _
        ((evalSem_mono_anti M mdp x ψ).1 hwf'.1 env _ _ hAB)) fun _ hA ↦ M.isPersistent_union
          (fun _ _ hle ⟨hm, hf⟩ ↦ ⟨hm, M.fallible_closed_le hle hf⟩)
          (ih hwf'.2 (CKModel.update_isPersistent henv' hA))

/-- Well-formed formulas in persistent environments have persistent literal truth sets. -/
theorem truthSet_isPersistent (M : CKModel P) [DecidableEq V] {env : V → Set M.W}
    {φ : Formula P V} (hwf : φ.IsWf) (henv : ∀ y ∈ φ.freeVars, M.IsPersistent (env y)) :
    M.IsPersistent (φ.truthSet M env) := by
  rw [truthSet_eq_evalSem]; exact evalSem_isPersistent M false hwf henv

/-- Closed well-formed formulas have persistent literal truth sets. -/
theorem truthSet_isPersistent_of_isClosed (M : CKModel P) [DecidableEq V] (env : V → Set M.W)
    {φ : Formula P V} (hwf : φ.IsWf) (hc : φ.IsClosed) : M.IsPersistent (φ.truthSet M env) :=
  truthSet_isPersistent M hwf fun y hy ↦ by rw [(isClosed_iff φ).1 hc] at hy; simp at hy

/-- Well-formed formulas in persistent environments have persistent MdP truth sets. -/
theorem truthSetMdP_isPersistent (M : CKModel P) [DecidableEq V] {env : V → Set M.W}
    {φ : Formula P V} (hwf : φ.IsWf) (henv : ∀ y ∈ φ.freeVars, M.IsPersistent (env y)) :
    M.IsPersistent (φ.truthSetMdP M env) := by
  rw [truthSetMdP_eq_evalSem]; exact evalSem_isPersistent M true hwf henv

/-- Under Mendler--de Paiva semantics, every fallible world satisfies every formula. -/
theorem fallible_subset_truthSetMdP (M : CKModel P) [DecidableEq V] {env : V → Set M.W}
    {φ : Formula P V} (henv : ∀ y ∈ φ.freeVars, M.fallible ⊆ env y) :
    M.fallible ⊆ φ.truthSetMdP M env := by
  induction φ generalizing env with
  | prop p => exact M.fallible_subset_val p
  | var x => exact henv x (by simp)
  | bot => exact Set.Subset.rfl
  | top => exact Set.subset_univ _
  | neg _ _ => exact fun _ hw v hle _ ↦ M.fallible_closed_le hle hw
  | and _ _ ih₁ ih₂ =>
      exact Set.subset_inter (ih₁ fun y hy ↦ henv y (by simp [hy]))
        (ih₂ fun y hy ↦ henv y (by simp [hy]))
  | or _ _ ih₁ ih₂ =>
      exact (ih₁ fun y hy ↦ henv y (by simp [hy])).trans Set.subset_union_left
  | imp _ _ _ ih₂ =>
      exact fun _ hw v hle _ ↦ ih₂ (fun y hy ↦ henv y (by simp [hy])) (M.fallible_closed_le hle hw)
  | box _ ih =>
      exact fun _ hw v u hle hr ↦ ih henv (M.fallible_closed_rel hr (M.fallible_closed_le hle hw))
  | dia _ _ => exact fun _ hw v hle ↦ Or.inl (M.fallible_closed_le hle hw)
  | mu _ _ _ => exact Order.le_lfp fun _ hB ↦ Set.subset_union_left.trans hB
  | nu _ _ _ => exact Order.le_gfp Set.subset_union_left

/-- Admissibility preservation under Mendler--de Paiva semantics. -/
theorem truthSetMdP_isMdPAdmissible (M : CKModel P) [DecidableEq V] {env : V → Set M.W}
    {φ : Formula P V} (hwf : φ.IsWf) (henv : ∀ y ∈ φ.freeVars, M.IsMdPAdmissible (env y)) :
    M.IsMdPAdmissible (φ.truthSetMdP M env) :=
  ⟨truthSetMdP_isPersistent M hwf fun y hy ↦ (henv y hy).1,
   fallible_subset_truthSetMdP M fun y hy ↦ (henv y hy).2⟩

/-- Closed well-formed formulas yield `IsMdPAdmissible` Mendler--de Paiva truth sets. -/
theorem truthSetMdP_isMdPAdmissible_of_isClosed (M : CKModel P) [DecidableEq V] (env : V → Set M.W)
    {φ : Formula P V} (hwf : φ.IsWf) (hc : φ.IsClosed) :
    M.IsMdPAdmissible (φ.truthSetMdP M env) :=
  truthSetMdP_isMdPAdmissible M hwf fun y hy ↦ by rw [(isClosed_iff φ).1 hc] at hy; simp at hy

/-- Pure fixed-point unfolding for `μ` under Mendler--de Paiva semantics. -/
theorem truthSetMdP_mu_unfold (M : CKModel P) [DecidableEq V] (env : V → Set M.W)
    {x : V} {φ : Formula P V} (hpos : OccursPos x φ)
    (henv : ∀ y ∈ (mu x φ).freeVars, M.fallible ⊆ env y) :
    (mu x φ).truthSetMdP M env =
      φ.truthSetMdP M (Function.update env x ((mu x φ).truthSetMdP M env)) := by
  have hsub := fallible_subset_truthSetMdP M henv
  have hsub' : M.fallible ⊆ φ.truthSetMdP M (Function.update env x ((mu x φ).truthSetMdP M env)) :=
    fallible_subset_truthSetMdP M fun y hy ↦ by
      by_cases hyx : y = x
      · subst hyx; simpa using hsub
      · simpa [hyx] using henv y (by simp [hyx, hy])
  conv_lhs => rw [truthSetMdP_mu_unfold_union M env hpos, Set.union_eq_self_of_subset_left hsub']

/-- Pure fixed-point unfolding for `ν` under Mendler--de Paiva semantics. -/
theorem truthSetMdP_nu_unfold (M : CKModel P) [DecidableEq V] (env : V → Set M.W)
    {x : V} {φ : Formula P V} (hpos : OccursPos x φ)
    (henv : ∀ y ∈ (nu x φ).freeVars, M.fallible ⊆ env y) :
    (nu x φ).truthSetMdP M env =
      φ.truthSetMdP M (Function.update env x ((nu x φ).truthSetMdP M env)) := by
  have hsub := fallible_subset_truthSetMdP M henv
  have hsub' : M.fallible ⊆ φ.truthSetMdP M (Function.update env x ((nu x φ).truthSetMdP M env)) :=
    fallible_subset_truthSetMdP M fun y hy ↦ by
      by_cases hyx : y = x
      · subst hyx; simpa using hsub
      · simpa [hyx] using henv y (by simp [hyx, hy])
  conv_lhs => rw [truthSetMdP_nu_unfold_union M env hpos, Set.union_eq_self_of_subset_left hsub']

/-- Upper-bound characterization of `ν` under Mendler--de Paiva semantics. -/
theorem truthSetMdP_nu_le (M : CKModel P) [DecidableEq V] (env : V → Set M.W)
    {x : V} {φ : Formula P V} {A : Set M.W}
    (hpos : OccursPos x φ) (henv : ∀ y ∈ (nu x φ).freeVars, M.fallible ⊆ env y)
    (h : ∀ B : Set M.W, M.fallible ⊆ B → B ⊆ φ.truthSetMdP M (Function.update env x B) → B ⊆ A) :
    (nu x φ).truthSetMdP M env ⊆ A := by
  refine Order.gfp_le fun B hB ↦ ?_
  have hbotφ : M.fallible ⊆ φ.truthSetMdP M (Function.update env x (M.fallible ∪ B)) :=
    fallible_subset_truthSetMdP M fun y hy ↦ by
      by_cases hyx : y = x
      · subst hyx; simp
      · simpa [hyx] using henv y (by simp [hyx, hy])
  have hmono := truthSetMdP_mono_of_occursPos M env hpos
    (Set.subset_union_right (s := M.fallible) (t := B))
  exact Set.subset_union_right.trans
    (h (M.fallible ∪ B) Set.subset_union_left
      (Set.union_subset hbotφ (hB.trans (Set.union_subset hbotφ hmono))))

private lemma evalSem_subst (M : CKModel P) [DecidableEq V] (mdp : Bool) (env : V → Set M.W)
    {x : V} {θ φ : Formula P V} (hdisj : Disjoint φ.boundVars θ.freeVars) :
    evalSem M mdp env (subst x θ φ) =
      evalSem M mdp (Function.update env x (evalSem M mdp env θ)) φ := by
  induction φ generalizing env with
  | prop _ | bot | top => rfl
  | var y => by_cases hy : y = x <;> simp [evalSem, hy]
  | neg _ ih | box _ ih | dia _ ih => simp only [subst, evalSem]; simp [ih env hdisj]
  | and φ₁ φ₂ ih₁ ih₂ | or φ₁ φ₂ ih₁ ih₂ | imp φ₁ φ₂ ih₁ ih₂ =>
      have hdisj₁ : Disjoint φ₁.boundVars θ.freeVars :=
        Disjoint.mono_left (fun z hz ↦ by simp [hz]) hdisj
      have hdisj₂ : Disjoint φ₂.boundVars θ.freeVars :=
        Disjoint.mono_left (fun z hz ↦ by simp [hz]) hdisj
      simp only [subst, evalSem]; rw [ih₁ env hdisj₁, ih₂ env hdisj₂]
  | mu y ψ ih | nu y ψ ih =>
      have hny : y ∉ θ.freeVars := Finset.disjoint_left.1 hdisj (by simp)
      have hdisj' : Disjoint ψ.boundVars θ.freeVars :=
        Disjoint.mono_left (fun z hz ↦ by simp [hz]) hdisj
      by_cases hy : y = x
      · subst hy; simp [evalSem, Function.update_idem]
      · simp only [subst_mu_ne hy, subst_nu_ne hy, evalSem]
        congr 1; funext A; congr 1
        rw [ih (Function.update env y A) hdisj']
        have hθ : evalSem M mdp (Function.update env y A) θ = evalSem M mdp env θ :=
          evalSem_congr M mdp fun z hz ↦ by simp [show z ≠ y from fun h ↦ hny (h ▸ hz)]
        rw [hθ, Function.update_comm (Ne.symm hy)]

/-- Substitution lemma for literal semantics under bound/free disjointness. -/
theorem truthSet_subst (M : CKModel P) [DecidableEq V] (env : V → Set M.W)
    {x : V} {θ φ : Formula P V} (hdisj : Disjoint φ.boundVars θ.freeVars) :
    (subst x θ φ).truthSet M env = φ.truthSet M (Function.update env x (θ.truthSet M env)) := by
  simp only [truthSet_eq_evalSem]; exact evalSem_subst M false env hdisj

/-- Substitution lemma for literal semantics when `θ` is closed. -/
theorem truthSet_subst_of_isClosed (M : CKModel P) [DecidableEq V] (env : V → Set M.W)
    {x : V} {θ φ : Formula P V} (hc : θ.IsClosed) :
    (subst x θ φ).truthSet M env = φ.truthSet M (Function.update env x (θ.truthSet M env)) :=
  truthSet_subst M env (by rw [(isClosed_iff θ).1 hc]; exact Finset.disjoint_empty_right _)

/-- Substitution lemma for Mendler--de Paiva semantics under bound/free disjointness. -/
theorem truthSetMdP_subst (M : CKModel P) [DecidableEq V] (env : V → Set M.W)
    {x : V} {θ φ : Formula P V} (hdisj : Disjoint φ.boundVars θ.freeVars) :
    (subst x θ φ).truthSetMdP M env =
      φ.truthSetMdP M (Function.update env x (θ.truthSetMdP M env)) := by
  simp only [truthSetMdP_eq_evalSem]; exact evalSem_subst M true env hdisj

/-- Substitution lemma for Mendler--de Paiva semantics when `θ` is closed. -/
theorem truthSetMdP_subst_of_isClosed (M : CKModel P) [DecidableEq V] (env : V → Set M.W)
    {x : V} {θ φ : Formula P V} (hc : θ.IsClosed) :
    (subst x θ φ).truthSetMdP M env =
      φ.truthSetMdP M (Function.update env x (θ.truthSetMdP M env)) :=
  truthSetMdP_subst M env (by rw [(isClosed_iff θ).1 hc]; exact Finset.disjoint_empty_right _)

private lemma evalSem_mapProp (f : P → Q) (M : CKModel Q) [DecidableEq V] (mdp : Bool)
    (env : V → Set M.W) (φ : Formula P V) :
    evalSem M mdp env (φ.mapProp f) = evalSem (M.comap f) mdp env φ := by
  induction φ generalizing env with
  | prop _ | var _ | bot | top => rfl
  | neg ψ ih =>
      change evalSem M mdp env (ψ.mapProp f).neg = evalSem (M.comap f) mdp env ψ.neg
      dsimp only [evalSem, CKModel.comap]; rw [ih env]; rfl
  | box ψ ih =>
      change evalSem M mdp env (ψ.mapProp f).box = evalSem (M.comap f) mdp env ψ.box
      dsimp only [evalSem, CKModel.comap]; rw [ih env]; rfl
  | dia ψ ih =>
      change evalSem M mdp env (ψ.mapProp f).dia = evalSem (M.comap f) mdp env ψ.dia
      dsimp only [evalSem, CKModel.comap]; rw [ih env]; rfl
  | and ψ θ ih₁ ih₂ =>
      change evalSem M mdp env ((ψ.mapProp f).and (θ.mapProp f)) =
        evalSem (M.comap f) mdp env (ψ.and θ)
      dsimp only [evalSem]; rw [ih₁ env, ih₂ env]; rfl
  | or ψ θ ih₁ ih₂ =>
      change evalSem M mdp env ((ψ.mapProp f).or (θ.mapProp f)) =
        evalSem (M.comap f) mdp env (ψ.or θ)
      dsimp only [evalSem]; rw [ih₁ env, ih₂ env]; rfl
  | imp ψ θ ih₁ ih₂ =>
      change evalSem M mdp env ((ψ.mapProp f).imp (θ.mapProp f)) =
        evalSem (M.comap f) mdp env (ψ.imp θ)
      dsimp only [evalSem, CKModel.comap]; rw [ih₁ env, ih₂ env]; rfl
  | mu x ψ ih =>
      change evalSem M mdp env (.mu x (ψ.mapProp f)) = evalSem (M.comap f) mdp env (.mu x ψ)
      dsimp only [evalSem, CKModel.comap]; congr 1; funext A; congr 1; exact ih _
  | nu x ψ ih =>
      change evalSem M mdp env (.nu x (ψ.mapProp f)) = evalSem (M.comap f) mdp env (.nu x ψ)
      dsimp only [evalSem, CKModel.comap]; congr 1; funext A; congr 1; exact ih _

/-- Proposition renaming commutes with literal semantics via `CKModel.comap`. -/
theorem truthSet_mapProp (f : P → Q) (M : CKModel Q) [DecidableEq V]
    (env : V → Set M.W) (φ : Formula P V) :
    (φ.mapProp f).truthSet M env = φ.truthSet (M.comap f) env :=
  (truthSet_eq_evalSem M env (φ.mapProp f)).trans
    ((evalSem_mapProp f M false env φ).trans (truthSet_eq_evalSem (M.comap f) env φ).symm)

/-- Proposition renaming commutes with Mendler--de Paiva semantics via `CKModel.comap`. -/
theorem truthSetMdP_mapProp (f : P → Q) (M : CKModel Q) [DecidableEq V]
    (env : V → Set M.W) (φ : Formula P V) :
    (φ.mapProp f).truthSetMdP M env = φ.truthSetMdP (M.comap f) env :=
  (truthSetMdP_eq_evalSem M env (φ.mapProp f)).trans
    ((evalSem_mapProp f M true env φ).trans (truthSetMdP_eq_evalSem (M.comap f) env φ).symm)

end Formula

/-! ### Ordinal Approximants and Stabilization -/

section OrdinalApproximants

/-- Transfinite least-fixed-point approximant starting from `A₀`. -/
noncomputable def lfpApproxFrom {W : Type w} (F : Set W → Set W) (A₀ : Set W)
    (α : Ordinal.{w}) : Set W :=
  Ordinal.limitRecOn α A₀ (fun _ prev ↦ F prev) (fun l _ ih ↦ ⋃ β : Set.Iio l, ih β.1 β.2)

/-- Transfinite greatest-fixed-point approximant starting from `A₀`. -/
noncomputable def gfpApproxFrom {W : Type w} (F : Set W → Set W) (A₀ : Set W)
    (α : Ordinal.{w}) : Set W :=
  Ordinal.limitRecOn α A₀ (fun _ prev ↦ F prev) (fun l _ ih ↦ ⋂ β : Set.Iio l, ih β.1 β.2)

/-- Standard least-fixed-point approximant starting from `∅`. -/
noncomputable abbrev lfpApprox {W : Type w} (F : Set W → Set W) (α : Ordinal.{w}) : Set W :=
  lfpApproxFrom F ∅ α

/-- Standard greatest-fixed-point approximant starting from `Set.univ`. -/
noncomputable abbrev gfpApprox {W : Type w} (F : Set W → Set W) (α : Ordinal.{w}) : Set W :=
  gfpApproxFrom F Set.univ α

variable {W : Type w} (F : Set W → Set W) (A₀ : Set W)

@[simp, grind =] lemma lfpApproxFrom_zero : lfpApproxFrom F A₀ 0 = A₀ := by
  simp [lfpApproxFrom]
@[simp, grind =] lemma lfpApproxFrom_add_one (α : Ordinal.{w}) :
    lfpApproxFrom F A₀ (α + 1) = F (lfpApproxFrom F A₀ α) := by simp [lfpApproxFrom]
lemma lfpApproxFrom_limit {lam : Ordinal.{w}} (hlam : Order.IsSuccLimit lam) :
    lfpApproxFrom F A₀ lam = ⋃ α : Set.Iio lam, lfpApproxFrom F A₀ α.1 := by
  simp [lfpApproxFrom, hlam]

@[simp, grind =] lemma gfpApproxFrom_zero : gfpApproxFrom F A₀ 0 = A₀ := by
  simp [gfpApproxFrom]
@[simp, grind =] lemma gfpApproxFrom_add_one (α : Ordinal.{w}) :
    gfpApproxFrom F A₀ (α + 1) = F (gfpApproxFrom F A₀ α) := by simp [gfpApproxFrom]
lemma gfpApproxFrom_limit {lam : Ordinal.{w}} (hlam : Order.IsSuccLimit lam) :
    gfpApproxFrom F A₀ lam = ⋂ α : Set.Iio lam, gfpApproxFrom F A₀ α.1 := by
  simp [gfpApproxFrom, hlam]

lemma lfpApprox_zero : lfpApprox F 0 = ∅ := lfpApproxFrom_zero F ∅
lemma lfpApprox_add_one (α : Ordinal.{w}) : lfpApprox F (α + 1) = F (lfpApprox F α) :=
  lfpApproxFrom_add_one F ∅ α
lemma lfpApprox_limit {lam : Ordinal.{w}} (hlam : Order.IsSuccLimit lam) :
    lfpApprox F lam = ⋃ α : Set.Iio lam, lfpApprox F α.1 := lfpApproxFrom_limit F ∅ hlam

lemma gfpApprox_zero : gfpApprox F 0 = Set.univ := gfpApproxFrom_zero F Set.univ
lemma gfpApprox_add_one (α : Ordinal.{w}) : gfpApprox F (α + 1) = F (gfpApprox F α) :=
  gfpApproxFrom_add_one F Set.univ α
lemma gfpApprox_limit {lam : Ordinal.{w}} (hlam : Order.IsSuccLimit lam) :
    gfpApprox F lam = ⋂ α : Set.Iio lam, gfpApprox F α.1 := gfpApproxFrom_limit F Set.univ hlam

lemma mem_lfpApproxFrom_of_isSuccLimit {lam : Ordinal.{w}} (hlam : Order.IsSuccLimit lam)
    {w : W} : w ∈ lfpApproxFrom F A₀ lam ↔ ∃ α < lam, w ∈ lfpApproxFrom F A₀ α := by
  rw [lfpApproxFrom_limit F A₀ hlam, Set.mem_iUnion]
  exact ⟨fun ⟨⟨α, hα⟩, hw⟩ ↦ ⟨α, hα, hw⟩, fun ⟨α, hα, hw⟩ ↦ ⟨⟨α, hα⟩, hw⟩⟩
lemma mem_lfpApprox_of_isSuccLimit {lam : Ordinal.{w}} (hlam : Order.IsSuccLimit lam)
    {w : W} : w ∈ lfpApprox F lam ↔ ∃ α < lam, w ∈ lfpApprox F α :=
  mem_lfpApproxFrom_of_isSuccLimit F ∅ hlam
lemma mem_gfpApproxFrom_of_isSuccLimit {lam : Ordinal.{w}} (hlam : Order.IsSuccLimit lam)
    {w : W} : w ∈ gfpApproxFrom F A₀ lam ↔ ∀ α < lam, w ∈ gfpApproxFrom F A₀ α := by
  rw [gfpApproxFrom_limit F A₀ hlam, Set.mem_iInter]
  exact ⟨fun hw α hα ↦ hw ⟨α, hα⟩, fun hw ⟨α, hα⟩ ↦ hw α hα⟩
lemma notMem_gfpApproxFrom_of_isSuccLimit {lam : Ordinal.{w}} (hlam : Order.IsSuccLimit lam)
    {w : W} : w ∉ gfpApproxFrom F A₀ lam ↔ ∃ α < lam, w ∉ gfpApproxFrom F A₀ α := by
  rw [mem_gfpApproxFrom_of_isSuccLimit F A₀ hlam]; push Not; rfl
lemma notMem_gfpApprox_of_isSuccLimit {lam : Ordinal.{w}} (hlam : Order.IsSuccLimit lam)
    {w : W} : w ∉ gfpApprox F lam ↔ ∃ α < lam, w ∉ gfpApprox F α :=
  notMem_gfpApproxFrom_of_isSuccLimit F Set.univ hlam

variable {F A₀}

/-- Agreement between `lfpApproxFrom` and Mathlib's `OrdinalApprox.lfpApprox`. -/
theorem lfpApproxFrom_eq_ordinalApprox (hF : Monotone F) (hA₀ : A₀ ⊆ F A₀) (α : Ordinal.{w}) :
    lfpApproxFrom F A₀ α = OrdinalApprox.lfpApprox ⟨F, hF⟩ A₀ α := by
  induction α using Ordinal.limitRecOn with
  | zero => rw [lfpApproxFrom_zero, OrdinalApprox.lfpApprox_zero]
  | add_one α ih =>
      rw [lfpApproxFrom_add_one, OrdinalApprox.lfpApprox_add_one ⟨F, hF⟩ hA₀ α, ih]; rfl
  | limit lam hlam ih =>
      rw [lfpApproxFrom_limit F A₀ hlam, OrdinalApprox.lfpApprox_of_isSuccLimit ⟨F, hF⟩ hlam]
      ext w; simp only [Set.mem_iUnion, Set.iSup_eq_iUnion]
      exact exists_congr fun ⟨β, hβ⟩ ↦ by rw [ih β hβ]

/-- Agreement between `lfpApprox` and Mathlib's `OrdinalApprox.lfpApprox` from `⊥`. -/
theorem lfpApprox_eq_ordinalApprox (hF : Monotone F) (α : Ordinal.{w}) :
    lfpApprox F α = OrdinalApprox.lfpApprox ⟨F, hF⟩ ⊥ α :=
  lfpApproxFrom_eq_ordinalApprox hF (Set.empty_subset _) α

/-- Agreement between `gfpApproxFrom` and Mathlib's `OrdinalApprox.gfpApprox`. -/
theorem gfpApproxFrom_eq_ordinalApprox (hF : Monotone F) (hA₀ : F A₀ ⊆ A₀) (α : Ordinal.{w}) :
    gfpApproxFrom F A₀ α = OrdinalApprox.gfpApprox ⟨F, hF⟩ A₀ α := by
  induction α using Ordinal.limitRecOn with
  | zero => rw [gfpApproxFrom_zero, OrdinalApprox.gfpApprox_zero]
  | add_one α ih =>
      rw [gfpApproxFrom_add_one, OrdinalApprox.gfpApprox_add_one ⟨F, hF⟩ hA₀ α, ih]; rfl
  | limit lam hlam ih =>
      rw [gfpApproxFrom_limit F A₀ hlam, OrdinalApprox.gfpApprox_of_isSuccLimit ⟨F, hF⟩ hlam]
      ext w; simp only [Set.mem_iInter, Set.iInf_eq_iInter]
      exact forall_congr' fun ⟨β, hβ⟩ ↦ by rw [ih β hβ]

/-- Agreement between `gfpApprox` and Mathlib's `OrdinalApprox.gfpApprox` from `⊤`. -/
theorem gfpApprox_eq_ordinalApprox (hF : Monotone F) (α : Ordinal.{w}) :
    gfpApprox F α = OrdinalApprox.gfpApprox ⟨F, hF⟩ ⊤ α :=
  gfpApproxFrom_eq_ordinalApprox hF (Set.subset_univ _) α

/-- Monotonicity of `lfpApproxFrom` in the ordinal index when `A₀ ⊆ F A₀`. -/
theorem lfpApproxFrom_mono (hF : Monotone F) (hA₀ : A₀ ⊆ F A₀) :
    Monotone (lfpApproxFrom F A₀) := fun α β hαβ ↦ by
  rw [lfpApproxFrom_eq_ordinalApprox hF hA₀ α, lfpApproxFrom_eq_ordinalApprox hF hA₀ β]
  exact OrdinalApprox.lfpApprox_mono_right ⟨F, hF⟩ hαβ

/-- Monotonicity of `lfpApprox` in the ordinal index. -/
theorem lfpApprox_mono (hF : Monotone F) : Monotone (lfpApprox F) :=
  lfpApproxFrom_mono hF (Set.empty_subset _)

/-- Antitonicity of `gfpApproxFrom` in the ordinal index when `F A₀ ⊆ A₀`. -/
theorem gfpApproxFrom_anti (hF : Monotone F) (hA₀ : F A₀ ⊆ A₀) :
    Antitone (gfpApproxFrom F A₀) := fun α β hαβ ↦ by
  rw [gfpApproxFrom_eq_ordinalApprox hF hA₀ α, gfpApproxFrom_eq_ordinalApprox hF hA₀ β]
  exact OrdinalApprox.gfpApprox_anti_right ⟨F, hF⟩ hαβ

/-- Antitonicity of `gfpApprox` in the ordinal index. -/
theorem gfpApprox_anti (hF : Monotone F) : Antitone (gfpApprox F) :=
  gfpApproxFrom_anti hF (Set.subset_univ _)

/-- Every `lfpApproxFrom` stage is contained in `Order.lfp F` when `A₀ ⊆ Order.lfp F`. -/
theorem lfpApproxFrom_le_lfp (hF : Monotone F) (hle : A₀ ⊆ Order.lfp F) (α : Ordinal.{w}) :
    lfpApproxFrom F A₀ α ⊆ Order.lfp F := by
  induction α using Ordinal.limitRecOn with
  | zero => simpa using hle
  | add_one α ih => rw [lfpApproxFrom_add_one]; exact (hF ih).trans (Order.apply_lfp hF).le
  | limit lam hlam ih =>
      rw [lfpApproxFrom_limit F A₀ hlam]; exact Set.iUnion_subset fun ⟨β, hβ⟩ ↦ ih β hβ

/-- Every `lfpApprox` stage is contained in `Order.lfp F`. -/
theorem lfpApprox_le_lfp (hF : Monotone F) (α : Ordinal.{w}) : lfpApprox F α ⊆ Order.lfp F :=
  lfpApproxFrom_le_lfp hF (Set.empty_subset _) α

/-- `Order.gfp F` is contained in every `gfpApproxFrom` stage when `Order.gfp F ⊆ A₀`. -/
theorem gfp_le_gfpApproxFrom (hF : Monotone F) (hle : Order.gfp F ⊆ A₀) (α : Ordinal.{w}) :
    Order.gfp F ⊆ gfpApproxFrom F A₀ α := by
  induction α using Ordinal.limitRecOn with
  | zero => simpa using hle
  | add_one α ih => rw [gfpApproxFrom_add_one]; exact (Order.apply_gfp hF).symm.le.trans (hF ih)
  | limit lam hlam ih =>
      rw [gfpApproxFrom_limit F A₀ hlam]; exact Set.subset_iInter fun ⟨β, hβ⟩ ↦ ih β hβ

/-- `Order.gfp F` is contained in every `gfpApprox` stage. -/
theorem gfp_le_gfpApprox (hF : Monotone F) (α : Ordinal.{w}) : Order.gfp F ⊆ gfpApprox F α :=
  gfp_le_gfpApproxFrom hF (Set.subset_univ _) α

/-- Stabilization of `lfpApproxFrom` at the Hartogs ordinal of `Set W`. -/
theorem lfpApproxFrom_ord_eq_lfp (hF : Monotone F) (hA₀ : A₀ ⊆ F A₀) (hle : A₀ ⊆ Order.lfp F) :
    lfpApproxFrom F A₀ (Cardinal.ord (Order.succ (Cardinal.mk (Set W)))) = Order.lfp F := by
  apply le_antisymm (lfpApproxFrom_le_lfp hF hle _)
  have hmem := OrdinalApprox.lfpApprox_ord_mem_fixedPoint ⟨F, hF⟩ hA₀
  rw [← lfpApproxFrom_eq_ordinalApprox hF hA₀, Function.mem_fixedPoints_iff] at hmem
  exact Order.lfp_le hmem.le

/-- Stabilization of `lfpApprox` at the Hartogs ordinal of `Set W`. -/
theorem lfpApprox_ord_eq_lfp (hF : Monotone F) :
    lfpApprox F (Cardinal.ord (Order.succ (Cardinal.mk (Set W)))) = Order.lfp F :=
  lfpApproxFrom_ord_eq_lfp hF (Set.empty_subset _) (Set.empty_subset _)

/-- Stabilization of `gfpApprox` at the Hartogs ordinal of `Set W`. -/
theorem gfpApprox_ord_eq_gfp (hF : Monotone F) :
    gfpApprox F (Cardinal.ord (Order.succ (Cardinal.mk (Set W)))) = Order.gfp F := by
  rw [gfpApprox_eq_ordinalApprox hF]; exact OrdinalApprox.gfpApprox_ord_eq_gfp ⟨F, hF⟩

/-- Existence of a stabilizing ordinal for `lfpApproxFrom`. -/
theorem exists_lfpApproxFrom_eq_lfp (hF : Monotone F) (hA₀ : A₀ ⊆ F A₀)
    (hle : A₀ ⊆ Order.lfp F) : ∃ α : Ordinal.{w}, lfpApproxFrom F A₀ α = Order.lfp F :=
  ⟨_, lfpApproxFrom_ord_eq_lfp hF hA₀ hle⟩

/-- Existence of a stabilizing ordinal for `lfpApprox`. -/
theorem exists_lfpApprox_eq_lfp (hF : Monotone F) :
    ∃ α : Ordinal.{w}, lfpApprox F α = Order.lfp F := ⟨_, lfpApprox_ord_eq_lfp hF⟩

/-- Existence of a stabilizing ordinal for `gfpApprox`. -/
theorem exists_gfpApprox_eq_gfp (hF : Monotone F) :
    ∃ α : Ordinal.{w}, gfpApprox F α = Order.gfp F := ⟨_, gfpApprox_ord_eq_gfp hF⟩

lemma mem_lfp_iff_exists_lfpApproxFrom (hF : Monotone F) (hA₀ : A₀ ⊆ F A₀)
    (hle : A₀ ⊆ Order.lfp F) {w : W} :
    w ∈ Order.lfp F ↔ ∃ α : Ordinal.{w}, w ∈ lfpApproxFrom F A₀ α :=
  ⟨fun hw ↦ let ⟨α, hα⟩ := exists_lfpApproxFrom_eq_lfp hF hA₀ hle; ⟨α, hα ▸ hw⟩,
   fun ⟨α, hα⟩ ↦ lfpApproxFrom_le_lfp hF hle α hα⟩

lemma mem_lfp_iff_exists_lfpApprox (hF : Monotone F) {w : W} :
    w ∈ Order.lfp F ↔ ∃ α : Ordinal.{w}, w ∈ lfpApprox F α :=
  mem_lfp_iff_exists_lfpApproxFrom hF (Set.empty_subset _) (Set.empty_subset _)

lemma notMem_gfp_iff_exists_notMem_gfpApprox (hF : Monotone F) {w : W} :
    w ∉ Order.gfp F ↔ ∃ α : Ordinal.{w}, w ∉ gfpApprox F α :=
  ⟨fun hw ↦ let ⟨α, hα⟩ := exists_gfpApprox_eq_gfp hF; ⟨α, hα ▸ hw⟩,
   fun ⟨α, hα⟩ hw ↦ hα (gfp_le_gfpApprox hF α hw)⟩

/-- Preservation of persistence along `lfpApproxFrom`. -/
theorem lfpApproxFrom_isPersistent {P : Type u} {M : CKModel.{u, w} P}
    {F : Set M.W → Set M.W} {A₀ : Set M.W} (hA₀ : M.IsPersistent A₀)
    (hF : ∀ A, M.IsPersistent A → M.IsPersistent (F A)) (α : Ordinal.{w}) :
    M.IsPersistent (lfpApproxFrom F A₀ α) := by
  induction α using Ordinal.limitRecOn with
  | zero => simpa using hA₀
  | add_one α ih => rw [lfpApproxFrom_add_one]; exact hF _ ih
  | limit lam hlam ih =>
      rw [lfpApproxFrom_limit F A₀ hlam]; exact M.isPersistent_iUnion fun ⟨β, hβ⟩ ↦ ih β hβ

/-- Preservation of persistence along `gfpApproxFrom`. -/
theorem gfpApproxFrom_isPersistent {P : Type u} {M : CKModel.{u, w} P}
    {F : Set M.W → Set M.W} {A₀ : Set M.W} (hA₀ : M.IsPersistent A₀)
    (hF : ∀ A, M.IsPersistent A → M.IsPersistent (F A)) (α : Ordinal.{w}) :
    M.IsPersistent (gfpApproxFrom F A₀ α) := by
  induction α using Ordinal.limitRecOn with
  | zero => simpa using hA₀
  | add_one α ih => rw [gfpApproxFrom_add_one]; exact hF _ ih
  | limit lam hlam ih =>
      rw [gfpApproxFrom_limit F A₀ hlam]; exact M.isPersistent_iInter fun ⟨β, hβ⟩ ↦ ih β hβ

/-- Preservation of Mendler--de Paiva admissibility along `lfpApproxFrom`. -/
theorem lfpApproxFrom_isMdPAdmissible {P : Type u} {M : CKModel.{u, w} P}
    {F : Set M.W → Set M.W} {A₀ : Set M.W} (hA₀ : M.IsMdPAdmissible A₀)
    (hF : ∀ A, M.IsMdPAdmissible A → M.IsMdPAdmissible (F A)) (α : Ordinal.{w}) :
    M.IsMdPAdmissible (lfpApproxFrom F A₀ α) := by
  induction α using Ordinal.limitRecOn with
  | zero => simpa using hA₀
  | add_one α ih => rw [lfpApproxFrom_add_one]; exact hF _ ih
  | limit lam hlam ih =>
      rw [lfpApproxFrom_limit F A₀ hlam]
      have : Nonempty (Set.Iio lam) := ⟨⟨0, hlam.bot_lt⟩⟩
      exact M.isMdPAdmissible_iUnion fun ⟨β, hβ⟩ ↦ ih β hβ

/-- Preservation of Mendler--de Paiva admissibility along `gfpApproxFrom`. -/
theorem gfpApproxFrom_isMdPAdmissible {P : Type u} {M : CKModel.{u, w} P}
    {F : Set M.W → Set M.W} {A₀ : Set M.W} (hA₀ : M.IsMdPAdmissible A₀)
    (hF : ∀ A, M.IsMdPAdmissible A → M.IsMdPAdmissible (F A)) (α : Ordinal.{w}) :
    M.IsMdPAdmissible (gfpApproxFrom F A₀ α) := by
  induction α using Ordinal.limitRecOn with
  | zero => simpa using hA₀
  | add_one α ih => rw [gfpApproxFrom_add_one]; exact hF _ ih
  | limit lam hlam ih =>
      rw [gfpApproxFrom_limit F A₀ hlam]; exact M.isMdPAdmissible_iInter fun ⟨β, hβ⟩ ↦ ih β hβ

end OrdinalApproximants

/-! ### $\mathsf{IS5}$ Bi-Relational Models and Section 4.1 Key Lemmas -/

/-- An intuitionistic $\mathsf{S5}$ ($\mathsf{IS5}$) bi-relational model. -/
structure IS5Model (P : Type u) : Type (max u (w + 1)) extends CKModel.{u, w} P where
  fallible_eq_empty : fallible = ∅
  rel_refl : ∀ w : W, (w, w) ∈ rel
  rel_symm : ∀ ⦃w v : W⦄, (w, v) ∈ rel → (v, w) ∈ rel
  rel_trans : ∀ ⦃w v u : W⦄, (w, v) ∈ rel → (v, u) ∈ rel → (w, u) ∈ rel
  isForwardConfluent : toCKModel.IsForwardConfluent
  isBackwardConfluent : toCKModel.IsBackwardConfluent

namespace IS5Model

variable {P : Type u} {Q : Type*}

/-- Construct an `IS5Model` from backward confluence. -/
def ofBackwardConfluent (M : CKModel P) (hbot : M.fallible = ∅) (heq : M.IsEquivRel)
    (hb : M.IsBackwardConfluent) : IS5Model P where
  toCKModel := M; fallible_eq_empty := hbot; rel_refl := heq.refl
  rel_symm _ _ h := heq.symm h; rel_trans _ _ _ h₁ h₂ := heq.trans h₁ h₂
  isForwardConfluent := (CKModel.isForwardConfluent_iff_isBackwardConfluent heq).2 hb
  isBackwardConfluent := hb

/-- Construct an `IS5Model` from forward confluence. -/
def ofForwardConfluent (M : CKModel P) (hbot : M.fallible = ∅) (heq : M.IsEquivRel)
    (hf : M.IsForwardConfluent) : IS5Model P where
  toCKModel := M; fallible_eq_empty := hbot; rel_refl := heq.refl
  rel_symm _ _ h := heq.symm h; rel_trans _ _ _ h₁ h₂ := heq.trans h₁ h₂
  isForwardConfluent := hf
  isBackwardConfluent := (CKModel.isForwardConfluent_iff_isBackwardConfluent heq).1 hf

/-- Pull back an `IS5Model Q` along `f : P → Q`. -/
def comap (f : P → Q) (M : IS5Model Q) : IS5Model P where
  toCKModel := M.toCKModel.comap f; fallible_eq_empty := M.fallible_eq_empty
  rel_refl := M.rel_refl; rel_symm := M.rel_symm; rel_trans := M.rel_trans
  isForwardConfluent := M.isForwardConfluent; isBackwardConfluent := M.isBackwardConfluent

lemma isEquivRel (M : IS5Model P) : M.toCKModel.IsEquivRel :=
  ⟨M.rel_refl, fun h ↦ M.rel_symm h, fun h₁ h₂ ↦ M.rel_trans h₁ h₂⟩

/-- Relational composition `M.le ; M.rel`. -/
def compRel (M : IS5Model P) (w u : M.W) : Prop := ∃ v : M.W, M.le w v ∧ (v, u) ∈ M.rel

lemma compRel_def (M : IS5Model P) (w u : M.W) :
    M.compRel w u ↔ ∃ v : M.W, M.le w v ∧ (v, u) ∈ M.rel := Iff.rfl
lemma compRel_refl (M : IS5Model P) (w : M.W) : M.compRel w w := ⟨w, M.le_refl w, M.rel_refl w⟩
lemma le_imp_compRel (M : IS5Model P) {w v : M.W} (hle : M.le w v) : M.compRel w v :=
  ⟨v, hle, M.rel_refl v⟩
lemma rel_imp_compRel (M : IS5Model P) {w u : M.W} (hrel : (w, u) ∈ M.rel) : M.compRel w u :=
  ⟨w, M.le_refl w, hrel⟩

/-- Transitivity of `IS5Model.compRel` ($\preceq; \equiv$). -/
theorem compRel_trans (M : IS5Model P) {w₁ w₂ w₃ : M.W}
    (h₁ : M.compRel w₁ w₂) (h₂ : M.compRel w₂ w₃) : M.compRel w₁ w₃ := by
  obtain ⟨v₁, hwv₁, hv₁w₂⟩ := h₁; obtain ⟨v₂, hwv₂, hv₂w₃⟩ := h₂
  obtain ⟨u, hv₁u, huv₂⟩ := M.isBackwardConfluent hv₁w₂ hwv₂
  exact ⟨u, M.le_trans hwv₁ hv₁u, M.rel_trans huv₂ hv₂w₃⟩

/-- Saturation: persistent under `le` and closed under `rel`. -/
def IsSaturated (M : IS5Model P) (A : Set M.W) : Prop :=
  M.toCKModel.IsPersistent A ∧ ∀ ⦃w u : M.W⦄, (w, u) ∈ M.rel → w ∈ A → u ∈ A

lemma isSaturated_iff (M : IS5Model P) (A : Set M.W) : M.IsSaturated A ↔
    M.toCKModel.IsPersistent A ∧ ∀ ⦃w u : M.W⦄, (w, u) ∈ M.rel → w ∈ A → u ∈ A := Iff.rfl
lemma isSaturated_iff_compRel (M : IS5Model P) (A : Set M.W) :
    M.IsSaturated A ↔ ∀ ⦃w u : M.W⦄, M.compRel w u → w ∈ A → u ∈ A :=
  ⟨fun ⟨hp, hr⟩ _ _ ⟨_, hwv, hvu⟩ hw ↦ hr hvu (hp hwv hw),
   fun h ↦ ⟨fun _ _ hle ↦ h (M.le_imp_compRel hle), fun _ _ hr ↦ h (M.rel_imp_compRel hr)⟩⟩

/-- Over an `IS5Model`, literal and Mendler--de Paiva semantics coincide. -/
theorem truthSet_eq_truthSetMdP (M : IS5Model P) {V : Type v} [DecidableEq V]
    (env : V → Set M.W) (φ : Formula P V) :
    φ.truthSet M.toCKModel env = φ.truthSetMdP M.toCKModel env :=
  Formula.truthSet_eq_truthSetMdP_of_fallible_eq_empty M.fallible_eq_empty env φ

/-- Over an `IS5Model`, well-formed formulas in persistent environments have persistent truth sets.
-/
theorem truthSet_isPersistent (M : IS5Model P) {V : Type v} [DecidableEq V] {env : V → Set M.W}
    {φ : Formula P V} (hwf : φ.IsWf)
    (henv : ∀ y ∈ φ.freeVars, M.toCKModel.IsPersistent (env y)) :
    M.toCKModel.IsPersistent (φ.truthSet M.toCKModel env) :=
  Formula.truthSet_isPersistent M.toCKModel hwf henv

/-- Modal truth sets are upward closed along `M.compRel`. -/
theorem truthSet_modOp_mono_compRel (M : IS5Model P) {V : Type v} [DecidableEq V]
    (env : V → Set M.W) (op : ModOp) (φ : Formula P V) {w w' : M.W}
    (hcomp : M.compRel w w') (hw : w ∈ (Formula.modOp op φ).truthSet M.toCKModel env) :
    w' ∈ (Formula.modOp op φ).truthSet M.toCKModel env := by
  cases op with
  | box =>
      intro v' u' hw'v' hv'u'
      obtain ⟨v, hwv, hvv'⟩ := M.compRel_trans hcomp ⟨v', hw'v', hv'u'⟩
      exact hw v u' hwv hvv'
  | dia =>
      obtain ⟨v, hwv, hvw'⟩ := hcomp; intro v' hw'v'
      obtain ⟨u, hvu, huv'⟩ := M.isBackwardConfluent hvw' hw'v'
      obtain ⟨u', huu', hu'⟩ := hw u (M.le_trans hwv hvu)
      exact ⟨u', M.rel_trans (M.rel_symm huv') huu', hu'⟩

/-- Modal truth sets are invariant across `M.rel`-equivalent worlds. -/
theorem truthSet_modOp_equiv_iff (M : IS5Model P) {V : Type v} [DecidableEq V]
    (env : V → Set M.W) (op : ModOp) (φ : Formula P V) {w w' : M.W} (hrel : (w, w') ∈ M.rel) :
    w ∈ (Formula.modOp op φ).truthSet M.toCKModel env ↔
      w' ∈ (Formula.modOp op φ).truthSet M.toCKModel env :=
  ⟨M.truthSet_modOp_mono_compRel env op φ (M.rel_imp_compRel hrel),
   M.truthSet_modOp_mono_compRel env op φ (M.rel_imp_compRel (M.rel_symm hrel))⟩

/-- Every modal truth set `(modOp op φ).truthSet` in an `IS5Model` is saturated. -/
theorem truthSet_modOp_isSaturated (M : IS5Model P) {V : Type v} [DecidableEq V]
    (env : V → Set M.W) (op : ModOp) (φ : Formula P V) :
    M.IsSaturated ((Formula.modOp op φ).truthSet M.toCKModel env) :=
  (M.isSaturated_iff_compRel _).2 fun _ _ hcomp ↦ M.truthSet_modOp_mono_compRel env op φ hcomp

/-- Characterization of $\Box \varphi$ via `M.compRel`. -/
theorem truthSet_box_iff_forall_compRel (M : IS5Model P) {V : Type v} [DecidableEq V]
    (env : V → Set M.W) (φ : Formula P V) (w : M.W) :
    w ∈ (Formula.box φ).truthSet M.toCKModel env ↔
      ∀ u : M.W, M.compRel w u → u ∈ φ.truthSet M.toCKModel env :=
  ⟨fun hw _ ⟨v, hwv, hvu⟩ ↦ hw v _ hwv hvu, fun h _ _ hwv hvu ↦ h _ ⟨_, hwv, hvu⟩⟩

/-- Characterization of $\Diamond \varphi$ via `M.rel` when `φ.truthSet` is persistent. -/
theorem truthSet_dia_iff_exists_rel_of_isPersistent (M : IS5Model P) {V : Type v} [DecidableEq V]
    {env : V → Set M.W} {φ : Formula P V}
    (hpers : M.toCKModel.IsPersistent (φ.truthSet M.toCKModel env)) (w : M.W) :
    w ∈ (Formula.dia φ).truthSet M.toCKModel env ↔
      ∃ u : M.W, (w, u) ∈ M.rel ∧ u ∈ φ.truthSet M.toCKModel env := by
  refine ⟨fun hw ↦ hw w (M.le_refl w), fun ⟨u, hwu, hu⟩ v hwv ↦ ?_⟩
  obtain ⟨u', huu', hvu'⟩ := M.isForwardConfluent hwu hwv
  exact ⟨u', hvu', hpers huu' hu⟩

/-- Characterization of $\Diamond \varphi$ via `M.rel` for well-formed formulas. -/
theorem truthSet_dia_iff_exists_rel (M : IS5Model P) {V : Type v} [DecidableEq V]
    {env : V → Set M.W} {φ : Formula P V} (hwf : φ.IsWf)
    (henv : ∀ y ∈ φ.freeVars, M.toCKModel.IsPersistent (env y)) (w : M.W) :
    w ∈ (Formula.dia φ).truthSet M.toCKModel env ↔
      ∃ u : M.W, (w, u) ∈ M.rel ∧ u ∈ φ.truthSet M.toCKModel env :=
  M.truthSet_dia_iff_exists_rel_of_isPersistent (M.truthSet_isPersistent hwf henv) w

/-- Characterization of $\Diamond \varphi$ via `M.rel` for modal formulas. -/
theorem truthSet_dia_iff_exists_rel_of_isModal (M : IS5Model P) {V : Type v} [DecidableEq V]
    {env : V → Set M.W} {φ : Formula P V} (hm : φ.IsModal)
    (henv : ∀ y ∈ φ.freeVars, M.toCKModel.IsPersistent (env y)) (w : M.W) :
    w ∈ (Formula.dia φ).truthSet M.toCKModel env ↔
      ∃ u : M.W, (w, u) ∈ M.rel ∧ u ∈ φ.truthSet M.toCKModel env :=
  M.truthSet_dia_iff_exists_rel hm.isWf henv w

/-- Characterization of $\Diamond \varphi$ via `M.rel` for closed well-formed formulas. -/
theorem truthSet_dia_iff_exists_rel_of_isClosed (M : IS5Model P) {V : Type v} [DecidableEq V]
    (env : V → Set M.W) {φ : Formula P V} (hwf : φ.IsWf) (hc : φ.IsClosed) (w : M.W) :
    w ∈ (Formula.dia φ).truthSet M.toCKModel env ↔
      ∃ u : M.W, (w, u) ∈ M.rel ∧ u ∈ φ.truthSet M.toCKModel env :=
  M.truthSet_dia_iff_exists_rel hwf
    (fun y hy ↦ by rw [(Formula.isClosed_iff φ).1 hc] at hy; simp at hy) w

/-- Embed a classical $\mathsf{S5}$-model $(W, \equiv, V)$ (with discrete intuitionistic order `Eq`)
as an `IS5Model`. -/
def ofClassicalS5 (W : Type w) (rel : SetRel W W) (h_refl : ∀ w : W, (w, w) ∈ rel)
    (h_symm : ∀ ⦃w v : W⦄, (w, v) ∈ rel → (v, w) ∈ rel)
    (h_trans : ∀ ⦃w v u : W⦄, (w, v) ∈ rel → (v, u) ∈ rel → (w, u) ∈ rel)
    (val : P → Set W) : IS5Model.{u, w} P where
  W := W; fallible := ∅; le := Eq; le_refl _ := rfl; le_trans h₁ h₂ := h₁.trans h₂
  rel := rel; val := val; val_mono _ _ _ hle hw := hle ▸ hw
  fallible_subset_val _ := Set.empty_subset _; fallible_closed_le _ _ _ h := h.elim
  fallible_closed_rel _ _ _ h := h.elim; fallible_eq_empty := rfl
  rel_refl := h_refl; rel_symm := h_symm; rel_trans := h_trans
  isForwardConfluent := fun _ v _ hwv hww' ↦ ⟨v, rfl, hww' ▸ hwv⟩
  isBackwardConfluent := fun w _ _ hwv hvv' ↦ ⟨w, rfl, hvv' ▸ hwv⟩

/-- Every subset is persistent in a classical $\mathsf{S5}$-model (`le = Eq`). -/
lemma ofClassicalS5_isPersistent (W : Type w) (rel : SetRel W W)
    (h_refl : ∀ w : W, (w, w) ∈ rel) (h_symm : ∀ ⦃w v : W⦄, (w, v) ∈ rel → (v, w) ∈ rel)
    (h_trans : ∀ ⦃w v u : W⦄, (w, v) ∈ rel → (v, u) ∈ rel → (w, u) ∈ rel)
    (val : P → Set W) (A : Set W) :
    (ofClassicalS5 W rel h_refl h_symm h_trans val).toCKModel.IsPersistent A :=
  fun _ _ hle hw ↦ hle ▸ hw

/-- Classical $\Box$-truth characterization in `ofClassicalS5`. -/
theorem classicalS5_truthSet_box {W : Type w} {rel : SetRel W W}
    (h_refl : ∀ w : W, (w, w) ∈ rel) (h_symm : ∀ ⦃w v : W⦄, (w, v) ∈ rel → (v, w) ∈ rel)
    (h_trans : ∀ ⦃w v u : W⦄, (w, v) ∈ rel → (v, u) ∈ rel → (w, u) ∈ rel)
    (val : P → Set W) {V : Type v} [DecidableEq V] (env : V → Set W)
    (φ : Formula P V) (w : W) :
    let M := ofClassicalS5 W rel h_refl h_symm h_trans val
    w ∈ (Formula.box φ).truthSet M.toCKModel env ↔
      ∀ u : W, (w, u) ∈ rel → u ∈ φ.truthSet M.toCKModel env :=
  ⟨fun h u hu ↦ h w u rfl hu, fun h _ u hv hu ↦ h u (hv ▸ hu)⟩

/-- Classical $\Diamond$-truth characterization in `ofClassicalS5`. -/
theorem classicalS5_truthSet_dia {W : Type w} {rel : SetRel W W}
    (h_refl : ∀ w : W, (w, w) ∈ rel) (h_symm : ∀ ⦃w v : W⦄, (w, v) ∈ rel → (v, w) ∈ rel)
    (h_trans : ∀ ⦃w v u : W⦄, (w, v) ∈ rel → (v, u) ∈ rel → (w, u) ∈ rel)
    (val : P → Set W) {V : Type v} [DecidableEq V] (env : V → Set W)
    (φ : Formula P V) (w : W) :
    let M := ofClassicalS5 W rel h_refl h_symm h_trans val
    w ∈ (Formula.dia φ).truthSet M.toCKModel env ↔
      ∃ u : W, (w, u) ∈ rel ∧ u ∈ φ.truthSet M.toCKModel env :=
  ⟨fun h ↦ h w rfl, fun h _ hv ↦ hv ▸ h⟩

/-- Classical $\mathsf{S5}$ modal invariance (Alberucci--Facchini): in a classical
$\mathsf{S5}$-model (`ofClassicalS5`), `rel`-equivalent worlds satisfy the same modal formulas
$\triangle\varphi$. -/
theorem classicalS5_modOp_equiv_iff {W : Type w} {rel : SetRel W W}
    (h_refl : ∀ w : W, (w, w) ∈ rel) (h_symm : ∀ ⦃w v : W⦄, (w, v) ∈ rel → (v, w) ∈ rel)
    (h_trans : ∀ ⦃w v u : W⦄, (w, v) ∈ rel → (v, u) ∈ rel → (w, u) ∈ rel)
    (val : P → Set W) {V : Type v} [DecidableEq V] (env : V → Set W) (op : ModOp)
    (φ : Formula P V) {w v : W} (hrel : (w, v) ∈ rel) :
    let M := ofClassicalS5 W rel h_refl h_symm h_trans val
    w ∈ (Formula.modOp op φ).truthSet M.toCKModel env ↔
      v ∈ (Formula.modOp op φ).truthSet M.toCKModel env :=
  (ofClassicalS5 W rel h_refl h_symm h_trans val).truthSet_modOp_equiv_iff env op φ hrel

end IS5Model

/-! ### Non-Vacuity Benchmarks and Sharpness Witnesses -/

/-- A concrete two-world fallible `CKModel Bool` on `Fin 2`. -/
def exampleFallibleCKModel : CKModel Bool where
  W := Fin 2; fallible := {1}; le w v := w ≤ v; le_refl _ := le_rfl; le_trans := le_trans
  rel := {p | p.1 = 0 ∨ p.2 = 1}; val b := if b then Set.univ else {1}
  val_mono := by
    intro b w v hle hw; cases b with
    | true => exact trivial
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_singleton_iff] at hw ⊢
        subst hw; exact Fin.eq_of_val_eq (by omega)
  fallible_subset_val := by intro b w hw; cases b <;> simp_all
  fallible_closed_le := by
    intro w v hle hw; simp only [Set.mem_singleton_iff] at hw ⊢
    subst hw; exact Fin.eq_of_val_eq (by omega)
  fallible_closed_rel := by
    intro w v hrel hw; simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq] at hw hrel ⊢
    subst hw; exact hrel.resolve_left (by decide)

/-- Non-vacuity and separation between `truthSet` and `truthSetMdP` on `exampleFallibleCKModel`. -/
theorem exampleFallibleCKModel_truthSet_vs_truthSetMdP :
    ((1 : Fin 2) : exampleFallibleCKModel.W) ∈ exampleFallibleCKModel.fallible ∧
    ((0 : Fin 2) : exampleFallibleCKModel.W) ∉ exampleFallibleCKModel.fallible ∧
    exampleFallibleCKModel.le ((0 : Fin 2) : exampleFallibleCKModel.W) (1 : Fin 2) ∧
    ¬ exampleFallibleCKModel.le ((1 : Fin 2) : exampleFallibleCKModel.W) (0 : Fin 2) ∧
    ((1 : Fin 2) : exampleFallibleCKModel.W) ∉
      (Formula.neg (.prop false) : Formula Bool Unit).truthSet
        exampleFallibleCKModel (fun _ ↦ Set.univ) ∧
    ((1 : Fin 2) : exampleFallibleCKModel.W) ∈
      (Formula.neg (.prop false) : Formula Bool Unit).truthSetMdP
        exampleFallibleCKModel (fun _ ↦ Set.univ) := by
  refine ⟨rfl, fun h ↦ absurd (show (0 : Fin 2) = 1 from h) (by decide),
    show (0 : Fin 2) ≤ 1 by decide, fun h ↦ absurd (show (1 : Fin 2) ≤ 0 from h) (by decide),
    ?_, ?_⟩
  · intro h; have h1 := h (1 : Fin 2) le_rfl; exact h1 rfl
  · intro v hle _; exact le_antisymm (Fin.le_last _) hle

/-- A concrete four-world `IS5Model Bool` on `Fin 2 × Fin 2` with `fallible = ∅`. -/
def exampleIS5Model : IS5Model Bool where
  W := Fin 2 × Fin 2; fallible := ∅; le w v := w.1 ≤ v.1 ∧ w.2 = v.2
  le_refl _ := ⟨le_rfl, rfl⟩; le_trans h₁ h₂ := ⟨le_trans h₁.1 h₂.1, h₁.2.trans h₂.2⟩
  rel := {p | p.1.1 = p.2.1}; val b := if b then {w | w.1 = 1} else {w | w.1 = 1 ∨ w.2 = 1}
  val_mono := by
    intro b w v ⟨hle, heq⟩ hw
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at hw ⊢
    · exact hw.elim (fun h ↦ Or.inl (le_antisymm (Fin.le_last _) (h ▸ hle)))
        (fun h ↦ Or.inr (heq ▸ h))
    · exact le_antisymm (Fin.le_last _) (hw ▸ hle)
  fallible_subset_val _ := Set.empty_subset _; fallible_closed_le _ _ _ h := h.elim
  fallible_closed_rel _ _ _ h := h.elim; fallible_eq_empty := rfl
  rel_refl _ := rfl; rel_symm _ _ h := h.symm; rel_trans _ _ _ h₁ h₂ := h₁.trans h₂
  isForwardConfluent := fun _ v w' hwv hww' ↦ ⟨(w'.1, v.2), ⟨hwv ▸ hww'.1, rfl⟩, rfl⟩
  isBackwardConfluent := fun w _ v' hwv hvv' ↦ ⟨(v'.1, w.2), ⟨hwv.symm ▸ hvv'.1, rfl⟩, rfl⟩

/-- Non-vacuity witness for `exampleIS5Model`. -/
theorem exampleIS5Model_properties :
    exampleIS5Model.fallible = ∅ ∧
    exampleIS5Model.le (((0, 0) : Fin 2 × Fin 2) : exampleIS5Model.W) (1, 0) ∧
    ¬ exampleIS5Model.le (((1, 0) : Fin 2 × Fin 2) : exampleIS5Model.W) (0, 0) ∧
    ((((0, 0), (0, 1)) : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :
      exampleIS5Model.W × exampleIS5Model.W) ∈ exampleIS5Model.rel ∧
    ((((0, 0), (1, 0)) : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :
      exampleIS5Model.W × exampleIS5Model.W) ∉ exampleIS5Model.rel ∧
    exampleIS5Model.compRel (((0, 0) : Fin 2 × Fin 2) : exampleIS5Model.W) (1, 1) := by
  refine ⟨rfl, ⟨by decide, rfl⟩, ?_, rfl, ?_, ⟨((1, 0) : Fin 2 × Fin 2), ⟨by decide, rfl⟩, rfl⟩⟩
  · rintro ⟨h, _⟩; exact absurd h (by decide)
  · intro h; dsimp [exampleIS5Model] at h; exact absurd (show (0 : Fin 2) = 1 from h) (by decide)

/-- Sharpness of `IsWf` for persistence and the $\Diamond$ characterization on `IS5Model`s. -/
theorem exists_not_isWf_not_isPersistent_and_not_dia_iff :
    ∃ (M : IS5Model.{0, 0} Unit) (φ : Formula Unit Unit) (w : M.W),
      φ.IsClosed ∧ ¬ φ.IsWf ∧
      ¬ M.toCKModel.IsPersistent (φ.truthSet M.toCKModel (fun _ ↦ ∅)) ∧
      ¬ (w ∈ (Formula.dia φ).truthSet M.toCKModel (fun _ ↦ ∅) ↔
          ∃ u : M.W, (w, u) ∈ M.rel ∧ u ∈ φ.truthSet M.toCKModel (fun _ ↦ ∅)) := by
  let M : IS5Model.{0, 0} Unit :=
    { W := Fin 2, fallible := ∅, le := (· ≤ ·), le_refl := fun _ ↦ le_rfl,
      le_trans := fun h₁ h₂ ↦ le_trans h₁ h₂, rel := {p | p.1 = p.2}, val := fun _ ↦ {1},
      val_mono := fun {_ _ _} hle hw ↦ by
        simp only [Set.mem_singleton_iff] at hw ⊢; subst hw; exact Fin.eq_of_val_eq (by omega),
      fallible_subset_val := fun _ ↦ Set.empty_subset _,
      fallible_closed_le := fun _ _ _ h ↦ h.elim, fallible_closed_rel := fun _ _ _ h ↦ h.elim,
      fallible_eq_empty := rfl, rel_refl := fun _ ↦ rfl, rel_symm := fun _ _ h ↦ h.symm,
      rel_trans := fun _ _ _ h₁ h₂ ↦ h₁.trans h₂,
      isForwardConfluent := fun w v w' h₁ h₂ ↦ by
        simp only [Set.mem_ofPred_eq] at h₁; subst h₁; exact ⟨w', h₂, rfl⟩,
      isBackwardConfluent := fun w v v' h₁ h₂ ↦ by
        simp only [Set.mem_ofPred_eq] at h₁; subst h₁; exact ⟨v', h₂, rfl⟩ }
  let φ : Formula Unit Unit :=
    Formula.nu () (Formula.neg (Formula.dia (Formula.and (.var ()) (.prop ()))))
  have hval : φ.truthSet M.toCKModel (fun _ ↦ ∅) = {0} := by
    apply le_antisymm
    · refine Order.gfp_le fun A hA w hw ↦ ?_
      simp only [Set.mem_singleton_iff]; by_contra hw0
      have hw1 : w = 1 := Fin.eq_of_val_eq (by
        have := w.isLt; have : w.val ≠ 0 := fun h ↦ hw0 (Fin.ext h); omega)
      subst hw1; apply hA hw 1 le_rfl; intro v _
      have hv1 : v = 1 := Fin.eq_of_val_eq (by have := v.isLt; omega)
      subst hv1; exact ⟨1, rfl, hw, rfl⟩
    · refine Order.le_gfp fun w hw v _ hdia ↦ ?_
      obtain ⟨u, hvu, huA, huP⟩ := hdia v (M.le_refl v)
      simp only [Set.mem_singleton_iff] at hw
      simp only [M, Formula.truthSet_prop, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        at hvu huA huP
      subst hw huA; exact absurd huP (by decide)
  refine ⟨M, φ, (0 : Fin 2), by simp [φ], by simp [φ], ?_, ?_⟩
  · intro hp
    have h1 := hp (show M.le (0 : Fin 2) 1 by decide) (by rw [hval]; rfl)
    rw [hval] at h1; exact absurd h1 (by decide)
  · intro hiff
    obtain ⟨u, h1u, hu⟩ := (hiff.2 ⟨(0 : Fin 2), rfl, by rw [hval]; rfl⟩) (1 : Fin 2) (by decide)
    rw [hval] at hu
    exact absurd (show (1 : Fin 2) = 0 from (h1u : (1 : Fin 2) = u).trans hu) (by decide)

end Papers.arxiv_2308_16697
