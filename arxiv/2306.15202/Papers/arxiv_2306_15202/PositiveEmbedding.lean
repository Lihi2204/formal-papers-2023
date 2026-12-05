module

public import PaperLib.Logic.Intuitionistic.Modal.Kripke

/-!
# Positive Fragment Embeddings for MIPC and FS

Formalization of the positive-fragment embedding for $\mathbf{MIPC}$ and $\mathbf{FS}$ from
Mikhail Rybakov and Dmitry Shkatov, *On algorithmic expressivity of finite-variable fragments of
intuitionistic modal logics* (`main.tex`, lines 246–275,
`arXiv:2306.15202v1`, CC0 1.0), together with a concrete counterexample showing that the unguarded
embedding fails for $\mathbf{FS}$ and its repaired formulation valid for both $\mathbf{FS}$ and
$\mathbf{MIPC}$.

## Main declarations

- **Positive embedding formulas (`posEmbedF1`–`posEmbedFS`)**:
  - `posEmbedF1`, `posEmbedF2`, `posEmbedF3`, `posEmbedF`, `posEmbedMIPC`,
    `posEmbedF4`, `posEmbedFFS`, `posEmbedFS`.
  - `isPositive_posEmbedMIPC`, `isPositive_posEmbedFS`.
  - `vars_posEmbedMIPC`, `vars_posEmbedFS`, `varSet_posEmbedMIPC`, `varSet_posEmbedFS`.
  - `symbolLength_posEmbedMIPC_le`, `symbolLength_posEmbedFS_le`.
- **$\mathbf{MIPC}$ positive-fragment equivalence and $\mathbf{FS}$ counterexample**:
  - `mem_mipcLogic_iff_posEmbedMIPC`, `lem_positive_fs_counterexample`, `not_lem_positive_fs`.
- **Repaired positive embedding for $\mathbf{FS}$ and $\mathbf{MIPC}$**:
  - `mem_fsLogic_iff_posEmbedFS`, `mem_mipcLogic_iff_posEmbedFS`.

## Source correspondence

Corresponds to `main.tex` (lines 246–275):
- Translation components $F_1, F_2, F_3, F$ and $e(\varphi) = F \to \varphi^f$ (`lines 246–260`):
  `posEmbedF1`, `posEmbedF2`, `posEmbedF3`, `posEmbedF`, `posEmbedMIPC`.
- Positivity of $F \to \varphi^f$ (`lines 272–275`): `isPositive_posEmbedMIPC`.
- Positive-fragment equivalence for $\mathbf{MIPC}$ (`\label{lem:positive}`, `lines 260–271`):
  `mem_mipcLogic_iff_posEmbedMIPC`.
- Concrete counterexample to `\label{lem:positive}` for $\mathbf{FS}$:
  `lem_positive_fs_counterexample`.
- Repaired translation for $\mathbf{FS}$ and $\mathbf{MIPC}$:
  `posEmbedF4`, `posEmbedFFS`, `posEmbedFS`, `isPositive_posEmbedFS`,
  `mem_fsLogic_iff_posEmbedFS`, `mem_mipcLogic_iff_posEmbedFS`.

## Formalization Notes

- In `main.tex` (lines 260–271), the
  equivalence $\varphi \in L \iff (F \to \varphi^f) \in L$ is stated for both
  $L \in \{\mathbf{FS}, \mathbf{MIPC}\}$ with $F = F_1 \wedge F_2 \wedge F_3$. While this holds
  for $\mathbf{MIPC}$ (`mem_mipcLogic_iff_posEmbedMIPC`), the forward direction fails for
  $\mathbf{FS}$, as witnessed by $\varphi = \bot \to \Diamond p_0$ and $f = p_1$ on a
  single-world, single-point dead-end $\mathbf{FS}$-frame (`lem_positive_fs_counterexample`).
  Conjoining $F_4 = \Box^{\le \mathrm{md}\,\varphi}(f \to \Diamond f)$ (`posEmbedF4`) to $F$
  repairs the positive embedding simultaneously for both $\mathbf{FS}$
  (`mem_fsLogic_iff_posEmbedFS`) and $\mathbf{MIPC}$ (`mem_mipcLogic_iff_posEmbedFS`), preserving
  positivity and polynomial symbol-length bounds.
-/

@[expose] public section

namespace Papers.arxiv_2306_15202

open PaperLib.IntuitionisticModal

/-! ### Positive Embedding Formulas and Syntactic Properties -/

/-- First guard conjunct $F_1 = \Diamond^{\le \mathrm{md}\,\varphi} f \to f$ forcing `f` at
the origin whenever `f` holds within `φ.modalDepth` modal steps. -/
def posEmbedF1 (φ : IntModalFormula ℕ) (f : ℕ) : IntModalFormula ℕ :=
  (IntModalFormula.diaLe φ.modalDepth (.var f)).imp (.var f)

/-- Definitional unfolding lemma for `posEmbedF1`. -/
lemma posEmbedF1_def (φ : IntModalFormula ℕ) (f : ℕ) :
    posEmbedF1 φ f = (IntModalFormula.diaLe φ.modalDepth (.var f)).imp (.var f) := rfl

/-- Second guard conjunct $F_2 = f \to \Box^{\le \mathrm{md}\,\varphi} f$ propagating `f`
across up to `φ.modalDepth` modal steps whenever `f` holds at the origin. -/
def posEmbedF2 (φ : IntModalFormula ℕ) (f : ℕ) : IntModalFormula ℕ :=
  (IntModalFormula.var f).imp (IntModalFormula.boxLe φ.modalDepth (.var f))

/-- Definitional unfolding lemma for `posEmbedF2`. -/
lemma posEmbedF2_def (φ : IntModalFormula ℕ) (f : ℕ) :
    posEmbedF2 φ f = (IntModalFormula.var f).imp (IntModalFormula.boxLe φ.modalDepth (.var f)) :=
  rfl

/-- Third guard conjunct $F_3 = \bigwedge_{p \in \mathrm{var}\,\varphi}
\Box^{\le \mathrm{md}\,\varphi}(f \to p)$, returning the positive tautology $f \to f$ when `φ`
contains no variables. -/
def posEmbedF3 (φ : IntModalFormula ℕ) (f : ℕ) : IntModalFormula ℕ :=
  match φ.varList.dedup with
  | [] => (IntModalFormula.var f).imp (.var f)
  | l => IntModalFormula.conjList
      (l.map fun p ↦ IntModalFormula.boxLe φ.modalDepth ((IntModalFormula.var f).imp (.var p)))

/-- Definitional unfolding lemma for `posEmbedF3`. -/
lemma posEmbedF3_def (φ : IntModalFormula ℕ) (f : ℕ) :
    posEmbedF3 φ f = match φ.varList.dedup with
      | [] => (IntModalFormula.var f).imp (.var f)
      | l => IntModalFormula.conjList
          (l.map fun p ↦
            IntModalFormula.boxLe φ.modalDepth ((IntModalFormula.var f).imp (.var p))) := rfl

/-- Combined positive guard $F = (F_1 \wedge F_2) \wedge F_3$ for $\mathbf{MIPC}$. -/
def posEmbedF (φ : IntModalFormula ℕ) (f : ℕ) : IntModalFormula ℕ :=
  ((posEmbedF1 φ f).and (posEmbedF2 φ f)).and (posEmbedF3 φ f)

/-- Definitional unfolding lemma for `posEmbedF`. -/
lemma posEmbedF_def (φ : IntModalFormula ℕ) (f : ℕ) :
    posEmbedF φ f = ((posEmbedF1 φ f).and (posEmbedF2 φ f)).and (posEmbedF3 φ f) := rfl

/-- Positive embedding $e_{\mathbf{MIPC}}(\varphi) = F \to \varphi^f$ for $\mathbf{MIPC}$. -/
def posEmbedMIPC (φ : IntModalFormula ℕ) (f : ℕ) : IntModalFormula ℕ :=
  (posEmbedF φ f).imp (φ.substBot f)

/-- Definitional unfolding lemma for `posEmbedMIPC`. -/
lemma posEmbedMIPC_def (φ : IntModalFormula ℕ) (f : ℕ) :
    posEmbedMIPC φ f = (posEmbedF φ f).imp (φ.substBot f) := rfl

/-- Fourth guard conjunct $F_4 = \Box^{\le \mathrm{md}\,\varphi}(f \to \Diamond f)$ ensuring
seriality on `f`-points within `φ.modalDepth` modal steps in arbitrary $\mathbf{FS}$-frames. -/
def posEmbedF4 (φ : IntModalFormula ℕ) (f : ℕ) : IntModalFormula ℕ :=
  IntModalFormula.boxLe φ.modalDepth ((IntModalFormula.var f).imp (IntModalFormula.dia (.var f)))

/-- Definitional unfolding lemma for `posEmbedF4`. -/
lemma posEmbedF4_def (φ : IntModalFormula ℕ) (f : ℕ) :
    posEmbedF4 φ f =
      IntModalFormula.boxLe φ.modalDepth
        ((IntModalFormula.var f).imp (IntModalFormula.dia (.var f))) := rfl

/-- Repaired positive guard $F_{\mathbf{FS}} = F \wedge F_4$ for both $\mathbf{FS}$ and
$\mathbf{MIPC}$. -/
def posEmbedFFS (φ : IntModalFormula ℕ) (f : ℕ) : IntModalFormula ℕ :=
  (posEmbedF φ f).and (posEmbedF4 φ f)

/-- Definitional unfolding lemma for `posEmbedFFS`. -/
lemma posEmbedFFS_def (φ : IntModalFormula ℕ) (f : ℕ) :
    posEmbedFFS φ f = (posEmbedF φ f).and (posEmbedF4 φ f) := rfl

/-- Repaired positive embedding $e_{\mathbf{FS}}(\varphi) = F_{\mathbf{FS}} \to \varphi^f$
valid for both $\mathbf{FS}$ and $\mathbf{MIPC}$. -/
def posEmbedFS (φ : IntModalFormula ℕ) (f : ℕ) : IntModalFormula ℕ :=
  (posEmbedFFS φ f).imp (φ.substBot f)

/-- Definitional unfolding lemma for `posEmbedFS`. -/
lemma posEmbedFS_def (φ : IntModalFormula ℕ) (f : ℕ) :
    posEmbedFS φ f = (posEmbedFFS φ f).imp (φ.substBot f) := rfl

/-- Positivity of `posEmbedF1 φ f`. -/
theorem isPositive_posEmbedF1 (φ : IntModalFormula ℕ) (f : ℕ) : (posEmbedF1 φ f).IsPositive := by
  simp [posEmbedF1_def]

/-- Positivity of `posEmbedF2 φ f`. -/
theorem isPositive_posEmbedF2 (φ : IntModalFormula ℕ) (f : ℕ) : (posEmbedF2 φ f).IsPositive := by
  simp [posEmbedF2_def]

/-- Positivity of `posEmbedF3 φ f`. -/
theorem isPositive_posEmbedF3 (φ : IntModalFormula ℕ) (f : ℕ) : (posEmbedF3 φ f).IsPositive := by
  rw [posEmbedF3_def]
  split
  · simp
  · refine IntModalFormula.isPositive_conjList (by simp_all) ?_
    intro χ hχ
    rcases List.mem_map.mp hχ with ⟨q, _, rfl⟩
    simp

/-- Positivity of `posEmbedF φ f`. -/
theorem isPositive_posEmbedF (φ : IntModalFormula ℕ) (f : ℕ) : (posEmbedF φ f).IsPositive := by
  rw [posEmbedF_def, IntModalFormula.isPositive_and, IntModalFormula.isPositive_and]
  exact ⟨⟨isPositive_posEmbedF1 φ f, isPositive_posEmbedF2 φ f⟩, isPositive_posEmbedF3 φ f⟩

/-- The $\mathbf{MIPC}$ positive embedding `posEmbedMIPC φ f` is always a positive formula. -/
theorem isPositive_posEmbedMIPC (φ : IntModalFormula ℕ) (f : ℕ) :
    (posEmbedMIPC φ f).IsPositive := by
  rw [posEmbedMIPC_def, IntModalFormula.isPositive_imp]
  exact ⟨isPositive_posEmbedF φ f, IntModalFormula.isPositive_substBot' f φ⟩

/-- Positivity of `posEmbedF4 φ f`. -/
theorem isPositive_posEmbedF4 (φ : IntModalFormula ℕ) (f : ℕ) : (posEmbedF4 φ f).IsPositive := by
  simp [posEmbedF4_def]

/-- Positivity of `posEmbedFFS φ f`. -/
theorem isPositive_posEmbedFFS (φ : IntModalFormula ℕ) (f : ℕ) : (posEmbedFFS φ f).IsPositive := by
  rw [posEmbedFFS_def, IntModalFormula.isPositive_and]
  exact ⟨isPositive_posEmbedF φ f, isPositive_posEmbedF4 φ f⟩

/-- The repaired positive embedding `posEmbedFS φ f` is always a positive formula. -/
theorem isPositive_posEmbedFS (φ : IntModalFormula ℕ) (f : ℕ) :
    (posEmbedFS φ f).IsPositive := by
  rw [posEmbedFS_def, IntModalFormula.isPositive_imp]
  exact ⟨isPositive_posEmbedFFS φ f, IntModalFormula.isPositive_substBot' f φ⟩

@[simp, grind =]
theorem vars_posEmbedF1 (φ : IntModalFormula ℕ) (f : ℕ) : (posEmbedF1 φ f).vars = {f} := by
  simp [posEmbedF1_def]

@[simp, grind =]
theorem vars_posEmbedF2 (φ : IntModalFormula ℕ) (f : ℕ) : (posEmbedF2 φ f).vars = {f} := by
  simp [posEmbedF2_def]

@[simp, grind =]
theorem vars_posEmbedF4 (φ : IntModalFormula ℕ) (f : ℕ) : (posEmbedF4 φ f).vars = {f} := by
  simp [posEmbedF4_def]

private theorem varSet_posEmbedF3 (φ : IntModalFormula ℕ) (f : ℕ) :
    (posEmbedF3 φ f).varSet = insert f φ.varSet := by
  rcases h : φ.varList.dedup with _ | ⟨a, tl⟩
  · have hempty : φ.varSet = ∅ := by
      ext p
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hp
      have hmem : p ∈ φ.varList.dedup := List.mem_dedup.mpr (IntModalFormula.mem_varList_iff.mpr hp)
      rw [h] at hmem
      exact List.not_mem_nil hmem
    simp [posEmbedF3_def, h, hempty]
  · rw [posEmbedF3_def, h]
    dsimp only
    ext q
    simp only [IntModalFormula.varSet_conjList, Set.mem_iUnion, List.mem_map, exists_prop,
      Set.mem_insert_iff]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, hq⟩
      simp only [IntModalFormula.varSet_boxLe, IntModalFormula.varSet_imp,
        IntModalFormula.varSet_var, Set.mem_union, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl
      · exact Or.inl rfl
      · right
        have hmem : q ∈ φ.varList.dedup := h ▸ hp
        exact IntModalFormula.mem_varList_iff.mp (List.mem_dedup.mp hmem)
    · rintro (rfl | hq)
      · refine ⟨_, ⟨a, List.mem_cons_self, rfl⟩, ?_⟩
        simp
      · have hmem : q ∈ φ.varList.dedup :=
          List.mem_dedup.mpr (IntModalFormula.mem_varList_iff.mpr hq)
        rw [h] at hmem
        refine ⟨_, ⟨q, hmem, rfl⟩, ?_⟩
        simp

@[simp, grind =]
theorem vars_posEmbedF3 (φ : IntModalFormula ℕ) (f : ℕ) :
    (posEmbedF3 φ f).vars = insert f φ.vars := by
  rw [← Finset.coe_inj, IntModalFormula.coe_vars, Finset.coe_insert, IntModalFormula.coe_vars]
  exact varSet_posEmbedF3 φ f

@[simp, grind =]
theorem vars_posEmbedF (φ : IntModalFormula ℕ) (f : ℕ) :
    (posEmbedF φ f).vars = insert f φ.vars := by
  rw [posEmbedF_def, IntModalFormula.vars_and, IntModalFormula.vars_and, vars_posEmbedF1,
    vars_posEmbedF2, vars_posEmbedF3]
  ext p
  simp

@[simp, grind =]
theorem vars_posEmbedMIPC (φ : IntModalFormula ℕ) (f : ℕ) :
    (posEmbedMIPC φ f).vars = insert f φ.vars := by
  rw [posEmbedMIPC_def, IntModalFormula.vars_imp, vars_posEmbedF, IntModalFormula.vars_substBot]
  split_ifs <;> ext p <;> simp

@[simp, grind =]
theorem vars_posEmbedFFS (φ : IntModalFormula ℕ) (f : ℕ) :
    (posEmbedFFS φ f).vars = insert f φ.vars := by
  rw [posEmbedFFS_def, IntModalFormula.vars_and, vars_posEmbedF, vars_posEmbedF4]
  ext p
  simp

@[simp, grind =]
theorem vars_posEmbedFS (φ : IntModalFormula ℕ) (f : ℕ) :
    (posEmbedFS φ f).vars = insert f φ.vars := by
  rw [posEmbedFS_def, IntModalFormula.vars_imp, vars_posEmbedFFS, IntModalFormula.vars_substBot]
  split_ifs <;> ext p <;> simp

/-- The variable set of `posEmbedMIPC φ f` is `insert f φ.varSet`. -/
@[simp, grind =]
theorem varSet_posEmbedMIPC (φ : IntModalFormula ℕ) (f : ℕ) :
    (posEmbedMIPC φ f).varSet = insert f φ.varSet := by
  rw [← IntModalFormula.coe_vars, vars_posEmbedMIPC, Finset.coe_insert, IntModalFormula.coe_vars]

/-- The variable set of `posEmbedFS φ f` is `insert f φ.varSet`. -/
@[simp, grind =]
theorem varSet_posEmbedFS (φ : IntModalFormula ℕ) (f : ℕ) :
    (posEmbedFS φ f).varSet = insert f φ.varSet := by
  rw [← IntModalFormula.coe_vars, vars_posEmbedFS, Finset.coe_insert, IntModalFormula.coe_vars]

private theorem symbolLength_var_le_of_mem_varSet {φ : IntModalFormula ℕ} {p : ℕ}
    (hp : p ∈ φ.varSet) : (IntModalFormula.var p).symbolLength ≤ φ.symbolLength := by
  induction φ with
  | var q =>
    simp only [IntModalFormula.varSet_var, Set.mem_singleton_iff] at hp
    subst hp
    exact le_rfl
  | bot => exact False.elim hp
  | and a b iha ihb | or a b iha ihb | imp a b iha ihb =>
    simp only [IntModalFormula.varSet_and, IntModalFormula.varSet_or, IntModalFormula.varSet_imp,
      Set.mem_union] at hp
    simp only [IntModalFormula.symbolLength_and, IntModalFormula.symbolLength_or,
      IntModalFormula.symbolLength_imp]
    rcases hp with h | h
    · exact (iha h).trans (by omega)
    · exact (ihb h).trans (by omega)
  | dia a ih | box a ih =>
    simp only [IntModalFormula.varSet_dia, IntModalFormula.varSet_box] at hp
    simp only [IntModalFormula.symbolLength_dia, IntModalFormula.symbolLength_box]
    exact (ih hp).trans (by omega)

private theorem varList_length_le_symbolLength (φ : IntModalFormula ℕ) :
    φ.varList.length ≤ φ.symbolLength := by
  have h1 : φ.varList.length ≤ φ.astSize := by
    induction φ with
    | var _ => simp
    | bot => simp
    | and a b iha ihb | or a b iha ihb | imp a b iha ihb =>
      simp only [IntModalFormula.varList_and, IntModalFormula.varList_or,
        IntModalFormula.varList_imp, List.length_append, IntModalFormula.astSize_and,
        IntModalFormula.astSize_or, IntModalFormula.astSize_imp]
      omega
    | dia _ ih | box _ ih =>
      simp only [IntModalFormula.varList_dia, IntModalFormula.varList_box,
        IntModalFormula.astSize_dia, IntModalFormula.astSize_box]
      omega
  exact h1.trans φ.astSize_le_symbolLength

private lemma mul_two_mul_sub_one_add (S : ℕ) :
    S * (2 * S - 1) + S = 2 * S ^ 2 := by
  cases S with
  | zero => rfl
  | succ k =>
    have h1 : 2 * (k + 1) - 1 + 1 = 2 * (k + 1) := by omega
    calc
      (k + 1) * (2 * (k + 1) - 1) + (k + 1)
        = (k + 1) * (2 * (k + 1) - 1 + 1) := (Nat.mul_succ (k + 1) (2 * (k + 1) - 1)).symm
      _ = (k + 1) * (2 * (k + 1)) := by rw [h1]
      _ = 2 * (k + 1) ^ 2 := by rw [Nat.pow_two, Nat.mul_left_comm]

private lemma le_cube_of_four_le {S : ℕ} (hS : 4 ≤ S) :
    S ≤ S ^ 3 ∧ 4 * S ^ 2 ≤ S ^ 3 ∧ 4 ≤ S ^ 2 := by
  have hle : S ≤ S ^ 2 := by
    calc
      S = S * 1 := (Nat.mul_one S).symm
      _ ≤ S * S := Nat.mul_le_mul_left S (by omega)
      _ = S ^ 2 := (Nat.pow_two S).symm
  have hsq : 16 ≤ S ^ 2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul hS hS
  have hcb : 4 * S ^ 2 ≤ S ^ 3 := by
    rw [Nat.pow_succ' (n := 2)]
    exact Nat.mul_le_mul_right (S ^ 2) hS
  omega

private lemma four_le_embedBase (φ : IntModalFormula ℕ) (f : ℕ) :
    4 ≤ φ.symbolLength + (IntModalFormula.var f).symbolLength + 1 := by
  have h1 := φ.symbolLength_pos
  have h2 := IntModalFormula.two_le_symbolLength_var f
  omega

private theorem symbolLength_substBot_le_sq (φ : IntModalFormula ℕ) (f : ℕ) :
    (φ.substBot f).symbolLength ≤
      (φ.symbolLength + (IntModalFormula.var f).symbolLength + 1) ^ 2 := by
  calc
    (φ.substBot f).symbolLength
      ≤ φ.symbolLength * (IntModalFormula.var f).symbolLength :=
        IntModalFormula.symbolLength_substBot_le f φ
    _ ≤ (φ.symbolLength + (IntModalFormula.var f).symbolLength + 1) *
          (φ.symbolLength + (IntModalFormula.var f).symbolLength + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
    _ = (φ.symbolLength + (IntModalFormula.var f).symbolLength + 1) ^ 2 := (Nat.pow_two _).symm

private theorem mul_add_var_le_sq (φ : IntModalFormula ℕ) (f : ℕ) :
    φ.symbolLength * (φ.symbolLength + (IntModalFormula.var f).symbolLength + 1) +
      (IntModalFormula.var f).symbolLength + 1 ≤
      (φ.symbolLength + (IntModalFormula.var f).symbolLength + 1) ^ 2 := by
  have hpos : 1 ≤ φ.symbolLength + (IntModalFormula.var f).symbolLength + 1 := by omega
  have h1 : (IntModalFormula.var f).symbolLength + 1 ≤
      ((IntModalFormula.var f).symbolLength + 1) *
        (φ.symbolLength + (IntModalFormula.var f).symbolLength + 1) :=
    Nat.le_mul_of_pos_right _ hpos
  have h2 : φ.symbolLength * (φ.symbolLength + (IntModalFormula.var f).symbolLength + 1) +
      ((IntModalFormula.var f).symbolLength + 1) *
        (φ.symbolLength + (IntModalFormula.var f).symbolLength + 1) =
      (φ.symbolLength + (IntModalFormula.var f).symbolLength + 1) ^ 2 := by
    rw [← Nat.add_mul, Nat.add_assoc, ← Nat.pow_two]
  omega

private theorem symbolLength_posEmbedF1_le (φ : IntModalFormula ℕ) (f : ℕ) :
    (posEmbedF1 φ f).symbolLength ≤
      (φ.symbolLength + (IntModalFormula.var f).symbolLength + 1) ^ 2 := by
  have hmd : φ.modalDepth + 1 ≤ φ.symbolLength := φ.modalDepth_lt_symbolLength
  have hdia := IntModalFormula.symbolLength_diaLe_le φ.modalDepth (.var f)
  have hmul : (φ.modalDepth + 1) * ((IntModalFormula.var f).symbolLength + φ.modalDepth + 1) ≤
      φ.symbolLength * (φ.symbolLength + (IntModalFormula.var f).symbolLength + 1) :=
    Nat.mul_le_mul hmd (by omega)
  have hadd : (posEmbedF1 φ f).symbolLength ≤
      φ.symbolLength * (φ.symbolLength + (IntModalFormula.var f).symbolLength + 1) +
        (IntModalFormula.var f).symbolLength + 1 := by
    rw [posEmbedF1_def, IntModalFormula.symbolLength_imp]
    omega
  exact hadd.trans (mul_add_var_le_sq φ f)

private theorem symbolLength_posEmbedF2_le (φ : IntModalFormula ℕ) (f : ℕ) :
    (posEmbedF2 φ f).symbolLength ≤
      (φ.symbolLength + (IntModalFormula.var f).symbolLength + 1) ^ 2 := by
  have hmd : φ.modalDepth + 1 ≤ φ.symbolLength := φ.modalDepth_lt_symbolLength
  have hbox := IntModalFormula.symbolLength_boxLe_le φ.modalDepth (.var f)
  have hmul : (φ.modalDepth + 1) * ((IntModalFormula.var f).symbolLength + φ.modalDepth + 1) ≤
      φ.symbolLength * (φ.symbolLength + (IntModalFormula.var f).symbolLength + 1) :=
    Nat.mul_le_mul hmd (by omega)
  have hadd : (posEmbedF2 φ f).symbolLength ≤
      φ.symbolLength * (φ.symbolLength + (IntModalFormula.var f).symbolLength + 1) +
        (IntModalFormula.var f).symbolLength + 1 := by
    rw [posEmbedF2_def, IntModalFormula.symbolLength_imp]
    omega
  exact hadd.trans (mul_add_var_le_sq φ f)

private theorem symbolLength_posEmbedF4_le (φ : IntModalFormula ℕ) (f : ℕ) :
    (posEmbedF4 φ f).symbolLength ≤
      2 * (φ.symbolLength + (IntModalFormula.var f).symbolLength + 1) ^ 2 := by
  have hmd : φ.modalDepth + 1 ≤ φ.symbolLength := φ.modalDepth_lt_symbolLength
  have hbox := IntModalFormula.symbolLength_boxLe_le φ.modalDepth
    ((IntModalFormula.var f).imp (IntModalFormula.dia (.var f)))
  have hinner :
      ((IntModalFormula.var f).imp (IntModalFormula.dia (.var f))).symbolLength +
        φ.modalDepth + 1 ≤
      2 * (φ.symbolLength + (IntModalFormula.var f).symbolLength + 1) := by
    simp only [IntModalFormula.symbolLength_imp, IntModalFormula.symbolLength_dia]
    omega
  have hmul :
      (φ.modalDepth + 1) *
        (((IntModalFormula.var f).imp (IntModalFormula.dia (.var f))).symbolLength +
          φ.modalDepth + 1) ≤
      (φ.symbolLength + (IntModalFormula.var f).symbolLength + 1) *
        (2 * (φ.symbolLength + (IntModalFormula.var f).symbolLength + 1)) :=
    Nat.mul_le_mul (by omega) hinner
  rw [posEmbedF4_def]
  calc
    (IntModalFormula.boxLe φ.modalDepth
      ((IntModalFormula.var f).imp (IntModalFormula.dia (.var f)))).symbolLength
      ≤ (φ.symbolLength + (IntModalFormula.var f).symbolLength + 1) *
          (2 * (φ.symbolLength + (IntModalFormula.var f).symbolLength + 1)) := hbox.trans hmul
    _ = 2 * (φ.symbolLength + (IntModalFormula.var f).symbolLength + 1) ^ 2 := by
      rw [Nat.pow_two, Nat.mul_left_comm]

private theorem sum_map_le_mul_of_le {α : Type*} (l : List α) (g : α → ℕ) (B : ℕ)
    (h : ∀ x ∈ l, g x ≤ B) : (l.map g).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have ha : g a ≤ B := h a List.mem_cons_self
    have htl : (tl.map g).sum ≤ tl.length * B := ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    omega

private theorem symbolLength_posEmbedF3_le (φ : IntModalFormula ℕ) (f : ℕ) :
    (posEmbedF3 φ f).symbolLength ≤
      2 * (φ.symbolLength + (IntModalFormula.var f).symbolLength + 1) ^ 3 := by
  have hS := four_le_embedBase φ f
  have ⟨hcb, _, _⟩ := le_cube_of_four_le hS
  rcases h : φ.varList.dedup with _ | ⟨a, tl⟩
  · rw [posEmbedF3_def, h]
    dsimp only
    simp only [IntModalFormula.symbolLength_imp]
    omega
  · rw [posEmbedF3_def, h]
    dsimp only
    let l' := (a :: tl).map fun p ↦
      IntModalFormula.boxLe φ.modalDepth ((IntModalFormula.var f).imp (.var p))
    have hl' : l' ≠ [] := by simp [l']
    have hsum := IntModalFormula.symbolLength_conjList_add_one hl'
    have hmd : φ.modalDepth + 1 ≤ φ.symbolLength := φ.modalDepth_lt_symbolLength
    have hterm : ∀ χ ∈ l', χ.symbolLength + 1 ≤
        2 * (φ.symbolLength + (IntModalFormula.var f).symbolLength + 1) ^ 2 := by
      intro χ hχ
      rcases List.mem_map.mp hχ with ⟨p, hp, rfl⟩
      have hp_mem : p ∈ φ.varSet :=
        IntModalFormula.mem_varList_iff.mp (List.mem_dedup.mp (h ▸ hp))
      have hp_len : (IntModalFormula.var p).symbolLength ≤ φ.symbolLength :=
        symbolLength_var_le_of_mem_varSet hp_mem
      have hbox :=
        IntModalFormula.symbolLength_boxLe_le φ.modalDepth ((IntModalFormula.var f).imp (.var p))
      have hinner : ((IntModalFormula.var f).imp (.var p)).symbolLength + φ.modalDepth + 1 ≤
          2 * (φ.symbolLength + (IntModalFormula.var f).symbolLength + 1) - 1 := by
        simp only [IntModalFormula.symbolLength_imp]
        omega
      have hmul :
          (φ.modalDepth + 1) *
            (((IntModalFormula.var f).imp (.var p)).symbolLength + φ.modalDepth + 1) ≤
          (φ.symbolLength + (IntModalFormula.var f).symbolLength + 1) *
            (2 * (φ.symbolLength + (IntModalFormula.var f).symbolLength + 1) - 1) :=
        Nat.mul_le_mul (by omega) hinner
      have hbox' := hbox.trans hmul
      have hsub :=
        mul_two_mul_sub_one_add (φ.symbolLength + (IntModalFormula.var f).symbolLength + 1)
      omega
    have hbound := sum_map_le_mul_of_le l' (fun χ ↦ χ.symbolLength + 1)
      (2 * (φ.symbolLength + (IntModalFormula.var f).symbolLength + 1) ^ 2) hterm
    have hlen : l'.length ≤ φ.symbolLength + (IntModalFormula.var f).symbolLength + 1 := by
      have hd : φ.varList.dedup.length ≤ φ.varList.length :=
        (List.dedup_sublist φ.varList).length_le
      have hv : φ.varList.length ≤ φ.symbolLength := varList_length_le_symbolLength φ
      have hla : l'.length = (a :: tl).length := List.length_map _
      rw [← h] at hla
      omega
    have hmul2 := Nat.mul_le_mul_right
      (2 * (φ.symbolLength + (IntModalFormula.var f).symbolLength + 1) ^ 2) hlen
    have hpow3 :
        (φ.symbolLength + (IntModalFormula.var f).symbolLength + 1) *
          (2 * (φ.symbolLength + (IntModalFormula.var f).symbolLength + 1) ^ 2) =
        2 * (φ.symbolLength + (IntModalFormula.var f).symbolLength + 1) ^ 3 := by
      rw [Nat.mul_left_comm, ← Nat.pow_succ' (n := 2)]
    change (IntModalFormula.conjList l').symbolLength ≤
      2 * (φ.symbolLength + (IntModalFormula.var f).symbolLength + 1) ^ 3
    omega

private theorem symbolLength_posEmbedF_le (φ : IntModalFormula ℕ) (f : ℕ) :
    (posEmbedF φ f).symbolLength ≤
      2 * (φ.symbolLength + (IntModalFormula.var f).symbolLength + 1) ^ 3 +
        2 * (φ.symbolLength + (IntModalFormula.var f).symbolLength + 1) ^ 2 + 2 := by
  have hf1 := symbolLength_posEmbedF1_le φ f
  have hf2 := symbolLength_posEmbedF2_le φ f
  have hf3 := symbolLength_posEmbedF3_le φ f
  rw [posEmbedF_def, IntModalFormula.symbolLength_and, IntModalFormula.symbolLength_and]
  omega

/-- Polynomial symbol-length bound for the $\mathbf{MIPC}$ positive embedding `posEmbedMIPC φ f`. -/
theorem symbolLength_posEmbedMIPC_le (φ : IntModalFormula ℕ) (f : ℕ) :
    (posEmbedMIPC φ f).symbolLength ≤
      4 * (φ.symbolLength + (IntModalFormula.var f).symbolLength + 1) ^ 3 := by
  have ⟨_, hsq, h4⟩ := le_cube_of_four_le (four_le_embedBase φ f)
  have hf := symbolLength_posEmbedF_le φ f
  have hbot := symbolLength_substBot_le_sq φ f
  rw [posEmbedMIPC_def, IntModalFormula.symbolLength_imp]
  omega

/-- Polynomial symbol-length bound for the repaired positive embedding `posEmbedFS φ f`. -/
theorem symbolLength_posEmbedFS_le (φ : IntModalFormula ℕ) (f : ℕ) :
    (posEmbedFS φ f).symbolLength ≤
      4 * (φ.symbolLength + (IntModalFormula.var f).symbolLength + 1) ^ 3 := by
  have ⟨_, hsq, h4⟩ := le_cube_of_four_le (four_le_embedBase φ f)
  have hf := symbolLength_posEmbedF_le φ f
  have hf4 := symbolLength_posEmbedF4_le φ f
  have hbot := symbolLength_substBot_le_sq φ f
  rw [posEmbedFS_def, IntModalFormula.symbolLength_imp, posEmbedFFS_def,
    IntModalFormula.symbolLength_and]
  omega

/-! ### Semantic Characterizations and Backward Direction -/

section Semantics
variable {W : Type*} {Δ : Type*} [PartialOrder W]

/-- Forcing characterization of `posEmbedF1 φ f`. -/
theorem forces_posEmbedF1_iff (F : FSFrame W Δ) (V : FSValuation F ℕ) (w : W) (x : Δ)
    (φ : IntModalFormula ℕ) (f : ℕ) :
    IntModalFormula.Forces F V w x (posEmbedF1 φ f) ↔
      ∀ ⦃u : W⦄, w ≤ u →
        IntModalFormula.Forces F V u x (IntModalFormula.diaLe φ.modalDepth (.var f)) →
          IntModalFormula.Forces F V u x (.var f) := by
  rw [posEmbedF1_def, IntModalFormula.forces_imp]

/-- Forcing characterization of `posEmbedF2 φ f`. -/
theorem forces_posEmbedF2_iff (F : FSFrame W Δ) (V : FSValuation F ℕ) (w : W) (x : Δ)
    (φ : IntModalFormula ℕ) (f : ℕ) :
    IntModalFormula.Forces F V w x (posEmbedF2 φ f) ↔
      ∀ ⦃u : W⦄, w ≤ u → IntModalFormula.Forces F V u x (.var f) →
        IntModalFormula.Forces F V u x (IntModalFormula.boxLe φ.modalDepth (.var f)) := by
  rw [posEmbedF2_def, IntModalFormula.forces_imp]

/-- Forcing characterization of `posEmbedF3 φ f`. -/
theorem forces_posEmbedF3_iff (F : FSFrame W Δ) (V : FSValuation F ℕ) (w : W) (x : Δ)
    (φ : IntModalFormula ℕ) (f : ℕ) :
    IntModalFormula.Forces F V w x (posEmbedF3 φ f) ↔
      ∀ p ∈ φ.varSet,
        IntModalFormula.Forces F V w x
          (IntModalFormula.boxLe φ.modalDepth ((IntModalFormula.var f).imp (.var p))) := by
  rcases h : φ.varList.dedup with _ | ⟨a, tl⟩
  · rw [posEmbedF3_def, h]
    dsimp only
    constructor
    · intro _ p hp
      have hmem : p ∈ φ.varList.dedup := List.mem_dedup.mpr (IntModalFormula.mem_varList_iff.mpr hp)
      rw [h] at hmem
      exact False.elim (List.not_mem_nil hmem)
    · intro _ _ _ hf
      exact hf
  · rw [posEmbedF3_def, h]
    dsimp only
    rw [IntModalFormula.forces_conjList]
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    constructor
    · intro hfor p hp
      have hmem : p ∈ φ.varList.dedup := List.mem_dedup.mpr (IntModalFormula.mem_varList_iff.mpr hp)
      rw [h] at hmem
      exact hfor p hmem
    · intro hfor p hp
      have hmem : p ∈ φ.varList.dedup := h ▸ hp
      exact hfor p (IntModalFormula.mem_varList_iff.mp (List.mem_dedup.mp hmem))

/-- Forcing characterization of `posEmbedF4 φ f`. -/
theorem forces_posEmbedF4_iff (F : FSFrame W Δ) (V : FSValuation F ℕ) (w : W) (x : Δ)
    (φ : IntModalFormula ℕ) (f : ℕ) :
    IntModalFormula.Forces F V w x (posEmbedF4 φ f) ↔
      IntModalFormula.Forces F V w x
        (IntModalFormula.boxLe φ.modalDepth
          ((IntModalFormula.var f).imp (IntModalFormula.dia (.var f)))) :=
  Iff.rfl

private def clearVarVal {F : FSFrame W Δ} (V : FSValuation F ℕ) (f : ℕ) : FSValuation F ℕ :=
  V.update f (fun _ ↦ ∅) (fun _ ↦ Set.empty_subset _) (fun _ _ _ ↦ Set.Subset.rfl)

private lemma clearVarVal_self {F : FSFrame W Δ} (V : FSValuation F ℕ) (f : ℕ) (w : W) :
    (clearVarVal V f).val w f = ∅ :=
  FSValuation.update_val_self V f _ _ _ w

private lemma clearVarVal_ne {F : FSFrame W Δ} (V : FSValuation F ℕ) {f p : ℕ} (hp : p ≠ f)
    (w : W) : (clearVarVal V f).val w p = V.val w p :=
  FSValuation.update_val_ne V hp _ _ _ w

private theorem forces_substBot_clearVarVal (F : FSFrame W Δ) (V : FSValuation F ℕ) (f : ℕ)
    {ψ : IntModalFormula ℕ} (hψ : f ∉ ψ.varSet) (w : W) (x : Δ) :
    IntModalFormula.Forces F (clearVarVal V f) w x (ψ.substBot f) ↔
      IntModalFormula.Forces F V w x ψ := by
  induction ψ generalizing w x with
  | var p =>
    have hne : p ≠ f := fun heq ↦ hψ (by simp [heq])
    simp [IntModalFormula.substBot_var, IntModalFormula.forces_var, clearVarVal_ne V hne]
  | bot =>
    simp [IntModalFormula.substBot_bot, IntModalFormula.forces_var, clearVarVal_self]
  | and a b iha ihb =>
    simp only [IntModalFormula.varSet_and, Set.mem_union, not_or] at hψ
    simp only [IntModalFormula.substBot_and, IntModalFormula.forces_and, iha hψ.1, ihb hψ.2]
  | or a b iha ihb =>
    simp only [IntModalFormula.varSet_or, Set.mem_union, not_or] at hψ
    simp only [IntModalFormula.substBot_or, IntModalFormula.forces_or, iha hψ.1, ihb hψ.2]
  | imp a b iha ihb =>
    simp only [IntModalFormula.varSet_imp, Set.mem_union, not_or] at hψ
    simp only [IntModalFormula.substBot_imp, IntModalFormula.forces_imp]
    exact forall_congr' fun v ↦ imp_congr_right fun _ ↦ imp_congr (iha hψ.1 v x) (ihb hψ.2 v x)
  | dia a ih =>
    simp only [IntModalFormula.varSet_dia] at hψ
    simp only [IntModalFormula.substBot_dia, IntModalFormula.forces_dia]
    exact exists_congr fun y ↦ and_congr_right fun _ ↦ ih hψ w y
  | box a ih =>
    simp only [IntModalFormula.varSet_box] at hψ
    simp only [IntModalFormula.substBot_box, IntModalFormula.forces_box]
    exact forall_congr' fun v ↦ imp_congr_right fun _ ↦ forall_congr' fun y ↦
      imp_congr_right fun _ ↦ ih hψ v y

private theorem forces_posEmbedFFS_clearVarVal (F : FSFrame W Δ) (V : FSValuation F ℕ)
    (φ : IntModalFormula ℕ) (f : ℕ) (w : W) (x : Δ) :
    IntModalFormula.Forces F (clearVarVal V f) w x (posEmbedFFS φ f) := by
  have hbot : ∀ (v : W) (y : Δ), ¬ IntModalFormula.Forces F (clearVarVal V f) v y (.var f) := by
    intro v y hy
    rw [IntModalFormula.forces_var, clearVarVal_self] at hy
    exact hy
  rw [posEmbedFFS_def, IntModalFormula.forces_and, posEmbedF_def, IntModalFormula.forces_and,
    IntModalFormula.forces_and]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [forces_posEmbedF1_iff]
    intro u _ hdia
    rw [IntModalFormula.forces_diaLe_iff] at hdia
    rcases hdia with ⟨_, _, y, _, hy⟩
    exact False.elim (hbot u y hy)
  · rw [forces_posEmbedF2_iff]
    intro u _ hf
    exact False.elim (hbot u x hf)
  · rw [forces_posEmbedF3_iff]
    intro p _
    rw [IntModalFormula.forces_boxLe_iff]
    intro _ _ v _ y _ u _ hf
    exact False.elim (hbot u y hf)
  · rw [forces_posEmbedF4_iff, IntModalFormula.forces_boxLe_iff]
    intro _ _ v _ y _ u _ hf
    exact False.elim (hbot u y hf)

private theorem mem_fsLogic_of_posEmbedFS {φ : IntModalFormula ℕ} {f : ℕ} (hf : f ∉ φ.varSet)
    (h : posEmbedFS φ f ∈ fsLogic ℕ) : φ ∈ fsLogic ℕ := by
  intro W Δ _ F V w₀ x₀ hx₀
  have hfor :=
    h W Δ F (clearVarVal V f) w₀ x₀ hx₀ le_rfl (forces_posEmbedFFS_clearVarVal F V φ f w₀ x₀)
  exact (forces_substBot_clearVarVal F V f hf w₀ x₀).mp hfor

private theorem mem_fsLogic_of_posEmbedMIPC {φ : IntModalFormula ℕ} {f : ℕ} (hf : f ∉ φ.varSet)
    (h : posEmbedMIPC φ f ∈ fsLogic ℕ) : φ ∈ fsLogic ℕ := by
  intro W Δ _ F V w₀ x₀ hx₀
  have hF : IntModalFormula.Forces F (clearVarVal V f) w₀ x₀ (posEmbedF φ f) :=
    ((IntModalFormula.forces_and F (clearVarVal V f) w₀ x₀ _ _).mp
      (forces_posEmbedFFS_clearVarVal F V φ f w₀ x₀)).1
  have hfor := h W Δ F (clearVarVal V f) w₀ x₀ hx₀ le_rfl hF
  exact (forces_substBot_clearVarVal F V f hf w₀ x₀).mp hfor

private theorem mem_mipcLogic_of_posEmbedMIPC {φ : IntModalFormula ℕ} {f : ℕ} (hf : f ∉ φ.varSet)
    (h : posEmbedMIPC φ f ∈ mipcLogic ℕ) : φ ∈ mipcLogic ℕ := by
  intro W Δ _ F hMIPC V w₀ x₀ hx₀
  have hF : IntModalFormula.Forces F (clearVarVal V f) w₀ x₀ (posEmbedF φ f) :=
    ((IntModalFormula.forces_and F (clearVarVal V f) w₀ x₀ _ _).mp
      (forces_posEmbedFFS_clearVarVal F V φ f w₀ x₀)).1
  have hfor := h W Δ F hMIPC (clearVarVal V f) w₀ x₀ hx₀ le_rfl hF
  exact (forces_substBot_clearVarVal F V f hf w₀ x₀).mp hfor

private theorem mem_mipcLogic_of_posEmbedFS {φ : IntModalFormula ℕ} {f : ℕ} (hf : f ∉ φ.varSet)
    (h : posEmbedFS φ f ∈ mipcLogic ℕ) : φ ∈ mipcLogic ℕ := by
  intro W Δ _ F hMIPC V w₀ x₀ hx₀
  have hfor := h W Δ F hMIPC (clearVarVal V f) w₀ x₀ hx₀ le_rfl
    (forces_posEmbedFFS_clearVarVal F V φ f w₀ x₀)
  exact (forces_substBot_clearVarVal F V f hf w₀ x₀).mp hfor

/-! ### Forward Direction via Bounded-Depth Subframe Restriction -/

private lemma relPow_succ_right {S : Δ → Δ → Prop} {d : ℕ} {x y z : Δ}
    (hxy : relPow S d x y) (hyz : S y z) : relPow S (d + 1) x z :=
  (relPow_add S d 1 x z).mpr ⟨y, hxy, (relPow_one S y z).mpr hyz⟩

private theorem forces_substBot_collapse (F : FSFrame W Δ) (V : FSValuation F ℕ)
    {φ : IntModalFormula ℕ} {f : ℕ} {v₀ : W} {x₀ : Δ}
    (hF2 : IntModalFormula.Forces F V v₀ x₀ (posEmbedF2 φ f))
    (hF3 : IntModalFormula.Forces F V v₀ x₀ (posEmbedF3 φ f))
    (hF4 : IntModalFormula.Forces F V v₀ x₀ (posEmbedF4 φ f))
    {ψ : IntModalFormula ℕ} {u : W} {d : ℕ} {z : Δ}
    (hvu : v₀ ≤ u) (hf_ux : IntModalFormula.Forces F V u x₀ (.var f))
    (hrel : relPow (F.rel u) d x₀ z) (hmd : d + ψ.modalDepth ≤ φ.modalDepth)
    (hvar : ψ.varSet ⊆ φ.varSet) :
    IntModalFormula.Forces F V u z (ψ.substBot f) := by
  induction ψ generalizing u d z with
  | var p =>
    have hp : p ∈ φ.varSet := hvar (Set.mem_singleton p)
    have hbox2 := ((forces_posEmbedF2_iff F V v₀ x₀ φ f).mp hF2) hvu hf_ux
    have hfz : IntModalFormula.Forces F V u z (.var f) :=
      (IntModalFormula.forces_boxLe_iff V u x₀ φ.modalDepth (.var f)).mp hbox2 d
        (by simp only [IntModalFormula.modalDepth_var, add_zero] at hmd; exact hmd)
        le_rfl hrel
    have hbox3 := ((forces_posEmbedF3_iff F V v₀ x₀ φ f).mp hF3) p hp
    have himp := (IntModalFormula.forces_boxLe_iff V v₀ x₀ φ.modalDepth
      ((IntModalFormula.var f).imp (.var p))).mp
      hbox3 d (by simp only [IntModalFormula.modalDepth_var, add_zero] at hmd; exact hmd)
      hvu hrel
    exact himp le_rfl hfz
  | bot =>
    have hbox2 := ((forces_posEmbedF2_iff F V v₀ x₀ φ f).mp hF2) hvu hf_ux
    rw [IntModalFormula.substBot_bot]
    exact (IntModalFormula.forces_boxLe_iff V u x₀ φ.modalDepth (.var f)).mp hbox2 d
      (by simp only [IntModalFormula.modalDepth_bot, add_zero] at hmd; exact hmd)
      le_rfl hrel
  | and a b iha ihb =>
    simp only [IntModalFormula.modalDepth_and] at hmd
    simp only [IntModalFormula.varSet_and, Set.union_subset_iff] at hvar
    exact ⟨iha hvu hf_ux hrel (by omega) hvar.1, ihb hvu hf_ux hrel (by omega) hvar.2⟩
  | or a b iha ihb =>
    simp only [IntModalFormula.modalDepth_or] at hmd
    simp only [IntModalFormula.varSet_or, Set.union_subset_iff] at hvar
    exact Or.inl (iha hvu hf_ux hrel (by omega) hvar.1)
  | imp a b _ ihb =>
    simp only [IntModalFormula.modalDepth_imp] at hmd
    simp only [IntModalFormula.varSet_imp, Set.union_subset_iff] at hvar
    intro v huv _
    exact ihb (hvu.trans huv) (hf_ux.mono huv) (F.relPow_mono huv hrel) (by omega) hvar.2
  | dia a ih =>
    simp only [IntModalFormula.modalDepth_dia] at hmd
    simp only [IntModalFormula.varSet_dia] at hvar
    have hbox2 := ((forces_posEmbedF2_iff F V v₀ x₀ φ f).mp hF2) hvu hf_ux
    have hfz : IntModalFormula.Forces F V u z (.var f) :=
      (IntModalFormula.forces_boxLe_iff V u x₀ φ.modalDepth (.var f)).mp hbox2 d (by omega)
        le_rfl hrel
    have hbox4 := (IntModalFormula.forces_boxLe_iff V v₀ x₀ φ.modalDepth
      ((IntModalFormula.var f).imp (IntModalFormula.dia (.var f)))).mp
      ((forces_posEmbedF4_iff F V v₀ x₀ φ f).mp hF4) d (by omega) hvu hrel
    rcases hbox4 le_rfl hfz with ⟨z', hzz', _⟩
    exact ⟨z', hzz', ih hvu hf_ux (relPow_succ_right hrel hzz') (by omega) hvar⟩
  | box a ih =>
    simp only [IntModalFormula.modalDepth_box] at hmd
    simp only [IntModalFormula.varSet_box] at hvar
    intro v huv z' hzz'
    exact ih (hvu.trans huv) (hf_ux.mono huv)
      (relPow_succ_right (F.relPow_mono huv hrel) hzz') (by omega) hvar

private def restrictFrame (F : FSFrame W Δ) (V : FSValuation F ℕ) (f : ℕ) (v₀ : W) (x₀ : Δ)
    (hv₀ : ¬ IntModalFormula.Forces F V v₀ x₀ (.var f)) :
    FSFrame {u : W // v₀ ≤ u ∧ ¬ IntModalFormula.Forces F V u x₀ (.var f)} Δ where
  nonemptyW := ⟨⟨v₀, le_rfl, hv₀⟩⟩
  domain u := F.domain u.1
  domain_nonempty u := F.domain_nonempty u.1
  domain_mono _ _ huv := F.domain_mono huv
  relSet u := F.relSet u.1
  relSet_subset_left _ _ _ h := F.relSet_subset_left h
  relSet_subset_right _ _ _ h := F.relSet_subset_right h
  relSet_mono _ _ huv := F.relSet_mono huv

private lemma isMIPC_restrictFrame (F : FSFrame W Δ) (hMIPC : F.IsMIPC) (V : FSValuation F ℕ)
    (f : ℕ) (v₀ : W) (x₀ : Δ) (hv₀ : ¬ IntModalFormula.Forces F V v₀ x₀ (.var f)) :
    (restrictFrame F V f v₀ x₀ hv₀).IsMIPC :=
  fun _ _ _ hx hy ↦ hMIPC hx hy

private def restrictValuation (F : FSFrame W Δ) (V : FSValuation F ℕ) (f : ℕ) (v₀ : W) (x₀ : Δ)
    (hv₀ : ¬ IntModalFormula.Forces F V v₀ x₀ (.var f)) :
    FSValuation (restrictFrame F V f v₀ x₀ hv₀) ℕ where
  val u p := V.val u.1 p
  subset_domain u p := V.subset_domain u.1 p
  mono _ _ huv p := V.mono huv p

private theorem forces_restrictFrame_iff (F : FSFrame W Δ) (V : FSValuation F ℕ)
    {φ : IntModalFormula ℕ} {f : ℕ} {v₀ : W} {x₀ : Δ}
    (hv₀ : ¬ IntModalFormula.Forces F V v₀ x₀ (.var f))
    (hFFS : IntModalFormula.Forces F V v₀ x₀ (posEmbedFFS φ f))
    {ψ : IntModalFormula ℕ}
    {u' : {u : W // v₀ ≤ u ∧ ¬ IntModalFormula.Forces F V u x₀ (.var f)}}
    {d : ℕ} {z : Δ} (hrel : relPow (F.rel u'.1) d x₀ z)
    (hmd : d + ψ.modalDepth ≤ φ.modalDepth) (hvar : ψ.varSet ⊆ φ.varSet) :
    IntModalFormula.Forces (restrictFrame F V f v₀ x₀ hv₀)
      (restrictValuation F V f v₀ x₀ hv₀) u' z ψ ↔
      IntModalFormula.Forces F V u'.1 z (ψ.substBot f) := by
  have hF1 : IntModalFormula.Forces F V v₀ x₀ (posEmbedF1 φ f) := hFFS.1.1.1
  have hF2 : IntModalFormula.Forces F V v₀ x₀ (posEmbedF2 φ f) := hFFS.1.1.2
  have hF3 : IntModalFormula.Forces F V v₀ x₀ (posEmbedF3 φ f) := hFFS.1.2
  have hF4 : IntModalFormula.Forces F V v₀ x₀ (posEmbedF4 φ f) := hFFS.2
  induction ψ generalizing u' d z with
  | var p => rfl
  | bot =>
    rw [IntModalFormula.substBot_bot, IntModalFormula.forces_bot, false_iff]
    intro hfz
    have hdia : IntModalFormula.Forces F V u'.1 x₀ (IntModalFormula.diaLe φ.modalDepth (.var f)) :=
      (IntModalFormula.forces_diaLe_iff V u'.1 x₀ φ.modalDepth (.var f)).mpr
        ⟨d, by simp only [IntModalFormula.modalDepth_bot, add_zero] at hmd; exact hmd,
          z, hrel, hfz⟩
    exact u'.2.2 (((forces_posEmbedF1_iff F V v₀ x₀ φ f).mp hF1) u'.2.1 hdia)
  | and a b iha ihb =>
    simp only [IntModalFormula.modalDepth_and] at hmd
    simp only [IntModalFormula.varSet_and, Set.union_subset_iff] at hvar
    exact and_congr (iha hrel (by omega) hvar.1) (ihb hrel (by omega) hvar.2)
  | or a b iha ihb =>
    simp only [IntModalFormula.modalDepth_or] at hmd
    simp only [IntModalFormula.varSet_or, Set.union_subset_iff] at hvar
    exact or_congr (iha hrel (by omega) hvar.1) (ihb hrel (by omega) hvar.2)
  | imp a b iha ihb =>
    simp only [IntModalFormula.modalDepth_imp] at hmd
    simp only [IntModalFormula.varSet_imp, Set.union_subset_iff] at hvar
    simp only [IntModalFormula.substBot_imp, IntModalFormula.forces_imp]
    constructor
    · intro h v huv ha
      by_cases hvf : IntModalFormula.Forces F V v x₀ (.var f)
      · exact forces_substBot_collapse F V hF2 hF3 hF4 (u'.2.1.trans huv) hvf
          (F.relPow_mono huv hrel) (by omega) hvar.2
      · let v' : {u : W // v₀ ≤ u ∧ ¬ IntModalFormula.Forces F V u x₀ (.var f)} :=
          ⟨v, u'.2.1.trans huv, hvf⟩
        have hrel' := F.relPow_mono huv hrel
        exact (ihb (u' := v') hrel' (by omega) hvar.2).mp
          (h (v := v') huv ((iha (u' := v') hrel' (by omega) hvar.1).mpr ha))
    · intro h u'' hu'u'' ha
      have hrel' := F.relPow_mono hu'u'' hrel
      exact (ihb hrel' (by omega) hvar.2).mpr
        (h hu'u'' ((iha hrel' (by omega) hvar.1).mp ha))
  | dia a ih =>
    simp only [IntModalFormula.modalDepth_dia] at hmd
    simp only [IntModalFormula.varSet_dia] at hvar
    simp only [IntModalFormula.substBot_dia, IntModalFormula.forces_dia]
    exact exists_congr fun z' ↦ and_congr_right fun hzz' ↦
      ih (relPow_succ_right hrel hzz') (by omega) hvar
  | box a ih =>
    simp only [IntModalFormula.modalDepth_box] at hmd
    simp only [IntModalFormula.varSet_box] at hvar
    simp only [IntModalFormula.substBot_box, IntModalFormula.forces_box]
    constructor
    · intro h v huv z' hzz'
      have hrel' := relPow_succ_right (F.relPow_mono huv hrel) hzz'
      by_cases hvf : IntModalFormula.Forces F V v x₀ (.var f)
      · exact forces_substBot_collapse F V hF2 hF3 hF4 (u'.2.1.trans huv) hvf
          hrel' (by omega) hvar
      · let v' : {u : W // v₀ ≤ u ∧ ¬ IntModalFormula.Forces F V u x₀ (.var f)} :=
          ⟨v, u'.2.1.trans huv, hvf⟩
        exact (ih (u' := v') hrel' (by omega) hvar).mp
          (h (v := v') (show u' ≤ v' from huv) hzz')
    · intro h u'' hu'u'' z' hzz'
      have hrel' := relPow_succ_right (F.relPow_mono hu'u'' hrel) hzz'
      exact (ih hrel' (by omega) hvar).mpr (h hu'u'' hzz')

private theorem forces_substBot_of_posEmbedFFS (F : FSFrame W Δ) (V : FSValuation F ℕ)
    {φ : IntModalFormula ℕ} {f : ℕ} {v₀ : W} {x₀ : Δ}
    (hFFS : IntModalFormula.Forces F V v₀ x₀ (posEmbedFFS φ f))
    (hsub : ∀ hv₀ : ¬ IntModalFormula.Forces F V v₀ x₀ (.var f),
      IntModalFormula.Forces (restrictFrame F V f v₀ x₀ hv₀)
        (restrictValuation F V f v₀ x₀ hv₀) ⟨v₀, le_rfl, hv₀⟩ x₀ φ) :
    IntModalFormula.Forces F V v₀ x₀ (φ.substBot f) := by
  by_cases hv₀ : IntModalFormula.Forces F V v₀ x₀ (.var f)
  · exact forces_substBot_collapse F V hFFS.1.1.2 hFFS.1.2 hFFS.2 le_rfl hv₀
      (d := 0) (z := x₀) ((relPow_zero (F.rel v₀) x₀ x₀).mpr rfl) (by omega) Set.Subset.rfl
  · exact (forces_restrictFrame_iff F V hv₀ hFFS (d := 0) (z := x₀)
      ((relPow_zero (F.rel v₀) x₀ x₀).mpr rfl) (by omega) Set.Subset.rfl).mp (hsub hv₀)

private theorem forces_posEmbedF4_of_isMIPC (F : FSFrame W Δ) (hMIPC : F.IsMIPC)
    (V : FSValuation F ℕ) {v₀ : W} {x₀ : Δ} (hx₀ : x₀ ∈ F.domain v₀)
    (φ : IntModalFormula ℕ) (f : ℕ) :
    IntModalFormula.Forces F V v₀ x₀ (posEmbedF4 φ f) := by
  rw [forces_posEmbedF4_iff, IntModalFormula.forces_boxLe_iff]
  intro k _ v hvv y hrel u hvu hf
  have hvy : y ∈ F.domain v := F.relPow_mem_domain_right (F.domain_mono hvv hx₀) hrel
  have huy : y ∈ F.domain u := F.domain_mono hvu hvy
  exact ⟨y, hMIPC huy huy, hf⟩

end Semantics

/-! ### Main Positive-Embedding Theorems and FS Counterexample -/

/-- Positive-fragment equivalence for $\mathbf{MIPC}$: for any fresh variable `f` not occurring
in `φ`, `φ` belongs to $\mathbf{MIPC}$ if and only if `posEmbedMIPC φ f` belongs to
$\mathbf{MIPC}$. -/
theorem mem_mipcLogic_iff_posEmbedMIPC {φ : IntModalFormula ℕ} {f : ℕ} (hf : f ∉ φ.varSet) :
    φ ∈ mipcLogic ℕ ↔ posEmbedMIPC φ f ∈ mipcLogic ℕ := by
  constructor
  · intro hφ W Δ _ F hMIPC V w₀ x₀ hx₀ v₀ hwv hF
    have hxv : x₀ ∈ F.domain v₀ := F.domain_mono hwv hx₀
    have hF4 := forces_posEmbedF4_of_isMIPC F hMIPC V hxv φ f
    refine forces_substBot_of_posEmbedFFS F V ⟨hF, hF4⟩ fun hv₀ ↦ ?_
    exact hφ {u : W // v₀ ≤ u ∧ ¬ IntModalFormula.Forces F V u x₀ (.var f)} Δ
      (restrictFrame F V f v₀ x₀ hv₀) (isMIPC_restrictFrame F hMIPC V f v₀ x₀ hv₀)
      (restrictValuation F V f v₀ x₀ hv₀) ⟨v₀, le_rfl, hv₀⟩ x₀ hxv
  · exact mem_mipcLogic_of_posEmbedMIPC hf

private def deadEndUnitFrame : FSFrame Unit Unit where
  nonemptyW := ⟨()⟩
  domain _ := Set.univ
  domain_nonempty _ := Set.univ_nonempty
  domain_mono _ _ _ := Set.Subset.rfl
  relSet _ := ∅
  relSet_subset_left _ _ _ h := h.elim
  relSet_subset_right _ _ _ h := h.elim
  relSet_mono _ _ _ := Set.Subset.rfl

/-- Counterexample showing that the unguarded positive embedding `posEmbedMIPC` fails for
$\mathbf{FS}$: for $\varphi = \bot \to \Diamond p_0$ and fresh variable $f = p_1$, $\varphi$ belongs
to $\mathbf{FS}$, whereas `posEmbedMIPC φ 1` is refuted on the one-world, one-point dead-end
$\mathbf{FS}$-frame. -/
theorem lem_positive_fs_counterexample :
    let φ := (IntModalFormula.bot).imp (IntModalFormula.dia (.var 0))
    1 ∉ φ.varSet ∧ φ ∈ fsLogic ℕ ∧ posEmbedMIPC φ 1 ∉ fsLogic ℕ := by
  intro φ
  refine ⟨by simp [φ], bot_imp_mem_fsLogic _, ?_⟩
  intro hmem
  let F := deadEndUnitFrame
  let V := FSValuation.univ F ℕ
  have hF1 : IntModalFormula.Forces F V () () (posEmbedF1 φ 1) := by
    rw [forces_posEmbedF1_iff]
    intro _ _ _
    trivial
  have hF2 : IntModalFormula.Forces F V () () (posEmbedF2 φ 1) := by
    rw [forces_posEmbedF2_iff]
    intro _ _ _
    rw [IntModalFormula.forces_boxLe_iff]
    intro k _ _ _ y hrel
    cases k with
    | zero => trivial
    | succ k =>
      rcases (relPow_succ _ k _ y).mp hrel with ⟨_, hfalse, _⟩
      exact hfalse.elim
  have hF3 : IntModalFormula.Forces F V () () (posEmbedF3 φ 1) := by
    rw [forces_posEmbedF3_iff]
    intro p _
    rw [IntModalFormula.forces_boxLe_iff]
    intro k _ _ _ y hrel _ _ _
    cases k with
    | zero => trivial
    | succ k =>
      rcases (relPow_succ _ k _ y).mp hrel with ⟨_, hfalse, _⟩
      exact hfalse.elim
  have hF : IntModalFormula.Forces F V () () (posEmbedF φ 1) := ⟨⟨hF1, hF2⟩, hF3⟩
  have hbot : IntModalFormula.Forces F V () () (φ.substBot 1) :=
    hmem Unit Unit F V () () trivial le_rfl hF
  rcases hbot le_rfl trivial with ⟨_, hrel, _⟩
  exact hrel

/-- Universal disproof of the unguarded positive embedding `\label{lem:positive}` for
$\mathbf{FS}$: there exist `φ` and `f ∉ φ.varSet` such that `φ ∈ fsLogic ℕ` fails to be
equivalent to `posEmbedMIPC φ f ∈ fsLogic ℕ`. -/
theorem not_lem_positive_fs :
    ¬ ∀ (φ : IntModalFormula ℕ) (f : ℕ), f ∉ φ.varSet →
      (φ ∈ fsLogic ℕ ↔ posEmbedMIPC φ f ∈ fsLogic ℕ) := by
  intro h
  rcases lem_positive_fs_counterexample with ⟨hf, hmem, hnot⟩
  exact hnot ((h _ 1 hf).mp hmem)

/-- Repaired positive embedding for $\mathbf{FS}$: for any fresh variable `f` not occurring in
`φ`, `φ` belongs to $\mathbf{FS}$ if and only if `posEmbedFS φ f` belongs to $\mathbf{FS}$. -/
theorem mem_fsLogic_iff_posEmbedFS {φ : IntModalFormula ℕ} {f : ℕ} (hf : f ∉ φ.varSet) :
    φ ∈ fsLogic ℕ ↔ posEmbedFS φ f ∈ fsLogic ℕ := by
  constructor
  · intro hφ W Δ _ F V w₀ x₀ hx₀ v₀ hwv hFFS
    refine forces_substBot_of_posEmbedFFS F V hFFS fun hv₀ ↦ ?_
    exact hφ {u : W // v₀ ≤ u ∧ ¬ IntModalFormula.Forces F V u x₀ (.var f)} Δ
      (restrictFrame F V f v₀ x₀ hv₀) (restrictValuation F V f v₀ x₀ hv₀)
      ⟨v₀, le_rfl, hv₀⟩ x₀ (F.domain_mono hwv hx₀)
  · exact mem_fsLogic_of_posEmbedFS hf

/-- The repaired positive embedding `posEmbedFS` also preserves and reflects validity in
$\mathbf{MIPC}$. -/
theorem mem_mipcLogic_iff_posEmbedFS {φ : IntModalFormula ℕ} {f : ℕ} (hf : f ∉ φ.varSet) :
    φ ∈ mipcLogic ℕ ↔ posEmbedFS φ f ∈ mipcLogic ℕ := by
  constructor
  · intro hφ W Δ _ F hMIPC V w₀ x₀ hx₀ v₀ hwv hFFS
    have hM : posEmbedMIPC φ f ∈ mipcLogic ℕ := (mem_mipcLogic_iff_posEmbedMIPC hf).mp hφ
    exact hM W Δ F hMIPC V w₀ x₀ hx₀ hwv hFFS.1
  · exact mem_mipcLogic_of_posEmbedFS hf

end Papers.arxiv_2306_15202
