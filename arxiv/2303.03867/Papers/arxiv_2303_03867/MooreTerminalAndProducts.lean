module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guido Boccali, Andrea Laretto, Fosco
   Loregian, Stefano Luneia, "Completeness for categories of generalized automata",
   arXiv:2303.03867, https://arxiv.org/abs/2303.03867, DOI:
   https://doi.org/10.4230/LIPIcs.CALCO.2023.20. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03867.TerminalAndProducts

import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Dynamics, Terminal Objects, and Products of $F$-Moore Machines

Formalization of Remark 3.3, Claim 3.4, the discrete-limits half of
Theorem 3.6, and Remark 3.7 for `F`-Moore machines from Guido Boccali, Andrea
Laretto, Fosco Loregian, and Stefano Luneia, *Completeness for categories of generalized automata*
(`arXiv:2303.03867`, `DOI:10.4230/LIPIcs.CALCO.2023.20`).

Building on `Papers.arxiv_2303_03867.TerminalAndProducts` (which constructs the iterated
adjunction `adjIter adj n : F.iter n ⊣ R.iter n` and the analogous theory for `F`-Mealy machines),
iterating the transition morphism `d` of an `F`-Moore machine `(E, d, s)` defines the `n`-th skip
maps `s_n : (F.iter n).obj E ⟶ O`, whose mates assemble into the dynamics morphism into
`O_∞ = ∏ᶜ (fun n : ℕ ↦ (R.iter n).obj O)` (yielding an equivalence between families of skip maps
and morphisms `E ⟶ O_∞`). When `K` admits countable products, `O_∞` carries a canonical `F`-Moore
machine structure that is terminal; when `K` additionally admits binary products,
`FMooreMachine F O` is equivalent to coalgebras for `A ↦ O ⨯ R.obj A` and `O_∞` realizes the
terminal coalgebra; when `K` admits pullbacks, binary products (and hence all finite products) of
`F`-Moore machines are constructed as pullbacks over `O_∞`.

## Main declarations

- `Papers.arxiv_2303_03867.FMooreMachine.skipMap`,
  `Papers.arxiv_2303_03867.FMooreMachine.mateSkipMap`,
  `Papers.arxiv_2303_03867.FMooreMachine.dynamicsMap`,
  `Papers.arxiv_2303_03867.FMooreMachine.skipMapFamilyEquivDynamics`,
  `Papers.arxiv_2303_03867.FMooreMachine.skipMapFamilyEquivDynamics_skipMap`: `n`-th skip maps,
  dynamics morphism into `∏ᶜ (fun n : ℕ ↦ (R.iter n).obj O)`, and the equivalence between
  skip-map families and morphisms into `O_∞`.
- `Papers.arxiv_2303_03867.FMooreMachine.terminalObj`,
  `Papers.arxiv_2303_03867.FMooreMachine.terminalHom_existsUnique`,
  `Papers.arxiv_2303_03867.FMooreMachine.isTerminalTerminalObj`: Claim 3.4 and Remark 3.7
  establishing terminal objects in `FMooreMachine F O`.
- `Papers.arxiv_2303_03867.FMooreMachine.binaryProdObj`,
  `Papers.arxiv_2303_03867.FMooreMachine.isLimitBinaryProdCone`,
  `Papers.arxiv_2303_03867.FMooreMachine.hasFiniteProducts_of_hasCountableProducts_hasPullbacks`:
  Theorem 3.6 (`\label{limcolim}`, discrete limits) constructing binary and finite products of
  `F`-Moore machines via pullbacks over `O_∞`.
- `Papers.arxiv_2303_03867.FMooreMachine.mooreStepFunctor`,
  `Papers.arxiv_2303_03867.FMooreMachine.equivCoalgebraStepFunctor`,
  `Papers.arxiv_2303_03867.FMooreMachine.isTerminal_toCoalgebra_terminalObj`: equivalence
  between `FMooreMachine F O` and `Endofunctor.Coalgebra (mooreStepFunctor R O)` showing
  `terminalObj adj O` realizes the terminal coalgebra of `A ↦ O × R A`.

## Source correspondence

- Remark 3.3 (`main-pearl.tex:301-306`): `FMooreMachine.skipMap`, `FMooreMachine.mateSkipMap`,
  `FMooreMachine.dynamicsMap`, `FMooreMachine.skipMapFamilyEquivDynamics`,
  `FMooreMachine.skipMapFamilyEquivDynamics_skipMap`.
- Claim 3.4, Theorem 3.6 (`\label{limcolim}`, item `\ref{to_1}`), and
  Remark 3.7 (`main-pearl.tex:452-459`): `FMooreMachine.terminalObj`,
  `FMooreMachine.terminalHom_existsUnique`, `FMooreMachine.isTerminalTerminalObj`.
- Theorem 3.6 (`\label{limcolim}`, item `\ref{to_2}`, equation `\label{its_a_pb}`):
  `FMooreMachine.binaryProdObj`, `FMooreMachine.isLimitBinaryProdCone`,
  `FMooreMachine.hasFiniteProducts_of_hasCountableProducts_hasPullbacks`.
- Section 1 (`main-pearl.tex:115`) and Proof of Theorem 3.6 (`main-pearl.tex:364`):
  `FMooreMachine.mooreStepFunctor`, `FMooreMachine.equivCoalgebraStepFunctor`,
  `FMooreMachine.isTerminal_toCoalgebra_terminalObj`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_03867

open CategoryTheory CategoryTheory.Limits
open PaperLib.CategoryTheory.Functor (iter iterSuccIso' iter_zero_map)
open PaperLib.CategoryTheory.Endofunctor.Algebra (iterFunctor iterFunctor_zero_obj_str)

universe v u

namespace FMooreMachine

variable {K : Type u} [Category.{v} K] {F R : K ⥤ K} {O : K}

section SkipAndDynamics

/-- The `n`-th skip map `s_n : (F.iter n).obj M.carrier ⟶ O` of an `F`-Moore machine `M`
(Remark 3.3). -/
def skipMap (M : FMooreMachine F O) (n : ℕ) : (iter F n).obj M.carrier ⟶ O :=
  ((iterFunctor F n).obj ((toAlgebra F O).obj M)).str ≫ M.out

@[simp]
lemma skipMap_zero (M : FMooreMachine F O) : M.skipMap 0 = M.out := by
  rw [skipMap, iterFunctor_zero_obj_str]
  exact Category.id_comp M.out

lemma skipMap_succ (M : FMooreMachine F O) (n : ℕ) :
    M.skipMap (n + 1) =
      (F.map ((iterFunctor F n).obj ((toAlgebra F O).obj M)).str ≫
        M.next) ≫ M.out :=
  rfl

lemma skipMap_iterSuccIso'_inv (M : FMooreMachine F O) (n : ℕ) :
    (iterSuccIso' F n).inv.app M.carrier ≫ M.skipMap (n + 1) =
      (iter F n).map M.next ≫ M.skipMap n := by
  let A : Endofunctor.Algebra F := (toAlgebra F O).obj M
  change (iterSuccIso' F n).inv.app A.a ≫
      ((iterFunctor F (n + 1)).obj A).str ≫ M.out =
    (iter F n).map A.str ≫ ((iterFunctor F n).obj A).str ≫ M.out
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ M.out) (iterFunctor_str_iterSuccIso'_inv F A n)).trans
      (Category.assoc _ _ _))

/-- The mate `\bar{s}_n : M.carrier ⟶ (R.iter n).obj O` of the `n`-th skip map of an `F`-Moore
machine under `adj : F ⊣ R` (Remark 3.3). -/
def mateSkipMap (adj : F ⊣ R) (M : FMooreMachine F O) (n : ℕ) :
    M.carrier ⟶ (iter R n).obj O :=
  (adjIter adj n).homEquiv M.carrier O (M.skipMap n)

@[simp]
lemma mateSkipMap_zero (adj : F ⊣ R) (M : FMooreMachine F O) :
    M.mateSkipMap adj 0 = M.out := by
  rw [mateSkipMap, Adjunction.homEquiv_unit, adjIter_zero, Adjunction.id_unit, NatTrans.id_app,
    iter_zero_map]
  exact (Category.id_comp (M.skipMap 0)).trans (skipMap_zero M)

lemma mateSkipMap_succ (adj : F ⊣ R) (M : FMooreMachine F O) (n : ℕ) :
    M.mateSkipMap adj (n + 1) =
      adj.homEquiv M.carrier ((iter R n).obj O) (M.next ≫ M.mateSkipMap adj n) := by
  dsimp only [mateSkipMap]
  rw [adjIter_succ_homEquiv_left, skipMap_iterSuccIso'_inv, Adjunction.homEquiv_naturality_left]

lemma mateSkipMap_natural (adj : F ⊣ R) {M N : FMooreMachine F O} (f : M ⟶ N) (n : ℕ) :
    f.hom ≫ N.mateSkipMap adj n = M.mateSkipMap adj n := by
  induction n with
  | zero =>
    rw [mateSkipMap_zero, mateSkipMap_zero]
    exact f.out_comm
  | succ n ih =>
    rw [mateSkipMap_succ, mateSkipMap_succ]
    refine (adj.homEquiv_naturality_left f.hom (N.next ≫ N.mateSkipMap adj n)).symm.trans ?_
    refine congrArg (adj.homEquiv M.carrier ((iter R n).obj O)) ?_
    rw [← Category.assoc, f.next_comm, Category.assoc, ih]

variable [HasCountableProducts K]

/-- The infinite dynamics morphism `\bar{s}_∞ : M.carrier ⟶ ∏ᶜ (fun n : ℕ ↦ (R.iter n).obj O)`
collecting all mates of skip maps of an `F`-Moore machine `M` (Remark 3.3). -/
noncomputable def dynamicsMap (adj : F ⊣ R) (M : FMooreMachine F O) :
    M.carrier ⟶ ∏ᶜ fun n : ℕ ↦ (iter R n).obj O :=
  Pi.lift fun n ↦ M.mateSkipMap adj n

@[reassoc (attr := simp)]
lemma dynamicsMap_π (adj : F ⊣ R) (M : FMooreMachine F O) (n : ℕ) :
    M.dynamicsMap adj ≫ Pi.π (fun k : ℕ ↦ (iter R k).obj O) n = M.mateSkipMap adj n :=
  limit.lift_π _ (Discrete.mk n)

@[reassoc (attr := simp)]
lemma dynamicsMap_natural (adj : F ⊣ R) {M N : FMooreMachine F O} (f : M ⟶ N) :
    f.hom ≫ N.dynamicsMap adj = M.dynamicsMap adj := by
  apply Pi.hom_ext
  intro n
  rw [Category.assoc, dynamicsMap_π, dynamicsMap_π, mateSkipMap_natural]

/-- Bijection between families of `n`-th skip maps `(F.iter n).obj E ⟶ O` and morphisms
`E ⟶ ∏ᶜ (fun n : ℕ ↦ (R.iter n).obj O)` (Remark 3.3, `main-pearl.tex:301-306`). -/
noncomputable def skipMapFamilyEquivDynamics (adj : F ⊣ R) (E : K) :
    (∀ n : ℕ, (iter F n).obj E ⟶ O) ≃ (E ⟶ ∏ᶜ fun n : ℕ ↦ (iter R n).obj O) where
  toFun s := Pi.lift fun n ↦ (adjIter adj n).homEquiv E O (s n)
  invFun g n := ((adjIter adj n).homEquiv E O).symm (g ≫ Pi.π _ n)
  left_inv s := by
    funext n
    dsimp only
    rw [Pi.lift_comp_π]
    exact ((adjIter adj n).homEquiv E O).symm_apply_apply (s n)
  right_inv g := by
    apply Pi.hom_ext
    intro n
    dsimp only
    rw [Pi.lift_comp_π]
    exact ((adjIter adj n).homEquiv E O).apply_symm_apply (g ≫ Pi.π _ n)

@[simp]
lemma skipMapFamilyEquivDynamics_skipMap (adj : F ⊣ R) (M : FMooreMachine F O) :
    skipMapFamilyEquivDynamics adj M.carrier M.skipMap = M.dynamicsMap adj :=
  rfl

end SkipAndDynamics

section TerminalObject

variable [HasCountableProducts K]

/-- Shift morphism `dBar : ∏ᶜ (fun n : ℕ ↦ (R.iter n).obj O) ⟶ R.obj (∏ᶜ ...)`
whose `n`-th component is the `(n + 1)`-st product projection. -/
noncomputable def terminalObjShift (adj : F ⊣ R) (O : K) :
    (∏ᶜ fun n : ℕ ↦ (iter R n).obj O) ⟶ R.obj (∏ᶜ fun n : ℕ ↦ (iter R n).obj O) :=
  let _ : R.IsRightAdjoint := adj.isRightAdjoint
  let fam : ℕ → K := fun n ↦ (iter R n).obj O
  (isLimitOfPreserves R (limit.isLimit (Discrete.functor fam))).lift
    { pt := ∏ᶜ fam
      π := Discrete.natTrans fun j ↦ Pi.π fam (j.as + 1) }

/-- The terminal `F`-Moore machine `(O_∞, d_∞, s_∞)` on `O_∞ = ∏ᶜ (fun n : ℕ ↦ (R.iter n).obj O)`
(Claim 3.4, and Theorem 3.6). -/
noncomputable def terminalObj (adj : F ⊣ R) (O : K) : FMooreMachine F O :=
  let fam : ℕ → K := fun n ↦ (iter R n).obj O
  let O_inf : K := ∏ᶜ fam
  { carrier := O_inf
    next := (adj.homEquiv O_inf O_inf).symm (terminalObjShift adj O)
    out := Pi.π fam 0 }

@[reassoc (attr := simp)]
lemma homEquiv_terminalObj_next_π (adj : F ⊣ R) (O : K) (n : ℕ) :
    adj.homEquiv (terminalObj adj O).carrier (terminalObj adj O).carrier (terminalObj adj O).next ≫
      R.map (Pi.π (fun k : ℕ ↦ (iter R k).obj O) n) =
    Pi.π (fun k : ℕ ↦ (iter R k).obj O) (n + 1) := by
  let _ : R.IsRightAdjoint := adj.isRightAdjoint
  let fam : ℕ → K := fun k ↦ (iter R k).obj O
  have hnext : (terminalObj adj O).next =
      (adj.homEquiv (∏ᶜ fam) (∏ᶜ fam)).symm (terminalObjShift adj O) := rfl
  change adj.homEquiv (∏ᶜ fam) (∏ᶜ fam) (terminalObj adj O).next ≫
    R.map (Pi.π fam n) = Pi.π fam (n + 1)
  rw [hnext, Equiv.apply_symm_apply]
  exact (isLimitOfPreserves R (limit.isLimit (Discrete.functor fam))).fac _ (Discrete.mk n)

@[simp]
lemma terminalObj_out (adj : F ⊣ R) (O : K) :
    (terminalObj adj O).out = Pi.π (fun k : ℕ ↦ (iter R k).obj O) 0 :=
  rfl

lemma terminalHom_next_comm_aux (adj : F ⊣ R) (M : FMooreMachine F O) :
    F.map (M.dynamicsMap adj) ≫ (terminalObj adj O).next =
      M.next ≫ M.dynamicsMap adj := by
  let _ : R.IsRightAdjoint := adj.isRightAdjoint
  let d : M.carrier ⟶ (terminalObj adj O).carrier := M.dynamicsMap adj
  change F.map d ≫ (terminalObj adj O).next = M.next ≫ d
  apply (adj.homEquiv M.carrier (terminalObj adj O).carrier).injective
  apply (isLimitOfPreserves R
    (limit.isLimit (Discrete.functor fun k : ℕ ↦ (iter R k).obj O))).hom_ext
  intro ⟨n⟩
  let πn : (terminalObj adj O).carrier ⟶ (iter R n).obj O :=
    Pi.π (fun k : ℕ ↦ (iter R k).obj O) n
  have hL :
      adj.homEquiv M.carrier (terminalObj adj O).carrier
        (F.map d ≫ (terminalObj adj O).next) ≫ R.map πn =
      M.mateSkipMap adj (n + 1) := by
    have h1 :
        adj.homEquiv M.carrier (terminalObj adj O).carrier
          (F.map d ≫ (terminalObj adj O).next) ≫ R.map πn =
        (d ≫ adj.homEquiv (terminalObj adj O).carrier (terminalObj adj O).carrier
          (terminalObj adj O).next) ≫ R.map πn :=
      congrArg (· ≫ R.map πn) (adj.homEquiv_naturality_left d (terminalObj adj O).next)
    have h2 :
        (d ≫ adj.homEquiv (terminalObj adj O).carrier (terminalObj adj O).carrier
          (terminalObj adj O).next) ≫ R.map πn =
        d ≫ Pi.π (fun k : ℕ ↦ (iter R k).obj O) (n + 1) :=
      (Category.assoc _ _ _).trans (congrArg (d ≫ ·) (homEquiv_terminalObj_next_π adj O n))
    exact h1.trans (h2.trans (dynamicsMap_π adj M (n + 1)))
  have hR :
      adj.homEquiv M.carrier (terminalObj adj O).carrier
        (M.next ≫ d) ≫ R.map πn =
      M.mateSkipMap adj (n + 1) := by
    have h1 :
        adj.homEquiv M.carrier (terminalObj adj O).carrier (M.next ≫ d) ≫ R.map πn =
        adj.homEquiv M.carrier ((iter R n).obj O) ((M.next ≫ d) ≫ πn) :=
      (adj.homEquiv_naturality_right (M.next ≫ d) πn).symm
    have h2 :
        adj.homEquiv M.carrier ((iter R n).obj O) ((M.next ≫ d) ≫ πn) =
        adj.homEquiv M.carrier ((iter R n).obj O) (M.next ≫ M.mateSkipMap adj n) :=
      congrArg (adj.homEquiv M.carrier ((iter R n).obj O))
        ((Category.assoc _ _ _).trans (congrArg (M.next ≫ ·) (dynamicsMap_π adj M n)))
    exact h1.trans (h2.trans (mateSkipMap_succ adj M n).symm)
  exact hL.trans hR.symm

lemma terminalHom_out_comm_aux (adj : F ⊣ R) (M : FMooreMachine F O) :
    M.dynamicsMap adj ≫ (terminalObj adj O).out = M.out := by
  rw [terminalObj_out]
  exact (dynamicsMap_π adj M 0).trans (mateSkipMap_zero adj M)

/-- The canonical morphism `M ⟶ terminalObj adj O` induced by `M.dynamicsMap adj`. -/
noncomputable def terminalHom (adj : F ⊣ R) (M : FMooreMachine F O) :
    M ⟶ terminalObj adj O :=
  { hom := M.dynamicsMap adj
    next_comm := terminalHom_next_comm_aux adj M
    out_comm := terminalHom_out_comm_aux adj M }

@[simp]
lemma terminalHom_hom (adj : F ⊣ R) (M : FMooreMachine F O) :
    (terminalHom adj M).hom = M.dynamicsMap adj :=
  rfl

lemma terminalHom_uniq (adj : F ⊣ R) (M : FMooreMachine F O) (h : M ⟶ terminalObj adj O) :
    h = terminalHom adj M := by
  apply hom_ext
  apply Pi.hom_ext
  intro n
  rw [terminalHom_hom, dynamicsMap_π]
  induction n with
  | zero =>
    rw [mateSkipMap_zero, ← terminalObj_out adj O]
    exact h.out_comm
  | succ n ih =>
    let πn : (terminalObj adj O).carrier ⟶ (iter R n).obj O :=
      Pi.π (fun k : ℕ ↦ (iter R k).obj O) n
    have hnext :
        adj.homEquiv M.carrier (terminalObj adj O).carrier
          (F.map h.hom ≫ (terminalObj adj O).next) ≫ R.map πn =
        adj.homEquiv M.carrier (terminalObj adj O).carrier
          (M.next ≫ h.hom) ≫ R.map πn :=
      congrArg (fun g ↦ adj.homEquiv M.carrier (terminalObj adj O).carrier g ≫
        R.map πn) h.next_comm
    have hL :
        adj.homEquiv M.carrier (terminalObj adj O).carrier
          (F.map h.hom ≫ (terminalObj adj O).next) ≫ R.map πn =
        h.hom ≫ Pi.π (fun k : ℕ ↦ (iter R k).obj O) (n + 1) := by
      have h1 :
          adj.homEquiv M.carrier (terminalObj adj O).carrier
            (F.map h.hom ≫ (terminalObj adj O).next) ≫ R.map πn =
          (h.hom ≫ adj.homEquiv (terminalObj adj O).carrier (terminalObj adj O).carrier
            (terminalObj adj O).next) ≫ R.map πn :=
        congrArg (· ≫ R.map πn) (adj.homEquiv_naturality_left h.hom (terminalObj adj O).next)
      exact h1.trans
        ((Category.assoc _ _ _).trans (congrArg (h.hom ≫ ·) (homEquiv_terminalObj_next_π adj O n)))
    have hR :
        adj.homEquiv M.carrier (terminalObj adj O).carrier
          (M.next ≫ h.hom) ≫ R.map πn =
        M.mateSkipMap adj (n + 1) := by
      have h1 :
          adj.homEquiv M.carrier (terminalObj adj O).carrier (M.next ≫ h.hom) ≫ R.map πn =
          adj.homEquiv M.carrier ((iter R n).obj O) ((M.next ≫ h.hom) ≫ πn) :=
        (adj.homEquiv_naturality_right (M.next ≫ h.hom) πn).symm
      have h2 :
          adj.homEquiv M.carrier ((iter R n).obj O) ((M.next ≫ h.hom) ≫ πn) =
          adj.homEquiv M.carrier ((iter R n).obj O) (M.next ≫ M.mateSkipMap adj n) :=
        congrArg (adj.homEquiv M.carrier ((iter R n).obj O))
          ((Category.assoc _ _ _).trans (congrArg (M.next ≫ ·) ih))
      exact h1.trans (h2.trans (mateSkipMap_succ adj M n).symm)
    exact hL.symm.trans (hnext.trans hR)

/-- `terminalObj adj O` is terminal in `FMooreMachine F O` (Claim 3.4). -/
noncomputable def isTerminalTerminalObj (adj : F ⊣ R) (O : K) :
    IsTerminal (terminalObj adj O) :=
  IsTerminal.ofUniqueHom (fun M ↦ terminalHom adj M) (fun M h ↦ terminalHom_uniq adj M h)

/-- Explicit existential-uniqueness formulation of terminality of `terminalObj adj O`
(Remark 3.7, `main-pearl.tex:452-459`). -/
theorem terminalHom_existsUnique (adj : F ⊣ R) (M : FMooreMachine F O) :
    ∃! u : M.carrier ⟶ (terminalObj adj O).carrier,
      F.map u ≫ (terminalObj adj O).next = M.next ≫ u ∧
        u ≫ (terminalObj adj O).out = M.out := by
  refine ⟨(terminalHom adj M).hom,
    ⟨(terminalHom adj M).next_comm, (terminalHom adj M).out_comm⟩, ?_⟩
  rintro u ⟨hnext, hout⟩
  exact congrArg Hom.hom (terminalHom_uniq adj M { hom := u, next_comm := hnext, out_comm := hout })

lemma terminalHom_next_comm (adj : F ⊣ R) (M : FMooreMachine F O) :
    M.next ≫ M.dynamicsMap adj = F.map (M.dynamicsMap adj) ≫ (terminalObj adj O).next :=
  (terminalHom_next_comm_aux adj M).symm

lemma terminalHom_out_comm (adj : F ⊣ R) (M : FMooreMachine F O) :
    M.dynamicsMap adj ≫ (terminalObj adj O).out = M.out :=
  terminalHom_out_comm_aux adj M

lemma terminalHom_comp_hom (adj : F ⊣ R) {Z M : FMooreMachine F O} (u : Z ⟶ M) :
    (u ≫ terminalHom adj M).hom = u.hom ≫ M.dynamicsMap adj :=
  congrArg (u.hom ≫ ·) (terminalHom_hom adj M)

end TerminalObject

section BinaryProducts

variable [HasCountableProducts K] [HasPullbacks K]

lemma binaryProdNext_compat (adj : F ⊣ R) (M₁ M₂ : FMooreMachine F O) :
    (F.map (pullback.fst (M₁.dynamicsMap adj) (M₂.dynamicsMap adj)) ≫ M₁.next) ≫
      M₁.dynamicsMap adj =
    (F.map (pullback.snd (M₁.dynamicsMap adj) (M₂.dynamicsMap adj)) ≫ M₂.next) ≫
      M₂.dynamicsMap adj :=
  (Category.assoc _ _ _).trans
    ((congrArg (F.map _ ≫ ·) (terminalHom_next_comm adj M₁)).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (terminalObj adj O).next) (F.map_comp _ _).symm).trans
          ((congrArg (fun g ↦ F.map g ≫ (terminalObj adj O).next) pullback.condition).trans
            ((congrArg (· ≫ (terminalObj adj O).next) (F.map_comp _ _)).trans
              ((Category.assoc _ _ _).trans
                ((congrArg (F.map _ ≫ ·) (terminalHom_next_comm adj M₂).symm).trans
                  (Category.assoc _ _ _).symm)))))))

/-- Transition morphism `F.obj P ⟶ P` on the pullback `P` of `M₁.dynamicsMap adj` and
`M₂.dynamicsMap adj` in `FMooreMachine F O`. -/
noncomputable def binaryProdNext (adj : F ⊣ R) (M₁ M₂ : FMooreMachine F O) :
    F.obj (pullback (M₁.dynamicsMap adj) (M₂.dynamicsMap adj)) ⟶
      pullback (M₁.dynamicsMap adj) (M₂.dynamicsMap adj) :=
  pullback.lift
    (F.map (pullback.fst (M₁.dynamicsMap adj) (M₂.dynamicsMap adj)) ≫ M₁.next)
    (F.map (pullback.snd (M₁.dynamicsMap adj) (M₂.dynamicsMap adj)) ≫ M₂.next)
    (binaryProdNext_compat adj M₁ M₂)

/-- Binary product of two `F`-Moore machines `M₁` and `M₂`, constructed on the pullback
`pullback (M₁.dynamicsMap adj) (M₂.dynamicsMap adj)` over `O_∞` (Theorem 3.6). -/
@[reducible]
noncomputable def binaryProdObj (adj : F ⊣ R) (M₁ M₂ : FMooreMachine F O) :
    FMooreMachine F O where
  carrier := pullback (M₁.dynamicsMap adj) (M₂.dynamicsMap adj)
  next := binaryProdNext adj M₁ M₂
  out := pullback.fst (M₁.dynamicsMap adj) (M₂.dynamicsMap adj) ≫ M₁.out

/-- First projection from `binaryProdObj adj M₁ M₂` to `M₁`. -/
noncomputable def binaryProdFst (adj : F ⊣ R) (M₁ M₂ : FMooreMachine F O) :
    binaryProdObj adj M₁ M₂ ⟶ M₁ where
  hom := pullback.fst (M₁.dynamicsMap adj) (M₂.dynamicsMap adj)
  next_comm := (pullback.lift_fst _ _ _).symm
  out_comm := rfl

/-- Second projection from `binaryProdObj adj M₁ M₂` to `M₂`. -/
noncomputable def binaryProdSnd (adj : F ⊣ R) (M₁ M₂ : FMooreMachine F O) :
    binaryProdObj adj M₁ M₂ ⟶ M₂ where
  hom := pullback.snd (M₁.dynamicsMap adj) (M₂.dynamicsMap adj)
  next_comm := (pullback.lift_snd _ _ _).symm
  out_comm :=
    (congrArg (pullback.snd _ _ ≫ ·) (terminalHom_out_comm adj M₂).symm).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (terminalObj adj O).out) pullback.condition.symm).trans
          ((Category.assoc _ _ _).trans
            (congrArg (pullback.fst _ _ ≫ ·) (terminalHom_out_comm adj M₁)))))

omit [HasPullbacks K] in
lemma binaryProdLift_compat (adj : F ⊣ R) {Z M₁ M₂ : FMooreMachine F O}
    (u : Z ⟶ M₁) (v : Z ⟶ M₂) :
    u.hom ≫ M₁.dynamicsMap adj = v.hom ≫ M₂.dynamicsMap adj := by
  have hu : u.hom ≫ M₁.dynamicsMap adj = Z.dynamicsMap adj :=
    (terminalHom_comp_hom adj u).symm.trans
      ((congrArg Hom.hom (terminalHom_uniq adj Z (u ≫ terminalHom adj M₁))).trans
        (terminalHom_hom adj Z))
  have hv : v.hom ≫ M₂.dynamicsMap adj = Z.dynamicsMap adj :=
    (terminalHom_comp_hom adj v).symm.trans
      ((congrArg Hom.hom (terminalHom_uniq adj Z (v ≫ terminalHom adj M₂))).trans
        (terminalHom_hom adj Z))
  exact hu.trans hv.symm

/-- Universal mediating morphism `Z ⟶ binaryProdObj adj M₁ M₂` for a cone `(u, v)` over
`(M₁, M₂)` in `FMooreMachine F O`. -/
noncomputable def binaryProdLift (adj : F ⊣ R) {Z M₁ M₂ : FMooreMachine F O}
    (u : Z ⟶ M₁) (v : Z ⟶ M₂) : Z ⟶ binaryProdObj adj M₁ M₂ where
  hom := pullback.lift u.hom v.hom (binaryProdLift_compat adj u v)
  next_comm := by
    apply pullback.hom_ext
    · have hfst : (binaryProdObj adj M₁ M₂).next ≫ pullback.fst _ _ =
          F.map (pullback.fst _ _) ≫ M₁.next := pullback.lift_fst _ _ _
      rw [Category.assoc, hfst, ← F.map_comp_assoc, pullback.lift_fst,
        u.next_comm, Category.assoc, pullback.lift_fst]
    · have hsnd : (binaryProdObj adj M₁ M₂).next ≫ pullback.snd _ _ =
          F.map (pullback.snd _ _) ≫ M₂.next := pullback.lift_snd _ _ _
      rw [Category.assoc, hsnd, ← F.map_comp_assoc, pullback.lift_snd,
        v.next_comm, Category.assoc, pullback.lift_snd]
  out_comm :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ M₁.out) (pullback.lift_fst _ _ _)).trans u.out_comm)

/-- The binary product fan `(binaryProdObj adj M₁ M₂, binaryProdFst, binaryProdSnd)` in
`FMooreMachine F O` is a limit cone (Theorem 3.6). -/
noncomputable def isLimitBinaryProdCone (adj : F ⊣ R) (M₁ M₂ : FMooreMachine F O) :
    IsLimit (BinaryFan.mk (binaryProdFst adj M₁ M₂) (binaryProdSnd adj M₁ M₂)) :=
  BinaryFan.IsLimit.mk
    (BinaryFan.mk (binaryProdFst adj M₁ M₂) (binaryProdSnd adj M₁ M₂))
    (fun u v ↦ binaryProdLift adj u v)
    (fun u _ ↦ by
      rw [BinaryFan.mk_fst]
      exact hom_ext (pullback.lift_fst _ _ _))
    (fun _ v ↦ by
      rw [BinaryFan.mk_snd]
      exact hom_ext (pullback.lift_snd _ _ _))
    (fun u v m hm₁ hm₂ ↦ by
      rw [BinaryFan.mk_fst] at hm₁
      rw [BinaryFan.mk_snd] at hm₂
      have hlift1 : (binaryProdLift adj u v).hom ≫ pullback.fst _ _ = u.hom :=
        pullback.lift_fst _ _ _
      have hlift2 : (binaryProdLift adj u v).hom ≫ pullback.snd _ _ = v.hom :=
        pullback.lift_snd _ _ _
      exact hom_ext (pullback.hom_ext
        ((congrArg Hom.hom hm₁).trans hlift1.symm)
        ((congrArg Hom.hom hm₂).trans hlift2.symm)))

/-- Theorem 3.6 (`\label{limcolim}`, discrete limits): if `F : K ⥤ K` is a left adjoint and
`K` admits countable products and pullbacks, then `FMooreMachine F O` admits all finite
products (including a terminal object). -/
theorem hasFiniteProducts_of_hasCountableProducts_hasPullbacks (adj : F ⊣ R) (O : K) :
    HasFiniteProducts (FMooreMachine F O) := by
  have _ : HasTerminal (FMooreMachine F O) := (isTerminalTerminalObj adj O).hasTerminal
  have _ : ∀ M₁ M₂ : FMooreMachine F O, HasLimit (pair M₁ M₂) :=
    fun M₁ M₂ ↦ ⟨⟨_, isLimitBinaryProdCone adj M₁ M₂⟩⟩
  have _ : HasBinaryProducts (FMooreMachine F O) :=
    ⟨fun D ↦ hasLimit_of_iso (diagramIsoPair D).symm⟩
  exact hasFiniteProducts_of_has_binary_and_terminal

end BinaryProducts

section TerminalCoalgebra

/-- The endofunctor `A ↦ O ⨯ R.obj A` whose coalgebras are equivalent to `F`-Moore machines of
output `O` when `F ⊣ R` (`main-pearl.tex:115, 364`). -/
@[simps]
noncomputable def mooreStepFunctor [HasBinaryProducts K] (R : K ⥤ K) (O : K) : K ⥤ K where
  obj A := O ⨯ R.obj A
  map f := Limits.prod.map (𝟙 O) (R.map f)
  map_id _ := by
    rw [R.map_id, Limits.prod.map_id_id]
  map_comp _ _ := by
    rw [R.map_comp, Limits.prod.map_id_comp]

/-- Equivalence of categories between `FMooreMachine F O` and
`Endofunctor.Coalgebra (mooreStepFunctor R O)` induced by `adj : F ⊣ R`
(`main-pearl.tex:115, 364`). -/
noncomputable def equivCoalgebraStepFunctor [HasBinaryProducts K] (adj : F ⊣ R) (O : K) :
    FMooreMachine F O ≌ Endofunctor.Coalgebra (mooreStepFunctor R O) :=
  let toCoalg : FMooreMachine F O ⥤ Endofunctor.Coalgebra (mooreStepFunctor R O) :=
    { obj := fun M ↦
        { V := M.carrier
          str := Limits.prod.lift M.out (adj.homEquiv M.carrier M.carrier M.next) }
      map := fun {M N} f ↦
        { f := f.hom
          h := by
            let sM := Limits.prod.lift M.out (adj.homEquiv M.carrier M.carrier M.next)
            let sN := Limits.prod.lift N.out (adj.homEquiv N.carrier N.carrier N.next)
            change sM ≫ Limits.prod.map (𝟙 O) (R.map f.hom) = f.hom ≫ sN
            apply Limits.prod.hom_ext
            · rw [Category.assoc, Limits.prod.map_fst, ← Category.assoc, Limits.prod.lift_fst,
                Category.comp_id, Category.assoc, Limits.prod.lift_fst]
              exact f.out_comm.symm
            · rw [Category.assoc, Limits.prod.map_snd, ← Category.assoc, Limits.prod.lift_snd,
                Category.assoc, Limits.prod.lift_snd]
              exact (adj.homEquiv_naturality_right M.next f.hom).symm.trans
                ((congrArg (adj.homEquiv M.carrier N.carrier) f.next_comm.symm).trans
                  (adj.homEquiv_naturality_left f.hom N.next)) }
      map_id _ := by
        apply Endofunctor.Coalgebra.ext
        rw [Endofunctor.Coalgebra.id_f]
        exact id_hom _
      map_comp _ _ := by
        apply Endofunctor.Coalgebra.ext
        rw [Endofunctor.Coalgebra.comp_f]
        exact comp_hom _ _ }
  let ofCoalg : Endofunctor.Coalgebra (mooreStepFunctor R O) ⥤ FMooreMachine F O :=
    { obj := fun C ↦
        { carrier := C.V
          next := (adj.homEquiv C.V C.V).symm (C.str ≫ Limits.prod.snd)
          out := C.str ≫ Limits.prod.fst }
      map := fun {C₀ C₁} g ↦
        { hom := g.f
          next_comm := by
            let s₀ : C₀.V ⟶ O ⨯ R.obj C₀.V := C₀.str
            let s₁ : C₁.V ⟶ O ⨯ R.obj C₁.V := C₁.str
            change F.map g.f ≫ (adj.homEquiv C₁.V C₁.V).symm (s₁ ≫ Limits.prod.snd) =
              (adj.homEquiv C₀.V C₀.V).symm (s₀ ≫ Limits.prod.snd) ≫ g.f
            apply (adj.homEquiv C₀.V C₁.V).injective
            rw [adj.homEquiv_naturality_left, Equiv.apply_symm_apply,
              adj.homEquiv_naturality_right, Equiv.apply_symm_apply]
            have h : (s₀ ≫ Limits.prod.map (𝟙 O) (R.map g.f)) ≫ Limits.prod.snd =
                (g.f ≫ s₁) ≫ Limits.prod.snd :=
              congrArg (· ≫ Limits.prod.snd) g.h
            rw [Category.assoc, Limits.prod.map_snd, ← Category.assoc s₀, Category.assoc g.f] at h
            exact h.symm
          out_comm := by
            let s₀ : C₀.V ⟶ O ⨯ R.obj C₀.V := C₀.str
            let s₁ : C₁.V ⟶ O ⨯ R.obj C₁.V := C₁.str
            change g.f ≫ (s₁ ≫ Limits.prod.fst) = s₀ ≫ Limits.prod.fst
            have h : (s₀ ≫ Limits.prod.map (𝟙 O) (R.map g.f)) ≫ Limits.prod.fst =
                (g.f ≫ s₁) ≫ Limits.prod.fst :=
              congrArg (· ≫ Limits.prod.fst) g.h
            rw [Category.assoc, Limits.prod.map_fst, Category.comp_id, Category.assoc] at h
            exact h.symm }
      map_id _ := hom_ext (Endofunctor.Coalgebra.id_f _)
      map_comp _ _ := hom_ext (Endofunctor.Coalgebra.comp_f _ _) }
  let unitApp : ∀ M : FMooreMachine F O, M ≅ (toCoalg ⋙ ofCoalg).obj M := fun M ↦
    isoMk (Iso.refl M.carrier)
      (by
        let sM := Limits.prod.lift M.out (adj.homEquiv M.carrier M.carrier M.next)
        change F.map (𝟙 M.carrier) ≫ (adj.homEquiv M.carrier M.carrier).symm
            (sM ≫ Limits.prod.snd) =
          M.next ≫ 𝟙 M.carrier
        rw [F.map_id, Category.id_comp, Category.comp_id, Limits.prod.lift_snd,
          Equiv.symm_apply_apply])
      (by
        let sM := Limits.prod.lift M.out (adj.homEquiv M.carrier M.carrier M.next)
        change 𝟙 M.carrier ≫ (sM ≫ Limits.prod.fst) = M.out
        rw [Category.id_comp, Limits.prod.lift_fst])
  let unit : 𝟭 (FMooreMachine F O) ≅ toCoalg ⋙ ofCoalg :=
    NatIso.ofComponents unitApp fun {M N} f ↦ by
      apply hom_ext
      rw [comp_hom, comp_hom]
      change f.hom ≫ 𝟙 N.carrier = 𝟙 M.carrier ≫ f.hom
      exact (Category.comp_id f.hom).trans (Category.id_comp f.hom).symm
  let counitApp : ∀ C : Endofunctor.Coalgebra (mooreStepFunctor R O),
      (ofCoalg ⋙ toCoalg).obj C ≅ C := fun C ↦
    Endofunctor.Coalgebra.isoMk (Iso.refl C.V)
      (by
        let s : C.V ⟶ O ⨯ R.obj C.V := C.str
        change Limits.prod.lift
              (s ≫ Limits.prod.fst)
              (adj.homEquiv C.V C.V ((adj.homEquiv C.V C.V).symm (s ≫ Limits.prod.snd))) ≫
            Limits.prod.map (𝟙 O) (R.map (𝟙 C.V)) =
          𝟙 C.V ≫ s
        rw [R.map_id, Limits.prod.map_id_id, Category.comp_id, Category.id_comp]
        apply Limits.prod.hom_ext
        · exact Limits.prod.lift_fst _ _
        · rw [Limits.prod.lift_snd, Equiv.apply_symm_apply])
  let counit : ofCoalg ⋙ toCoalg ≅ 𝟭 (Endofunctor.Coalgebra (mooreStepFunctor R O)) :=
    NatIso.ofComponents counitApp fun {C₀ C₁} g ↦ by
      apply Endofunctor.Coalgebra.ext
      rw [Endofunctor.Coalgebra.comp_f, Endofunctor.Coalgebra.comp_f]
      change g.f ≫ 𝟙 C₁.V = 𝟙 C₀.V ≫ g.f
      exact (Category.comp_id g.f).trans (Category.id_comp g.f).symm
  { functor := toCoalg
    inverse := ofCoalg
    unitIso := unit
    counitIso := counit
    functor_unitIso_comp := fun M ↦ by
      apply Endofunctor.Coalgebra.ext
      rw [Endofunctor.Coalgebra.comp_f, Endofunctor.Coalgebra.id_f]
      change 𝟙 M.carrier ≫ 𝟙 M.carrier = 𝟙 M.carrier
      exact Category.id_comp (𝟙 M.carrier) }

/-- Under `equivCoalgebraStepFunctor adj O`, the terminal `F`-Moore machine `terminalObj adj O`
realizes the terminal coalgebra of `A ↦ O ⨯ R.obj A` (`main-pearl.tex:115, 364`). -/
noncomputable def isTerminal_toCoalgebra_terminalObj
    [HasCountableProducts K] [HasBinaryProducts K] (adj : F ⊣ R) (O : K) :
    IsTerminal ((equivCoalgebraStepFunctor adj O).functor.obj (terminalObj adj O)) := by
  let e := equivCoalgebraStepFunctor adj O
  refine IsTerminal.ofUniqueHom
    (fun C ↦ e.counitInv.app C ≫ e.functor.map (terminalHom adj (e.inverse.obj C)))
    (fun C f ↦ ?_)
  have hf : e.inverse.map f ≫ e.unitInv.app (terminalObj adj O) =
      terminalHom adj (e.inverse.obj C) :=
    terminalHom_uniq adj (e.inverse.obj C) _
  let f' : C.V ⟶ (terminalObj adj O).carrier := f.f
  let d : C.V ⟶ (terminalObj adj O).carrier := (e.inverse.obj C).dynamicsMap adj
  have hhom : f' ≫ 𝟙 (terminalObj adj O).carrier = d := congrArg Hom.hom hf
  rw [Category.comp_id] at hhom
  apply Endofunctor.Coalgebra.ext
  rw [Endofunctor.Coalgebra.comp_f]
  change f' = 𝟙 C.V ≫ d
  rw [Category.id_comp]
  exact hhom

end TerminalCoalgebra

end FMooreMachine

end Papers.arxiv_2303_03867
