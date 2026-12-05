module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Per Austrin, Kilian Risse, "Sum-of-Squares
   Lower Bounds for the Minimum Circuit Size Problem", arXiv:2311.12994,
   https://arxiv.org/abs/2311.12994. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12994.CircuitEncoding
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# On Circuits and Restrictions

This module formalizes Section 3 (*On Circuits and Restrictions*) and the monotone restriction
extension from Section 5 of Per Austrin and Kilian Risse, *"Sum-of-Squares Lower Bounds for the
Minimum Circuit Size Problem"* (arXiv:2311.12994), together with a compositional parametric circuit
template (`SymCircuit`, `SymProg`) certifying natural, `m`-independent, `k`-determined variable
substitutions with bounded active variables for both general and monotone circuit formulas.

## Main definitions

* `Papers.«arxiv-2311.12994».xorFunction`, `Papers.«arxiv-2311.12994».xorSatSet`: parity constraint
  vector `f_{G, β}(α) = ⊕_{i ∈ N(α)} β_i` and satisfiable right-hand-side family `F_G` (§3).
* `Papers.«arxiv-2311.12994».idSubst`, `Papers.«arxiv-2311.12994».circuitSatSet`,
  `Papers.«arxiv-2311.12994».circuitSatSetEmpty`: satisfiable truth-table families `C_ρ` and `C_∅`.
* `Papers.«arxiv-2311.12994».IsNaturalSubst`, `Papers.«arxiv-2311.12994».UnsetStructVars`,
  `Papers.«arxiv-2311.12994».assignVarsSubst`, `Papers.«arxiv-2311.12994».IsKDetermined`,
  `Papers.«arxiv-2311.12994».IsMIndependent`: natural (Definition 3.1), `k`-determined
  (Definition 3.2, `def:determined`), and `m`-independent (Definition 3.3) substitutions.
* `Papers.«arxiv-2311.12994».liftPolySubst`, `Papers.«arxiv-2311.12994».transferFormula`: lifted
  polynomial substitution `ρ̂` (Definition 3.5) and reduced polynomial system (15).
* `Papers.«arxiv-2311.12994».IsMonotoneKDetermined`,
  `Papers.«arxiv-2311.12994».IsMonotoneMIndependent`: monotone analogues via `monotoneSubst` (§5).
* `Papers.«arxiv-2311.12994».boolFuncOnPoly`, `Papers.«arxiv-2311.12994».SymWire`,
  `Papers.«arxiv-2311.12994».SymOutSpec`, `Papers.«arxiv-2311.12994».SymCircuit`,
  `Papers.«arxiv-2311.12994».SymProg`: local multilinear interpolation and parametric circuit
  builders for Sections 4 and 5.

## Main results

* `Papers.«arxiv-2311.12994».tau_rho_decomposition`: Claim 3.6 (`claim:tau-rho`).
* `Papers.«arxiv-2311.12994».circuit_to_poly_degree_lower_bound`: Lemma 3.4 (`lem:circuit-to-poly`).
* `Papers.«arxiv-2311.12994».monotone_circuit_to_poly_degree_lower_bound`: monotone Lemma 3.4 (§5).
* `Papers.«arxiv-2311.12994».expander_degree_of_transferFormula`: transfers a degree-`d` refutation
  to Grigoriev's XOR-CSP bound `r / 4 ≤ d` on `(r, k, (3 / 4) * k)`-expanders.
* `Papers.«arxiv-2311.12994».SymCircuit.restriction_spec`: certifies `IsNaturalSubst`,
  `IsMIndependent`, `IsKDetermined`, monotone compatibility, and active twin variable counts.

## References

* P. Austrin and K. Risse, *Sum-of-Squares Lower Bounds for the Minimum Circuit Size Problem*,
  arXiv:2311.12994, 2023, Sections 3 and 5.
-/

public section

namespace Papers.arxiv_2311_12994

open Cslib Cslib.BitString Cslib.Circuits MvPolynomial PaperLib PaperLib.ProofComplexity

/-! ### Section 3: Families `F_G` and `C_ρ`, Lemma 3.4, and Claim 3.6 -/

/-- Parity constraint vector `f_{G, β}(α) = ⊕_{i ∈ N(α)} β_i` induced by an assignment
`β : Fin m → Bool` to the right vertices of `G = ({0, 1}^n, [m], adj)` (§3). -/
@[expose]
noncomputable def xorFunction {n m : ℕ} (adj : BitString n → Fin m → Prop)
    (β : Fin m → Bool) (α : BitString n) : Bool :=
  parityOn (bipartiteNeighbors adj α) β

/-- Set `F_G = {f_{G, β} | β ∈ {0, 1}^m}` of satisfiable XOR-CSP right-hand sides over `G` (§3). -/
@[expose]
noncomputable def xorSatSet {n m : ℕ} (adj : BitString n → Fin m → Prop) :
    Set (BitString n → Bool) :=
  Set.range (xorFunction adj)

/-- Identity ("empty") variable substitution leaving every variable fixed (§3). -/
@[expose]
def idSubst (V : Type*) : VarSubst V := fun v ↦ .inr (Lit.pos v)

/-- Family `C_ρ = {T : {0, 1}^n → {0, 1} | Circuit_s(T)|_ρ is satisfiable}` (§3). -/
@[expose]
def circuitSatSet (n s : ℕ) (ρ : VarSubst (CircuitVar n s)) : Set (BitString n → Bool) :=
  {T | IsTwinSatisfiable (ρ.restrict (circuitFormula s T))}

/-- Unrestricted satisfiable family `C_∅ = {T | Circuit_s(T) is satisfiable}` (§3). -/
@[expose]
def circuitSatSetEmpty (n s : ℕ) : Set (BitString n → Bool) :=
  circuitSatSet n s (idSubst (CircuitVar n s))

/-- A variable substitution `ρ` on `Circuit_s(f)` is *natural* if no structure variable is mapped
to an evaluation variable (Definition 3.1). -/
@[expose]
def IsNaturalSubst {n s : ℕ} (ρ : VarSubst (CircuitVar n s)) : Prop :=
  ∀ (w : CircuitVar n s) (l : Lit (CircuitVar n s)),
    w.isStructure = true → ρ w = .inr l → l.1.isStructure = true

/-- `ρ` leaves exactly the `m` distinct structural variables `Y : Fin m ↪ CircuitVar n s` unset and
maps every structural variable to either a Boolean constant or a literal over `Y` (§3). -/
@[expose]
def UnsetStructVars {n s m : ℕ} (ρ : VarSubst (CircuitVar n s))
    (Y : Fin m ↪ CircuitVar n s) : Prop :=
  (∀ i : Fin m, (Y i).isStructure = true ∧ ρ (Y i) = .inr (Lit.pos (Y i))) ∧
  ∀ w : CircuitVar n s, w.isStructure = true →
    (∃ b : Bool, ρ w = .inl b) ∨ ∃ (i : Fin m) (isNeg : Bool), ρ w = .inr (Y i, isNeg)

/-- Variable substitution fixing `Y i ↦ β i` and keeping all other variables unchanged, representing
`ρ ∪ β = (assignVarsSubst Y β).comp ρ` (§3). -/
noncomputable def assignVarsSubst {V : Type*} {m : ℕ} (Y : Fin m ↪ V)
    (β : Fin m → Bool) : VarSubst V := fun v ↦ by
  classical
  exact if h : ∃ i : Fin m, Y i = v then .inl (β (Classical.choose h)) else .inr (Lit.pos v)

/-- `assignVarsSubst Y β` evaluates `Y i` to the constant `β i`. -/
@[simp]
theorem assignVarsSubst_apply_Y {V : Type*} {m : ℕ} (Y : Fin m ↪ V)
    (β : Fin m → Bool) (i : Fin m) : assignVarsSubst Y β (Y i) = .inl (β i) := by
  classical
  have hex : ∃ j : Fin m, Y j = Y i := ⟨i, rfl⟩
  simp only [assignVarsSubst, hex, ↓reduceDIte]
  rw [Y.injective (Classical.choose_spec hex)]

/-- `assignVarsSubst Y β` leaves every variable outside the range of `Y` fixed. -/
theorem assignVarsSubst_apply_of_ne {V : Type*} {m : ℕ} (Y : Fin m ↪ V)
    (β : Fin m → Bool) {v : V} (hv : ∀ i, Y i ≠ v) :
    assignVarsSubst Y β v = .inr (Lit.pos v) := by
  classical
  have hne : ¬ ∃ i : Fin m, Y i = v := fun ⟨i, hi⟩ ↦ hv i hi
  simp [assignVarsSubst, hne]

/-- A variable substitution `ρ` leaving `Y : Fin m ↪ CircuitVar n s` unset is *`k`-determined* if
every evaluation variable `Out_α(v)`, `In_α(v, 1)`, `In_α(v, 2)` agrees on all satisfying
assignments of `Circuit_s(T)|_ρ` (`T ∈ C_ρ`) with a Boolean-valued multilinear polynomial in `ℝ[Y]`
depending on at most `k` variables (Definition 3.2, `def:determined`). -/
@[expose]
def IsKDetermined {n s m : ℕ} (ρ : VarSubst (CircuitVar n s)) (k : ℕ)
    (Y : Fin m ↪ CircuitVar n s)
    (gout : Fin s → BitString n → MvPolynomial (Fin m) ℝ)
    (gin : Fin s → BitString n → Bool → MvPolynomial (Fin m) ℝ) : Prop :=
  UnsetStructVars ρ Y ∧
  (∀ (v : Fin s) (α : BitString n),
    (∀ i, (gout v α).degreeOf i ≤ 1) ∧ (gout v α).vars.card ≤ k ∧
    (∀ β : Fin m → Bool, ∃ b : Bool, eval (boolPoint ℝ β) (gout v α) = bReal b)) ∧
  (∀ (v : Fin s) (α : BitString n) (a : Bool),
    (∀ i, (gin v α a).degreeOf i ≤ 1) ∧ (gin v α a).vars.card ≤ k ∧
    (∀ β : Fin m → Bool, ∃ b : Bool, eval (boolPoint ℝ β) (gin v α a) = bReal b)) ∧
  ∀ (T : BitString n → Bool), T ∈ circuitSatSet n s ρ →
    ∀ σ : CircuitVar n s → Bool, SatisfiesTwin (ρ.restrict (circuitFormula s T)) σ →
      (∀ v α, bReal (ρ.evalBool σ (.outWire α v)) = eval (boolPoint ℝ (σ ∘ Y)) (gout v α)) ∧
      (∀ v α a, bReal (ρ.evalBool σ (.inWire α v a)) = eval (boolPoint ℝ (σ ∘ Y)) (gin v α a))

/-- A variable substitution `ρ` is *`m`-independent* with unset structure variables `Y` if every
assignment `β : Fin m → Bool` satisfies `|C_{ρ ∪ β}| = 1` (Definition 3.3). -/
@[expose]
def IsMIndependent {n s m : ℕ} (ρ : VarSubst (CircuitVar n s))
    (Y : Fin m ↪ CircuitVar n s) : Prop :=
  UnsetStructVars ρ Y ∧
  ∀ β : Fin m → Bool, ∃! T : BitString n → Bool,
    T ∈ circuitSatSet n s ((assignVarsSubst Y β).comp ρ)

private theorem totalDegree_le_card_vars_of_multilin {σ : Type*} {p : MvPolynomial σ ℝ}
    (hml : ∀ i, p.degreeOf i ≤ 1) : p.totalDegree ≤ p.vars.card := by
  classical
  rw [totalDegree]
  refine Finset.sup_le fun r hr ↦ ?_
  have hle1 : ∀ i ∈ r.support, r i ≤ 1 := fun i _ ↦ by
    have h1 : r i ≤ p.degreeOf i := by
      rw [degreeOf_eq_sup]
      exact Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s i) hr
    exact h1.trans (hml i)
  calc
    r.sum (fun _ e ↦ e) = ∑ i ∈ r.support, r i := rfl
    _ ≤ ∑ _i ∈ r.support, 1 := Finset.sum_le_sum hle1
    _ = r.support.card := by simp
    _ ≤ p.vars.card := Finset.card_le_card fun i hi ↦ mem_vars_of_mem_support hr hi

private noncomputable def evalVarPoly {n s m : ℕ}
    (gout : Fin s → BitString n → MvPolynomial (Fin m) ℝ)
    (gin : Fin s → BitString n → Bool → MvPolynomial (Fin m) ℝ) :
    CircuitVar n s → MvPolynomial (Fin m) ℝ
  | .outWire α v => gout v α
  | .inWire α v a => gin v α a
  | _ => 0

private noncomputable def residualBase {n s m : ℕ} (ρ : VarSubst (CircuitVar n s))
    (Y : Fin m ↪ CircuitVar n s)
    (gout : Fin s → BitString n → MvPolynomial (Fin m) ℝ)
    (gin : Fin s → BitString n → Bool → MvPolynomial (Fin m) ℝ)
    (u : CircuitVar n s) : MvPolynomial (Fin m) ℝ := by
  classical
  exact if hY : ∃ i : Fin m, Y i = u then X (Classical.choose hY)
    else if hw : ∃ p : CircuitVar n s × Bool, ρ p.1 = .inr (u, p.2) then
      let p := Classical.choose hw
      if p.2 then 1 - evalVarPoly gout gin p.1 else evalVarPoly gout gin p.1
    else 0

private noncomputable def residualPolySubst {n s m : ℕ} (ρ : VarSubst (CircuitVar n s))
    (Y : Fin m ↪ CircuitVar n s)
    (gout : Fin s → BitString n → MvPolynomial (Fin m) ℝ)
    (gin : Fin s → BitString n → Bool → MvPolynomial (Fin m) ℝ)
    (l : Lit (CircuitVar n s)) : MvPolynomial (Fin m) ℝ :=
  if l.2 then 1 - residualBase ρ Y gout gin l.1 else residualBase ρ Y gout gin l.1

/-- Lifted polynomial substitution `ρ̂ : Lit (CircuitVar n s) → ℝ[Fin m]` extending `ρ` by mapping
bar literals `x̄` to `1 - x`, unset structural variables `Y i` to `X i`, fixed structural variables
to their restricted constants/literals, and evaluation variables to `gout`, `gin1`, `gin2`
(Definition 3.5). -/
noncomputable def liftPolySubst {n s m : ℕ} (ρ : VarSubst (CircuitVar n s))
    (Y : Fin m ↪ CircuitVar n s)
    (gout : Fin s → BitString n → MvPolynomial (Fin m) ℝ)
    (gin : Fin s → BitString n → Bool → MvPolynomial (Fin m) ℝ) :
    Lit (CircuitVar n s) → MvPolynomial (Fin m) ℝ :=
  let base (w : CircuitVar n s) : MvPolynomial (Fin m) ℝ := match w with
    | .outWire α v => gout v α
    | .inWire α v a => gin v α a
    | w => match ρ w with
      | .inl b => boolConst b
      | .inr l => residualPolySubst ρ Y gout gin l
  fun l ↦ if l.2 then 1 - base l.1 else base l.1

/-- Target polynomial system (15) (`eqn:lb transfer lemma`) of Lemma 3.4:
`{gout_{s, α}(Y) - f(α) | α ∈ {0, 1}^n} ∪ {y_i ^ 2 - y_i | i ∈ [m]}`. -/
noncomputable def transferFormula {n m : ℕ} (s : ℕ) (f : BitString n → Bool)
    (gout : Fin s → BitString n → MvPolynomial (Fin m) ℝ) : List (MvPolynomial (Fin m) ℝ) :=
  (if hs : 0 < s then
    (Finset.univ : Finset (BitString n)).toList.map fun α ↦
      gout ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ α - boolConst (f α)
  else [1]) ++
  (Finset.univ : Finset (Fin m)).toList.map (boolAxiom ℝ)

private theorem residualBase_Y {n s m : ℕ} (ρ : VarSubst (CircuitVar n s))
    (Y : Fin m ↪ CircuitVar n s) (gout : Fin s → BitString n → MvPolynomial (Fin m) ℝ)
    (gin : Fin s → BitString n → Bool → MvPolynomial (Fin m) ℝ) (i : Fin m) :
    residualBase ρ Y gout gin (Y i) = X i := by
  classical
  have hex : ∃ j : Fin m, Y j = Y i := ⟨i, rfl⟩
  simp only [residualBase, hex, ↓reduceDIte]
  rw [Y.injective (Classical.choose_spec hex)]

private theorem exists_witness_of_mIndependent {n s m : ℕ} {ρ : VarSubst (CircuitVar n s)}
    {Y : Fin m ↪ CircuitVar n s} (hind : IsMIndependent ρ Y) (β : Fin m → Bool) :
    ∃ (T : BitString n → Bool) (σ : CircuitVar n s → Bool),
      T ∈ circuitSatSet n s ρ ∧
      SatisfiesTwin (ρ.restrict (circuitFormula s T)) σ ∧
      σ ∘ Y = β := by
  obtain ⟨_, hall⟩ := hind
  obtain ⟨T, ⟨σ₀, hσ₀⟩, -⟩ := hall β
  rw [satisfiesTwin_restrict_iff] at hσ₀
  let σ : CircuitVar n s → Bool := (assignVarsSubst Y β).evalBool σ₀
  have hcomp : ((assignVarsSubst Y β).comp ρ).evalBool σ₀ = ρ.evalBool σ := by
    funext w
    rcases hw : ρ w with b | ⟨u, _ | _⟩
    · simp [hw]
    · simp [TwinVarSubst.toAtomSubst_eq_match, TwinVarSubst.evalBool_eq_match, Lit.evalBool_eq_ite,
        σ, hw]
    · rcases ha : assignVarsSubst Y β u with b' | ⟨u', _ | _⟩ <;>
        simp [TwinVarSubst.toAtomSubst_eq_match, TwinVarSubst.evalBool_eq_match,
          Lit.evalBool_eq_ite, Lit.compl_eq_pair, σ, hw, ha]
  rw [hcomp] at hσ₀
  have hsat : SatisfiesTwin (ρ.restrict (circuitFormula s T)) σ :=
    (satisfiesTwin_restrict_iff ρ _ σ).mpr hσ₀
  exact ⟨T, σ, ⟨σ, hsat⟩, hsat, funext fun i ↦ by simp [σ]⟩

private theorem eval_liftPolySubst_eq {n s m : ℕ} {ρ : VarSubst (CircuitVar n s)} {k : ℕ}
    {Y : Fin m ↪ CircuitVar n s} {gout : Fin s → BitString n → MvPolynomial (Fin m) ℝ}
    {gin : Fin s → BitString n → Bool → MvPolynomial (Fin m) ℝ}
    (hkd : IsKDetermined ρ k Y gout gin) {T : BitString n → Bool} (hT : T ∈ circuitSatSet n s ρ)
    {σ : CircuitVar n s → Bool} (hσ : SatisfiesTwin (ρ.restrict (circuitFormula s T)) σ)
    (l : Lit (CircuitVar n s)) :
    eval (boolPoint ℝ (σ ∘ Y)) (liftPolySubst ρ Y gout gin l) =
      boolPoint ℝ (Lit.evalBool (ρ.evalBool σ)) l := by
  obtain ⟨⟨_, hstruct⟩, _, _, hagree⟩ := hkd
  obtain ⟨hout, hin⟩ := hagree T hT σ hσ
  have hbase : ∀ w : CircuitVar n s,
      eval (boolPoint ℝ (σ ∘ Y)) (liftPolySubst ρ Y gout gin (Lit.pos w)) =
        bReal (ρ.evalBool σ w) := fun w ↦ by
    have hst : w.isStructure = true →
        eval (boolPoint ℝ (σ ∘ Y))
          (match ρ w with | .inl b => boolConst b | .inr l => residualPolySubst ρ Y gout gin l) =
          bReal (ρ.evalBool σ w) := fun hw ↦ by
      rcases hstruct w hw with ⟨b, hb⟩ | ⟨i, _ | _, hi⟩
      · simp [hb, eval_boolConst]
      · cases h : σ (Y i) <;>
          simp [hi, residualPolySubst, residualBase_Y, Lit.evalBool_eq_ite, Function.comp_apply,
            bReal_eq_ite, h]
      · cases h : σ (Y i) <;>
          simp [hi, residualPolySubst, residualBase_Y, Lit.evalBool_eq_ite, Function.comp_apply,
            bReal_eq_ite, h]
    cases w with
    | outWire α v => exact (hout v α).symm
    | inWire α v a => exact (hin v α a).symm
    | _ => exact hst rfl
  rcases l with ⟨w, _ | _⟩
  · have hb := hbase w
    cases h : ρ.evalBool σ w <;> simp_all [Lit.evalBool_eq_ite, Lit.pos_eq_pair, bReal_eq_ite]
  · have hneg : liftPolySubst ρ Y gout gin (w, true) =
        1 - liftPolySubst ρ Y gout gin (Lit.pos w) := rfl
    rw [hneg, map_sub, map_one, hbase w]
    cases h : ρ.evalBool σ w <;> simp [Lit.evalBool_eq_ite, bReal_eq_ite, h]

private theorem residualPolySubst_spec {n s m : ℕ} {ρ : VarSubst (CircuitVar n s)} {k : ℕ}
    (hk : 1 ≤ k) {Y : Fin m ↪ CircuitVar n s}
    {gout : Fin s → BitString n → MvPolynomial (Fin m) ℝ}
    {gin : Fin s → BitString n → Bool → MvPolynomial (Fin m) ℝ}
    (hind : IsMIndependent ρ Y) (hkd : IsKDetermined ρ k Y gout gin) :
    (∀ l, (residualPolySubst ρ Y gout gin l).totalDegree ≤ k) ∧
    (aeval (residualPolySubst ρ Y gout gin)).comp ρ.toAtomSubst.evalHom =
      aeval (liftPolySubst ρ Y gout gin) := by
  classical
  obtain ⟨⟨hY, hstruct⟩, hgout, hgin, hagree⟩ := hkd
  have hsub1 : ∀ p : MvPolynomial (Fin m) ℝ, (∀ j, p.degreeOf j ≤ 1) →
      ∀ j, (1 - p).degreeOf j ≤ 1 := fun p hp j ↦
    (degreeOf_sub_le j 1 p).trans (max_le (by simp) (hp j))
  have htd_sub : ∀ p : MvPolynomial (Fin m) ℝ, p.totalDegree ≤ k → (1 - p).totalDegree ≤ k :=
    fun p hp ↦ (totalDegree_sub 1 p).trans (max_le (by simp) hp)
  have hev_ml : ∀ w, (∀ j, (evalVarPoly gout gin w).degreeOf j ≤ 1) ∧
      (evalVarPoly gout gin w).totalDegree ≤ k := fun w ↦ by
    cases w with
    | outWire α v =>
      exact ⟨(hgout v α).1,
        (totalDegree_le_card_vars_of_multilin (hgout v α).1).trans (hgout v α).2.1⟩
    | inWire α v a =>
      exact ⟨(hgin v α a).1,
        (totalDegree_le_card_vars_of_multilin (hgin v α a).1).trans (hgin v α a).2.1⟩
    | _ => exact ⟨by simp [evalVarPoly], by simp [evalVarPoly]⟩
  have hbase_ml : ∀ u, (∀ j, (residualBase ρ Y gout gin u).degreeOf j ≤ 1) ∧
      (residualBase ρ Y gout gin u).totalDegree ≤ k := fun u ↦ by
    dsimp only [residualBase]
    split_ifs with h1 h2 h3
    · exact ⟨fun j ↦ (degreeOf_le_totalDegree _ _).trans (totalDegree_var_le _),
        (totalDegree_var_le _).trans hk⟩
    · exact ⟨hsub1 _ (hev_ml _).1, htd_sub _ (hev_ml _).2⟩
    · exact ⟨(hev_ml _).1, (hev_ml _).2⟩
    · exact ⟨by simp, by simp⟩
  have hres_ml : ∀ l, (∀ j, (residualPolySubst ρ Y gout gin l).degreeOf j ≤ 1) ∧
      (residualPolySubst ρ Y gout gin l).totalDegree ≤ k := by
    rintro ⟨u, _ | _⟩
    · exact hbase_ml u
    · exact ⟨hsub1 _ (hbase_ml u).1, htd_sub _ (hbase_ml u).2⟩
  refine ⟨fun l ↦ (hres_ml l).2, MvPolynomial.algHom_ext ?_⟩
  have hev_agree : ∀ {T σ} (hT : T ∈ circuitSatSet n s ρ)
      (hσ : SatisfiesTwin (ρ.restrict (circuitFormula s T)) σ) (w : CircuitVar n s),
      w.isStructure = false →
      eval (boolPoint ℝ (σ ∘ Y)) (evalVarPoly gout gin w) = bReal (ρ.evalBool σ w) := by
    intro T σ hT hσ w hw
    cases w with
    | outWire α v => exact ((hagree T hT σ hσ).1 v α).symm
    | inWire α v a => exact ((hagree T hT σ hσ).2 v α a).symm
    | _ => simp [CircuitVar.isStructure_eq_match] at hw
  have hres_eval_on_img : ∀ {T σ} (hT : T ∈ circuitSatSet n s ρ)
      (hσ : SatisfiesTwin (ρ.restrict (circuitFormula s T)) σ)
      {w : CircuitVar n s} {l : Lit (CircuitVar n s)}, ρ w = .inr l →
      eval (boolPoint ℝ (σ ∘ Y)) (residualPolySubst ρ Y gout gin l) =
        bReal (Lit.evalBool σ l) := by
    intro T σ hT hσ w ⟨u, isNeg⟩ hrw
    have hu : eval (boolPoint ℝ (σ ∘ Y)) (residualBase ρ Y gout gin u) = bReal (σ u) := by
      dsimp only [residualBase]
      by_cases hexY : ∃ i : Fin m, Y i = u
      · simp only [hexY, ↓reduceDIte]
        have hi := Classical.choose_spec hexY
        cases h : σ u <;> simp [Function.comp_apply, hi, bReal_eq_ite, h]
      · have hexW : ∃ p : CircuitVar n s × Bool, ρ p.1 = .inr (u, p.2) := ⟨(w, isNeg), hrw⟩
        simp only [hexY, ↓reduceDIte, hexW]
        set p := Classical.choose hexW
        have hp : ρ p.1 = .inr (u, p.2) := Classical.choose_spec hexW
        have hp_ev : p.1.isStructure = false := by
          cases hs : p.1.isStructure
          · rfl
          · rcases hstruct p.1 hs with ⟨b, hb⟩ | ⟨i, b, hi⟩
            · rw [hp] at hb; cases hb
            · rw [hp] at hi; injection hi with hpair
              exact (hexY ⟨i, (congrArg Prod.fst hpair).symm⟩).elim
        have heq := hev_agree hT hσ p.1 hp_ev
        have hrb : ρ.evalBool σ p.1 = Lit.evalBool σ (u, p.2) := by
          simp [hp]
        rw [hrb] at heq
        cases hp2 : p.2 <;> cases hsu : σ u <;> simp_all [Lit.evalBool_eq_ite, bReal_eq_ite]
    cases isNeg <;> cases hsu : σ u <;> simp_all [residualPolySubst, Lit.evalBool_eq_ite,
      bReal_eq_ite]
  have hpos : ∀ w : CircuitVar n s,
      aeval (residualPolySubst ρ Y gout gin) (ρ.toAtomSubst.toPoly (Lit.pos w)) =
        liftPolySubst ρ Y gout gin (Lit.pos w) := fun w ↦ by
    have hev_case : w.isStructure = false →
        aeval (residualPolySubst ρ Y gout gin) (ρ.toAtomSubst.toPoly (Lit.pos w)) =
          evalVarPoly gout gin w := fun hw ↦ by
      have hmlL : ∀ j, (aeval (residualPolySubst ρ Y gout gin)
          (ρ.toAtomSubst.toPoly (Lit.pos w))).degreeOf j ≤ 1 := fun j ↦ by
        rcases h : ρ w with (_ | _) | l' <;>
          simp [TwinVarSubst.toAtomSubst_eq_match, Lit.pos_eq_pair, h, (hres_ml _).1 j]
      refine eq_of_degreeOf_le_one_of_eval_boolPoint hmlL (hev_ml w).1 fun β ↦ ?_
      obtain ⟨T, σ, hT, hσ, rfl⟩ := exists_witness_of_mIndependent hind β
      rw [hev_agree hT hσ w hw]
      rcases hrw : ρ w with (_ | _) | l'
      · simp [TwinVarSubst.toAtomSubst_eq_match, Lit.pos_eq_pair, hrw, bReal_eq_ite]
      · simp [TwinVarSubst.toAtomSubst_eq_match, Lit.pos_eq_pair, hrw, bReal_eq_ite]
      · simpa [TwinVarSubst.toAtomSubst_eq_match, Lit.pos_eq_pair,
        AtomSubst.toPoly_eq_match, TwinVarSubst.evalBool_eq_match, hrw]
          using hres_eval_on_img hT hσ hrw
    have hst_case : w.isStructure = true →
        aeval (residualPolySubst ρ Y gout gin) (ρ.toAtomSubst.toPoly (Lit.pos w)) =
          (match ρ w with | .inl b => boolConst b | .inr l => residualPolySubst ρ Y gout gin l) :=
      fun _ ↦ by
        rcases hw : ρ w with (_ | _) | l' <;>
          simp [TwinVarSubst.toAtomSubst_eq_match, Lit.pos_eq_pair, boolConst_eq_ite, hw]
    cases w with
    | outWire α v => exact hev_case rfl
    | inWire α v a => exact hev_case rfl
    | _ => exact hst_case rfl
  rintro ⟨w, _ | _⟩
  · simpa only [AlgHom.comp_apply, AtomSubst.evalHom_eq_aeval, aeval_X,
    Lit.pos_eq_pair] using hpos w
  · simp only [AlgHom.comp_apply, AtomSubst.evalHom_eq_aeval, aeval_X]
    have hnegL : aeval (residualPolySubst ρ Y gout gin) (ρ.toAtomSubst.toPoly (w, true)) =
        1 - aeval (residualPolySubst ρ Y gout gin) (ρ.toAtomSubst.toPoly (Lit.pos w)) := by
      rcases hw : ρ w with (_ | _) | ⟨u, _ | _⟩ <;>
        simp [TwinVarSubst.toAtomSubst_eq_match, Lit.pos_eq_pair, Lit.compl_eq_pair,
          residualPolySubst, hw]
    rw [hnegL, hpos w]; rfl

/-- **Claim 3.6** (`claim:tau-rho`): for every natural `m`-independent `k`-determined variable
substitution `ρ` of `Circuit_s(f)`, every axiom of `Circuit_s(f)|_{ρ̂}` either belongs to the
transfer formula (15) or vanishes identically on `{0, 1}^m`. -/
theorem tau_rho_decomposition {n s m k : ℕ} {ρ : VarSubst (CircuitVar n s)}
    {Y : Fin m ↪ CircuitVar n s} {gout : Fin s → BitString n → MvPolynomial (Fin m) ℝ}
    {gin : Fin s → BitString n → Bool → MvPolynomial (Fin m) ℝ}
    (_hnat : IsNaturalSubst ρ) (hind : IsMIndependent ρ Y)
    (hkd : IsKDetermined ρ k Y gout gin) (f : BitString n → Bool) :
    ∀ p ∈ restrictPolySubst (liftPolySubst ρ Y gout gin) (circuitFormula s f),
      p ∈ transferFormula s f gout ∨ ∀ β : Fin m → Bool, eval (boolPoint ℝ β) p = 0 := by
  classical
  set ρhat := liftPolySubst ρ Y gout gin
  intro p hp
  simp only [restrictPolySubst_eq_filter, List.mem_filter, List.mem_map, decide_eq_true_eq] at hp
  obtain ⟨⟨q, hq, rfl⟩, _⟩ := hp
  simp only [circuitFormula_eq_append, List.mem_append] at hq
  have hvanish : q ∈ circuitStructAxioms n s ++ circuitEvalAxioms n s ++
      twinBoolAxioms (CircuitVar n s) →
      ∀ β : Fin m → Bool, eval (boolPoint ℝ β) (aeval ρhat q) = 0 := fun hq' β ↦ by
    obtain ⟨T, σ, hT, hσ, rfl⟩ := exists_witness_of_mIndependent hind β
    have heq : (eval (boolPoint ℝ (σ ∘ Y))).comp (aeval ρhat).toRingHom =
        eval (boolPoint ℝ (Lit.evalBool (ρ.evalBool σ))) :=
      MvPolynomial.ringHom_ext (fun r ↦ by simp) fun l ↦ by
        simpa using eval_liftPolySubst_eq hkd hT hσ l
    rw [show eval (boolPoint ℝ (σ ∘ Y)) (aeval ρhat q) =
      eval (boolPoint ℝ (Lit.evalBool (ρ.evalBool σ))) q from RingHom.congr_fun heq q]
    have hsat := (satisfiesTwin_restrict_iff ρ _ σ).mp hσ
    simp only [List.mem_append] at hq'
    rcases hq' with (h1 | h2) | h3
    · exact hsat q (by simp [circuitFormula_eq_append, h1])
    · exact hsat q (by simp [circuitFormula_eq_append, h2])
    · exact hsat q (by simp [circuitFormula_eq_append, h3])
  rcases hq with ((hS | hE) | hO) | hT
  · exact Or.inr (hvanish (by simp [hS]))
  · exact Or.inr (hvanish (by simp [hE]))
  · left
    simp only [transferFormula, List.mem_append]; left
    simp only [circuitOutputAxioms_eq_dite] at hO
    split_ifs at hO with hs
    · simp only [hs, ↓reduceDIte]
      obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hO
      have hbc : aeval ρhat (boolConst (f α)) = boolConst (f α) := by
        cases f α <;> simp [boolConst_eq_ite]
      have hcv : aeval ρhat (cvar (.outWire α ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩)) =
          gout ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ α := by
        simp [cvar_eq_X, ρhat, liftPolySubst, Lit.pos_eq_pair]
      rw [map_sub, hcv, hbc]
      exact List.mem_map_of_mem hα
    · simp only [hs, ↓reduceDIte]
      simp only [List.mem_singleton] at hO; subst hO; simp
  · exact Or.inr (hvanish (by simp [hT]))

/-- **Lemma 3.4** (`lem:circuit-to-poly`): for any natural `m`-independent `k`-determined (`k ≥ 1`)
variable substitution `ρ` of `Circuit_s(f)`, a degree-`d` SoS refutation of `Circuit_s(f)|_ρ`
induces a degree-`d * k` SoS refutation of the transfer formula (15). -/
theorem circuit_to_poly_degree_lower_bound {n s m k d : ℕ} (hk : 1 ≤ k)
    {ρ : VarSubst (CircuitVar n s)} {Y : Fin m ↪ CircuitVar n s}
    {gout : Fin s → BitString n → MvPolynomial (Fin m) ℝ}
    {gin : Fin s → BitString n → Bool → MvPolynomial (Fin m) ℝ}
    (hnat : IsNaturalSubst ρ) (hind : IsMIndependent ρ Y)
    (hkd : IsKDetermined ρ k Y gout gin) {f : BitString n → Bool}
    (href : SosRefutableInDegree (ρ.restrict (circuitFormula s f)) d) :
    SosRefutableInDegree (transferFormula s f gout) (d * k) := by
  classical
  obtain ⟨hdeg_res, hcomp⟩ := residualPolySubst_spec hk hind hkd
  have hsub : ∀ p ∈ restrictPolySubst (residualPolySubst ρ Y gout gin)
      (ρ.restrict (circuitFormula s f)),
      p ∈ restrictPolySubst (liftPolySubst ρ Y gout gin) (circuitFormula s f) := fun p hp ↦ by
    simp only [restrictPolySubst_eq_filter, TwinVarSubst.restrict_eq_restrictSystem,
      AtomSubst.restrictSystem_eq_filter,
      List.mem_filter, List.mem_map, decide_eq_true_eq] at hp
    obtain ⟨⟨_, ⟨⟨q, hq, rfl⟩, _⟩, rfl⟩, hne⟩ := hp
    have heq : aeval (residualPolySubst ρ Y gout gin) (ρ.toAtomSubst.evalHom q) =
        aeval (liftPolySubst ρ Y gout gin) q := AlgHom.congr_fun hcomp q
    rw [heq] at hne ⊢
    simp only [restrictPolySubst_eq_filter, List.mem_filter, List.mem_map, decide_eq_true_eq]
    exact ⟨⟨q, hq, rfl⟩, hne⟩
  have hdecomp : ∀ p ∈ restrictPolySubst (residualPolySubst ρ Y gout gin)
      (ρ.restrict (circuitFormula s f)),
      p ∈ transferFormula s f gout ∨ ∀ β : Fin m → Bool, eval (boolPoint ℝ β) p = 0 :=
    fun p hp ↦ tau_rho_decomposition hnat hind hkd f p (hsub p hp)
  have href₁ : SosRefutableInDegree
      (restrictPolySubst (residualPolySubst ρ Y gout gin) (ρ.restrict (circuitFormula s f)))
      (d * k) := SosRefutableInDegree.polySubst href hdeg_res
  generalize restrictPolySubst (residualPolySubst ρ Y gout gin)
    (ρ.restrict (circuitFormula s f)) = F₁ at href₁ hdecomp
  obtain ⟨π, hπ⟩ := href₁
  obtain ⟨hmul, hsq⟩ := SosProof.degree_le_iff.mp hπ
  have hterm : ∀ i : Fin F₁.length,
      NsDerivableInDegree (transferFormula s f gout) (π.mult i * F₁.get i) (d * k) := fun i ↦ by
    rcases hdecomp _ (List.get_mem F₁ i) with htf | hzero
    · exact NsDerivableInDegree.of_list [(π.mult i, F₁.get i)]
        (fun pr h ↦ by obtain rfl := List.mem_singleton.mp h; exact ⟨htf, hmul i⟩)
        (by simp)
    · have hprod_zero : ∀ β : Fin m → Bool,
          eval (boolPoint ℝ β) (π.mult i * F₁.get i) = 0 := fun β ↦ by
        rw [map_mul, hzero β, mul_zero]
      obtain ⟨q, hq_eq, hq_deg, -⟩ := zero_mod_bool (hmul i) hprod_zero
      refine NsDerivableInDegree.of_list
        ((List.finRange m).map fun j ↦ (q j, boolAxiom ℝ j)) ?_ ?_
      · intro pr hpr
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hpr
        refine ⟨?_, hq_deg j⟩
        simp only [transferFormula, List.mem_append]; right
        exact List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ j))
      · rw [hq_eq, List.map_map, ← Fin.sum_univ_def]; rfl
  obtain ⟨mult, heq_sum, hdeg_sum⟩ :=
    NsDerivableInDegree.finsetSum (Finset.univ : Finset (Fin F₁.length)) (fun i _ ↦ hterm i)
  refine ⟨⟨mult, π.squares, ?_⟩, SosProof.degree_le_iff.mpr ⟨hdeg_sum, hsq⟩⟩
  rw [heq_sum, π.eq]

/-! ### Monotone Restrictions (§5) and Transfer to Grigoriev's XOR-CSP Lower Bound -/

/-- A variable substitution `ρ` is `k`-determined for `Circuit_s^mon(f)` if `ρ.comp monotoneSubst`
is `k`-determined for `Circuit_s(f)` (`monotone-lb.tex:79-89`). -/
@[expose]
def IsMonotoneKDetermined {n s m : ℕ} (ρ : VarSubst (CircuitVar n s)) (k : ℕ)
    (Y : Fin m ↪ CircuitVar n s)
    (gout : Fin s → BitString n → MvPolynomial (Fin m) ℝ)
    (gin : Fin s → BitString n → Bool → MvPolynomial (Fin m) ℝ) : Prop :=
  IsKDetermined (ρ.comp (monotoneSubst n s)) k Y gout gin

theorem isMonotoneKDetermined_iff {n s m : ℕ} (ρ : VarSubst (CircuitVar n s)) (k : ℕ)
    (Y : Fin m ↪ CircuitVar n s)
    (gout : Fin s → BitString n → MvPolynomial (Fin m) ℝ)
    (gin : Fin s → BitString n → Bool → MvPolynomial (Fin m) ℝ) :
    IsMonotoneKDetermined ρ k Y gout gin ↔
      IsKDetermined (ρ.comp (monotoneSubst n s)) k Y gout gin :=
  Iff.rfl

/-- A variable substitution `ρ` is `m`-independent for `Circuit_s^mon(f)` if `ρ.comp monotoneSubst`
is `m`-independent for `Circuit_s(f)` (`monotone-lb.tex:79-89`). -/
@[expose]
def IsMonotoneMIndependent {n s m : ℕ} (ρ : VarSubst (CircuitVar n s))
    (Y : Fin m ↪ CircuitVar n s) : Prop :=
  IsMIndependent (ρ.comp (monotoneSubst n s)) Y

theorem isMonotoneMIndependent_iff {n s m : ℕ} (ρ : VarSubst (CircuitVar n s))
    (Y : Fin m ↪ CircuitVar n s) :
    IsMonotoneMIndependent ρ Y ↔ IsMIndependent (ρ.comp (monotoneSubst n s)) Y :=
  Iff.rfl

/-- Monotone analogue of Lemma 3.4 (`monotone-lb.tex:79-89, 274-288`): a degree-`d` SoS refutation
of `Circuit_s^mon(f)|_ρ` induces a degree-`d * k` refutation of `transferFormula s f gout`. -/
theorem monotone_circuit_to_poly_degree_lower_bound {n s m k d : ℕ} (hk : 1 ≤ k)
    {ρ : VarSubst (CircuitVar n s)} {Y : Fin m ↪ CircuitVar n s}
    {gout : Fin s → BitString n → MvPolynomial (Fin m) ℝ}
    {gin : Fin s → BitString n → Bool → MvPolynomial (Fin m) ℝ}
    (hnat : IsNaturalSubst ρ) (hind : IsMonotoneMIndependent ρ Y)
    (hkd : IsMonotoneKDetermined ρ k Y gout gin) {f : BitString n → Bool}
    (href : SosRefutableInDegree (ρ.restrict (monotoneCircuitFormula s f)) d) :
    SosRefutableInDegree (transferFormula s f gout) (d * k) := by
  rw [monotoneCircuitFormula_eq_restrict, TwinVarSubst.restrict_restrict] at href
  have hnat' : IsNaturalSubst (ρ.comp (monotoneSubst n s)) := by
    intro w l hw hcomp
    cases w with
    | isNeg v => simp [monotoneSubst_eq_match] at hcomp
    | outWire _ _ => simp [CircuitVar.isStructure_eq_match] at hw
    | inWire _ _ _ => simp [CircuitVar.isStructure_eq_match] at hw
    | _ => exact hnat _ l hw (by simpa [TwinVarSubst.comp_eq_match, monotoneSubst_eq_match,
        TwinVarSubst.toAtomSubst_eq_match,
          Lit.pos_eq_pair] using hcomp)
  exact circuit_to_poly_degree_lower_bound hk hnat' hind hkd href

/-- If `gout` at output gate `s - 1` computes `f(α)` outside `active : Finset (BitString n)` and
`⊕_{i ∈ N(α)} y_i` on `active`, where `adj` is an `(r, k, (3 / 4) * k)`-expander (`k ≥ 1`), then
any degree-`d * k` refutation of `transferFormula s f gout` satisfies `(r : ℝ) / 4 ≤ (d : ℝ)`. -/
theorem expander_degree_of_transferFormula {n s m r k d : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k)
    {adj : BitString n → Fin m → Prop}
    (hexp : IsExpander adj r k ((3 / 4 : ℝ) * (k : ℝ)))
    {gout : Fin s → BitString n → MvPolynomial (Fin m) ℝ}
    {f : BitString n → Bool} (active : Finset (BitString n))
    (hout : ∀ α : BitString n,
      gout ⟨s - 1, by omega⟩ α =
        if α ∈ active then xorBoolPoly (bipartiteNeighbors adj α) else boolConst (f α))
    (href : SosRefutableInDegree (transferFormula s f gout) (d * k)) :
    (r : ℝ) / 4 ≤ (d : ℝ) := by
  classical
  let Fxor := xorMultilinPolys adj active.toList f
  have hmem : ∀ p ∈ transferFormula s f gout, p = 0 ∨ p ∈ Fxor := by
    intro p hp
    simp only [transferFormula, show 0 < s by omega, ↓reduceDIte, List.mem_append] at hp
    rcases hp with h1 | h2
    · obtain ⟨α, _, rfl⟩ := List.mem_map.mp h1
      rw [hout α]
      by_cases hα : α ∈ active
      · right
        simp only [hα, ↓reduceIte, Fxor]
        have hbc : boolConst (f α) =
            (C (if f α then (1 : ℝ) else 0) : MvPolynomial (Fin m) ℝ) := by
          cases f α <;> simp [boolConst_eq_ite]
        rw [hbc]
        have hmem_map : xorBoolPoly (bipartiteNeighbors adj α) -
              C (if f α then (1 : ℝ) else 0) ∈
            active.toList.map (fun u ↦
              xorBoolPoly (bipartiteNeighbors adj u) - C (if f u then (1 : ℝ) else 0)) :=
          List.mem_map_of_mem (Finset.mem_toList.mpr hα)
        exact List.mem_append_left _ hmem_map
      · left; simp [hα]
    · right
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h2
      exact List.mem_append_right _ (List.mem_map_of_mem hi)
  obtain ⟨π, hπ⟩ := href
  obtain ⟨hmul, hsq⟩ := SosProof.degree_le_iff.mp hπ
  let F₀ := transferFormula s f gout
  let terms : List (MvPolynomial (Fin m) ℝ × MvPolynomial (Fin m) ℝ) :=
    ((List.finRange F₀.length).map fun i ↦ (π.mult i, F₀.get i)).filter fun pr ↦ pr.2 ≠ 0
  have href' : SosRefutableInDegree Fxor (d * k) := by
    refine SosRefutableInDegree.of_list terms ?_ π.squares hsq ?_
    · intro pr hpr
      simp only [terms, List.mem_filter, List.mem_map, List.mem_finRange, true_and,
        decide_eq_true_eq] at hpr
      obtain ⟨⟨i, rfl⟩, hne⟩ := hpr
      rcases hmem _ (List.get_mem F₀ i) with h0 | hx
      · exact (hne h0).elim
      · exact ⟨hx, hmul i⟩
    · have hsum_eq : (terms.map fun pr ↦ pr.1 * pr.2).sum =
          ∑ i : Fin F₀.length, π.mult i * F₀.get i := by
        have hfilt : ∀ l : List (MvPolynomial (Fin m) ℝ × MvPolynomial (Fin m) ℝ),
            ((l.filter fun pr ↦ decide (pr.2 ≠ 0)).map fun pr ↦ pr.1 * pr.2).sum =
              (l.map fun pr ↦ pr.1 * pr.2).sum := fun l ↦ by
          induction l with
          | nil => simp
          | cons a as ih =>
            rw [List.filter_cons, List.map_cons, List.sum_cons]
            split_ifs with ha
            · rw [List.map_cons, List.sum_cons, ih]
            · have h0 : a.2 = 0 := not_ne_iff.mp fun hne ↦ ha (decide_eq_true hne)
              rw [h0, mul_zero, zero_add, ih]
        dsimp only [terms]
        rw [hfilt, List.map_map, ← Fin.sum_univ_def]; rfl
      rw [hsum_eq]
      exact π.eq
  have hexp' : IsBipartiteExpander adj r k ((1 / 2 + 1 / 4 : ℝ) * (k : ℝ)) := by
    convert hexp using 2; norm_num
  have hgrig := grigoriev_xor_multilin_sos_degree (by norm_num : (0 : ℝ) < 1 / 4) hexp'
    active.toList f href'
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  push_cast at hgrig
  nlinarith

end Papers.arxiv_2311_12994
