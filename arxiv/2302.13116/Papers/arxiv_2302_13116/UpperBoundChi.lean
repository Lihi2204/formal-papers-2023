module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Göller, Nathan Grosshans, "The
   $\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages", arXiv:2302.13116,
   https://arxiv.org/abs/2302.13116, DOI: https://doi.org/10.46298/lmcs-22(3:5)2026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13116.UpperBoundDecomp
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.FinCases

/-!
# $\mathrm{FO}_{\Sigma, \mathrm{match}}[+]$ Context Evaluation Formulas $\chi_{d, e}$ (Section 5.3)

This module constructs the $\mathrm{FO}_{\Sigma, \mathrm{match}}[+]$ helper predicates and
vertical context evaluation formulas $\chi_{d, e}(x, x', y', y)$ from Section 5.3 of *"The
$\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages"* (Göller & Grosshans,
`arXiv:2302.13116`):

* Factor well-matchedness and context well-matchedness formulas (`wmFactorFormula`, `inCtxRange`,
  `ctxWMFormula`).
* Enclosure, vertical pivot, and open-interval evaluation formulas (`enclosedFormula`,
  `pivotFormula`, `openEvalFormula`).
* Letter-translation formulas `tauZero`, `tauOne`, `tauTwo`, and the vertical evaluation formula
  `chiFormula` with its general soundness and completeness theorem `realize_chiFormula`.

## Main definitions

* `wmFactorFormula`, `inCtxRange`, `ctxWMFormula`
* `enclosedFormula`, `pivotFormula`, `openEvalFormula`
* `tauZero`, `tauOne`, `tauTwo`, `chiFormula`

## Main results

* `realize_wmFactorFormula`, `realize_ctxWMFormula`, `realize_enclosedFormula`,
  `realize_pivotFormula`, `realize_openEvalFormula`
* `isFOWithMatchPlus_chiFormula`, `realize_chiFormula`
-/

public section

namespace Papers.arxiv_2302_13116

open WordFOFormula

section FOChi

variable {α : Type} [Fintype α] (V : VPAlphabet α) (L : Language α)

/-- `FO_{Σ, match}[+]` formula checking that every call and return in `[x, y]` has a partner in
`[x, y]`. -/
noncomputable def wmFactorFormula {m : ℕ} (x y : Fin m) : WordFOFormula α m :=
  and (leOfAdd x y)
    (all <| .imp (and (leOfAdd x.castSucc (Fin.last m)) (leOfAdd (Fin.last m) y.castSucc))
      (and
        (.imp (kindPred V .call (Fin.last m))
          (.ex (and (leOfAdd x.castSucc.castSucc (Fin.last (m + 1)))
            (and (leOfAdd (Fin.last (m + 1)) y.castSucc.castSucc)
              (.matchRel (Fin.last m).castSucc (Fin.last (m + 1)))))))
        (.imp (kindPred V .ret (Fin.last m))
          (.ex (and (leOfAdd x.castSucc.castSucc (Fin.last (m + 1)))
            (and (leOfAdd (Fin.last (m + 1)) y.castSucc.castSucc)
              (.matchRel (Fin.last (m + 1)) (Fin.last m).castSucc)))))))

theorem isFOWithMatchPlus_wmFactorFormula {m : ℕ} (x y : Fin m) :
    (wmFactorFormula V x y).IsFOWithMatchPlus :=
  isFOWithMatchPlus_and (isFOPlus_leOfAdd x y).isFOWithMatchPlus
    (isFOWithMatchPlus_all
      ⟨isFOWithMatchPlus_and (isFOPlus_leOfAdd _ _).isFOWithMatchPlus
          (isFOPlus_leOfAdd _ _).isFOWithMatchPlus,
       isFOWithMatchPlus_and
        ⟨(isFOPlus_kindPred V _ _).isFOWithMatchPlus,
          isFOWithMatchPlus_and (isFOPlus_leOfAdd _ _).isFOWithMatchPlus
            (isFOWithMatchPlus_and (isFOPlus_leOfAdd _ _).isFOWithMatchPlus trivial)⟩
        ⟨(isFOPlus_kindPred V _ _).isFOWithMatchPlus,
          isFOWithMatchPlus_and (isFOPlus_leOfAdd _ _).isFOWithMatchPlus
            (isFOWithMatchPlus_and (isFOPlus_leOfAdd _ _).isFOWithMatchPlus trivial)⟩⟩)

theorem realize_wmFactorFormula {ℓ m : ℕ} {w : Fin ℓ → α} {M : Fin ℓ → Fin ℓ → Prop}
    {x y : Fin m} {v : Fin m → Fin ℓ} :
    (wmFactorFormula V x y).Realize w M v ↔
      (v x).val ≤ (v y).val ∧
      (∀ z : Fin ℓ, (v x).val ≤ z.val → z.val ≤ (v y).val → V.IsCall (w z) →
        ∃ z' : Fin ℓ, (v x).val ≤ z'.val ∧ z'.val ≤ (v y).val ∧ M z z') ∧
      (∀ z : Fin ℓ, (v x).val ≤ z.val → z.val ≤ (v y).val → V.IsRet (w z) →
        ∃ z' : Fin ℓ, (v x).val ≤ z'.val ∧ z'.val ≤ (v y).val ∧ M z' z) := by
  simp only [wmFactorFormula, realize_and, realize_leOfAdd, realize_all, Realize,
    realize_kindPred, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨hle, hall⟩
    refine ⟨hle, fun z h1 h2 hc => (hall z ⟨h1, h2⟩).1 hc,
      fun z h1 h2 hr => (hall z ⟨h1, h2⟩).2 hr⟩
  · rintro ⟨hle, hc, hr⟩
    exact ⟨hle, fun z ⟨h1, h2⟩ => ⟨hc z h1 h2, hr z h1 h2⟩⟩

/-- Formula checking `z ∈ [x, x'] ∪ [y', y]`. -/
def inCtxRange {m : ℕ} (x x' y' y z : Fin m) : WordFOFormula α m :=
  or (and (leOfAdd x z) (leOfAdd z x')) (and (leOfAdd y' z) (leOfAdd z y))

omit [Fintype α] in
theorem isFOPlus_inCtxRange {m : ℕ} (x x' y' y z : Fin m) :
    (inCtxRange (α := α) x x' y' y z).IsFOPlus :=
  isFOPlus_or (isFOPlus_and (isFOPlus_leOfAdd _ _) (isFOPlus_leOfAdd _ _))
    (isFOPlus_and (isFOPlus_leOfAdd _ _) (isFOPlus_leOfAdd _ _))

omit [Fintype α] in
@[simp]
theorem realize_inCtxRange {ℓ m : ℕ} {w : Fin ℓ → α} {M : Fin ℓ → Fin ℓ → Prop}
    {x x' y' y z : Fin m} {v : Fin m → Fin ℓ} :
    (inCtxRange (α := α) x x' y' y z).Realize w M v ↔
      ((v x).val ≤ (v z).val ∧ (v z).val ≤ (v x').val) ∨
      ((v y').val ≤ (v z).val ∧ (v z).val ≤ (v y).val) := by
  simp [inCtxRange]

/-- `FO_{Σ, match}[+]` formula checking `x ≤ x' < y' ≤ y`, `M(x, y)`, `M(x', y')`, and that every
call in `[x, x'] ∪ [y', y]` has an `M`-partner in `[x, x'] ∪ [y', y]`. -/
noncomputable def ctxWMFormula {m : ℕ} (x x' y' y : Fin m) : WordFOFormula α m :=
  and (leOfAdd x x') (and (ltOfAdd x' y') (and (leOfAdd y' y)
    (and (.matchRel x y) (and (.matchRel x' y')
      (all <| .imp (and (inCtxRange x.castSucc x'.castSucc y'.castSucc y.castSucc (Fin.last m))
          (kindPred V .call (Fin.last m)))
        (.ex (and (inCtxRange x.castSucc.castSucc x'.castSucc.castSucc y'.castSucc.castSucc
            y.castSucc.castSucc (Fin.last (m + 1)))
          (.matchRel (Fin.last m).castSucc (Fin.last (m + 1))))))))))

theorem isFOWithMatchPlus_ctxWMFormula {m : ℕ} (x x' y' y : Fin m) :
    (ctxWMFormula V x x' y' y).IsFOWithMatchPlus :=
  isFOWithMatchPlus_and (isFOPlus_leOfAdd _ _).isFOWithMatchPlus
    (isFOWithMatchPlus_and (isFOPlus_ltOfAdd _ _).isFOWithMatchPlus
      (isFOWithMatchPlus_and (isFOPlus_leOfAdd _ _).isFOWithMatchPlus
        (isFOWithMatchPlus_and trivial (isFOWithMatchPlus_and trivial
          (isFOWithMatchPlus_all
            ⟨isFOWithMatchPlus_and (isFOPlus_inCtxRange _ _ _ _ _).isFOWithMatchPlus
                (isFOPlus_kindPred V _ _).isFOWithMatchPlus,
             isFOWithMatchPlus_and (isFOPlus_inCtxRange _ _ _ _ _).isFOWithMatchPlus trivial⟩)))))

theorem realize_ctxWMFormula {ℓ m : ℕ} {w : Fin ℓ → α} {M : Fin ℓ → Fin ℓ → Prop}
    {x x' y' y : Fin m} {v : Fin m → Fin ℓ} :
    (ctxWMFormula V x x' y' y).Realize w M v ↔
      (v x).val ≤ (v x').val ∧ (v x').val < (v y').val ∧ (v y').val ≤ (v y).val ∧
      M (v x) (v y) ∧ M (v x') (v y') ∧
      (∀ z : Fin ℓ,
        (((v x).val ≤ z.val ∧ z.val ≤ (v x').val) ∨ ((v y').val ≤ z.val ∧ z.val ≤ (v y).val)) →
        V.IsCall (w z) →
        ∃ z' : Fin ℓ,
          (((v x).val ≤ z'.val ∧ z'.val ≤ (v x').val) ∨
            ((v y').val ≤ z'.val ∧ z'.val ≤ (v y).val)) ∧ M z z') := by
  simp only [ctxWMFormula, realize_and, realize_leOfAdd, realize_ltOfAdd, Realize,
    realize_all, realize_inCtxRange, realize_kindPred, Fin.snoc_last, Fin.snoc_castSucc]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr Iff.rfl ?_))))
  exact forall_congr' fun z => ⟨fun h h1 h2 => h ⟨h1, h2⟩, fun h ⟨h1, h2⟩ => h h1 h2⟩

/-- `FO_{Σ, match}[+]` formula for `IsEnclosedIn` inside `[x, y]`. -/
def enclosedFormula {m : ℕ} (x y z : Fin m) : WordFOFormula α m :=
  .ex (.ex (and (leOfAdd x.castSucc.castSucc (Fin.last m).castSucc)
    (and (leOfAdd (Fin.last (m + 1)) y.castSucc.castSucc)
      (and (.matchRel (Fin.last m).castSucc (Fin.last (m + 1)))
        (and (ltOfAdd (Fin.last m).castSucc z.castSucc.castSucc)
          (ltOfAdd z.castSucc.castSucc (Fin.last (m + 1))))))))

omit [Fintype α] in
theorem isFOWithMatchPlus_enclosedFormula {m : ℕ} (x y z : Fin m) :
    (enclosedFormula (α := α) x y z).IsFOWithMatchPlus :=
  isFOWithMatchPlus_and (isFOPlus_leOfAdd _ _).isFOWithMatchPlus
    (isFOWithMatchPlus_and (isFOPlus_leOfAdd _ _).isFOWithMatchPlus
      (isFOWithMatchPlus_and trivial
        (isFOWithMatchPlus_and (isFOPlus_ltOfAdd _ _).isFOWithMatchPlus
          (isFOPlus_ltOfAdd _ _).isFOWithMatchPlus)))

omit [Fintype α] in
theorem realize_enclosedFormula {ℓ m : ℕ} {w : Fin ℓ → α} {M : Fin ℓ → Fin ℓ → Prop}
    {x y z : Fin m} {v : Fin m → Fin ℓ} :
    (enclosedFormula (α := α) x y z).Realize w M v ↔
      ∃ p q : Fin ℓ, (v x).val ≤ p.val ∧ q.val ≤ (v y).val ∧ M p q ∧
        p.val < (v z).val ∧ (v z).val < q.val := by
  simp only [enclosedFormula, Realize, realize_and, realize_leOfAdd, realize_ltOfAdd,
    Fin.snoc_last, Fin.snoc_castSucc]

/-- `FO_{Σ, match}[+]` formula for `IsPivotIn` on context variables `x, x', y', y` and `z`. -/
def pivotFormula {m : ℕ} (x x' y' y z : Fin m) : WordFOFormula α m :=
  and (leOfAdd x z) (and (leOfAdd z x')
    (.ex (and (leOfAdd y'.castSucc (Fin.last m))
      (and (leOfAdd (Fin.last m) y.castSucc) (.matchRel z.castSucc (Fin.last m))))))

omit [Fintype α] in
theorem isFOWithMatchPlus_pivotFormula {m : ℕ} (x x' y' y z : Fin m) :
    (pivotFormula (α := α) x x' y' y z).IsFOWithMatchPlus :=
  isFOWithMatchPlus_and (isFOPlus_leOfAdd _ _).isFOWithMatchPlus
    (isFOWithMatchPlus_and (isFOPlus_leOfAdd _ _).isFOWithMatchPlus
      (isFOWithMatchPlus_and (isFOPlus_leOfAdd _ _).isFOWithMatchPlus
        (isFOWithMatchPlus_and (isFOPlus_leOfAdd _ _).isFOWithMatchPlus trivial)))

omit [Fintype α] in
theorem realize_pivotFormula {ℓ m : ℕ} {w : Fin ℓ → α} {M : Fin ℓ → Fin ℓ → Prop}
    {x x' y' y z : Fin m} {v : Fin m → Fin ℓ} :
    (pivotFormula (α := α) x x' y' y z).Realize w M v ↔
      (v x).val ≤ (v z).val ∧ (v z).val ≤ (v x').val ∧
      ∃ z' : Fin ℓ, (v y').val ≤ z'.val ∧ z'.val ≤ (v y).val ∧ M (v z) z' := by
  simp only [pivotFormula, realize_and, realize_leOfAdd, Realize, Fin.snoc_last, Fin.snoc_castSucc]

/-- Evaluate the open interior `(a, b)` against `r : SyntacticR V L` using a 2-variable evaluation
family `ηr : SyntacticR V L → WordFOFormula α 2`, handling the empty interior `a + 1 = b` when
`r = 1`. -/
noncomputable def openEvalFormula [DecidableEq (SyntacticR V L)]
    (ηr : SyntacticR V L → WordFOFormula α 2) (r : SyntacticR V L)
    {m : ℕ} (a b : Fin m) : WordFOFormula α m :=
  or (if r = 1 then succOfAdd a b else .falsum)
    (.ex (.ex (and (succOfAdd a.castSucc.castSucc (Fin.last m).castSucc)
      (and (succOfAdd (Fin.last (m + 1)) b.castSucc.castSucc)
        (and (leOfAdd (Fin.last m).castSucc (Fin.last (m + 1)))
          ((ηr r).rename ![(Fin.last m).castSucc, Fin.last (m + 1)]))))))

omit [Fintype α] in
theorem isFOWithMatchPlus_openEvalFormula [DecidableEq (SyntacticR V L)]
    {ηr : SyntacticR V L → WordFOFormula α 2} (hη : ∀ r, (ηr r).IsFOWithMatchPlus)
    (r : SyntacticR V L) {m : ℕ} (a b : Fin m) :
    (openEvalFormula V L ηr r a b).IsFOWithMatchPlus := by
  refine isFOWithMatchPlus_or ?_
    (isFOWithMatchPlus_and (isFOPlus_succOfAdd _ _).isFOWithMatchPlus
      (isFOWithMatchPlus_and (isFOPlus_succOfAdd _ _).isFOWithMatchPlus
        (isFOWithMatchPlus_and (isFOPlus_leOfAdd _ _).isFOWithMatchPlus ((hη r).rename _))))
  split_ifs
  · exact (isFOPlus_succOfAdd a b).isFOWithMatchPlus
  · trivial

omit [Fintype α] in
theorem realize_openEvalFormula [DecidableEq (SyntacticR V L)]
    {ℓ m : ℕ} {w : Fin ℓ → α} {M : Fin ℓ → Fin ℓ → Prop}
    {ηr : SyntacticR V L → WordFOFormula α 2} {r : SyntacticR V L}
    {a b : Fin m} {v : Fin m → Fin ℓ} :
    (openEvalFormula V L ηr r a b).Realize w M v ↔
      (r = 1 ∧ (v b).val = (v a).val + 1) ∨
      ∃ a' b' : Fin ℓ, a'.val = (v a).val + 1 ∧ (v b).val = b'.val + 1 ∧
        a'.val ≤ b'.val ∧ (ηr r).Realize w M ![a', b'] := by
  simp only [openEvalFormula, realize_or, Realize, realize_and, realize_succOfAdd, realize_leOfAdd,
    realize_rename, Fin.snoc_last, Fin.snoc_castSucc]
  refine or_congr ?_ (exists_congr fun a' => exists_congr fun b' =>
    and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_)))
  · split_ifs with hr
    · simp [hr]
    · simp [Realize, hr]
  · have hcomp : Fin.snoc (Fin.snoc v a') b' ∘ ![(Fin.last m).castSucc, Fin.last (m + 1)] =
        ![a', b'] := by funext k; fin_cases k <;> simp
    rw [hcomp]

/-- Letter-translation `τ_0` for `d = 0` (`longversion.tex:5235`): internal letters map to their
horizontal evaluation symbols, never to `none`. -/
@[expose] noncomputable def tauZero [DecidableEq (SyntacticR V L)]
    (b : EvalHorizAlpha V L) : WordFOFormula α 3 :=
  match b with
  | none => .falsum
  | some s =>
      listOr ((Finset.univ.toList.filter fun c : α =>
        if h : V.IsInt c then (syntacticHom V L).toFunR ⟨[c], .int h⟩ = s.1 else false).map
        fun c => .letter c 2)

@[simp] theorem tauZero_none [DecidableEq (SyntacticR V L)] :
    tauZero V L none = .falsum := rfl

theorem tauZero_some [DecidableEq (SyntacticR V L)]
    (s : { r : SyntacticR V L //
      ∃ w : WellMatchedWord V, w.val ≠ [] ∧ (syntacticHom V L).toFunR w = r }) :
    tauZero V L (some s) =
      listOr ((Finset.univ.toList.filter fun c : α =>
        if h : V.IsInt c then (syntacticHom V L).toFunR ⟨[c], .int h⟩ = s.1 else false).map
        fun c => .letter c 2) := rfl

theorem isFOWithMatchPlus_tauZero [DecidableEq (SyntacticR V L)] (b : EvalHorizAlpha V L) :
    (tauZero V L b).IsFOWithMatchPlus := by
  cases b with
  | none => trivial
  | some s =>
    refine isFOWithMatchPlus_listOr fun φ hφ => ?_
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hφ
    trivial

/-- Letter-translation `τ_1` for `d ≥ 1` (`longversion.tex:5255`): uses `ηUp : SyntacticR → Form 2`
for top-level wrapped blocks, internal letters for top-level internal positions, and `none`
everywhere else. -/
@[expose] noncomputable def tauOne [DecidableEq (SyntacticR V L)]
    (ηUp : SyntacticR V L → WordFOFormula α 2) (b : EvalHorizAlpha V L) : WordFOFormula α 3 :=
  match b with
  | none =>
      or (enclosedFormula 0 1 2) (kindPred V .call 2)
  | some s =>
      and (not (enclosedFormula 0 1 2))
        (or
          (listOr ((Finset.univ.toList.filter fun c : α =>
            if h : V.IsInt c then (syntacticHom V L).toFunR ⟨[c], .int h⟩ = s.1 else false).map
            fun c => .letter c 2))
          (.ex (and (leOfAdd 0 3) (and (.matchRel 3 2) ((ηUp s.1).rename ![3, 2])))))

theorem tauOne_none [DecidableEq (SyntacticR V L)] (ηUp : SyntacticR V L → WordFOFormula α 2) :
    tauOne V L ηUp none = or (enclosedFormula 0 1 2) (kindPred V .call 2) := rfl

theorem tauOne_some [DecidableEq (SyntacticR V L)] (ηUp : SyntacticR V L → WordFOFormula α 2)
    (s : { r : SyntacticR V L //
      ∃ w : WellMatchedWord V, w.val ≠ [] ∧ (syntacticHom V L).toFunR w = r }) :
    tauOne V L ηUp (some s) =
      and (not (enclosedFormula 0 1 2))
        (or
          (listOr ((Finset.univ.toList.filter fun c : α =>
            if h : V.IsInt c then (syntacticHom V L).toFunR ⟨[c], .int h⟩ = s.1 else false).map
            fun c => .letter c 2))
          (.ex (and (leOfAdd 0 3) (and (.matchRel 3 2) ((ηUp s.1).rename ![3, 2]))))) := rfl

theorem isFOWithMatchPlus_tauOne [DecidableEq (SyntacticR V L)]
    {ηUp : SyntacticR V L → WordFOFormula α 2} (hUp : ∀ r, (ηUp r).IsFOWithMatchPlus)
    (b : EvalHorizAlpha V L) : (tauOne V L ηUp b).IsFOWithMatchPlus := by
  cases b with
  | none =>
    exact isFOWithMatchPlus_or (isFOWithMatchPlus_enclosedFormula _ _ _)
      (isFOPlus_kindPred V _ _).isFOWithMatchPlus
  | some s =>
    refine isFOWithMatchPlus_and (isFOWithMatchPlus_not (isFOWithMatchPlus_enclosedFormula _ _ _))
      (isFOWithMatchPlus_or (isFOWithMatchPlus_listOr ?_)
        (isFOWithMatchPlus_and (isFOPlus_leOfAdd _ _).isFOWithMatchPlus
          (isFOWithMatchPlus_and trivial ((hUp s.1).rename _))))
    intro φ hφ; obtain ⟨c, _, rfl⟩ := List.mem_map.mp hφ; trivial

/-- Letter-translation `τ_2` for vertical evaluation (`longversion.tex:5420`): context vars
`0 = x, 1 = x', 2 = y', 3 = y`, position var `4 = z ∈ [x, x']`. -/
noncomputable def tauTwo [Fintype (SyntacticR V L)] [DecidableEq (SyntacticR V L)]
    [DecidableEq (syntacticExtAlgebra V L).O]
    (ηPrev : SyntacticR V L → WordFOFormula α 2) (b : EvalVertAlpha V L) : WordFOFormula α 5 :=
  match b with
  | none => not (pivotFormula 0 1 2 3 4)
  | some f =>
      and (pivotFormula 0 1 2 3 4)
        (or
          (and (eqOfAdd 4 0)
            (listOr ((Finset.univ.toList.flatMap fun a : α =>
              Finset.univ.toList.filterMap fun c : α =>
                if ha : V.IsCall a then
                  if hc : V.IsRet c then
                    if (syntacticHom V L).toFunO (Context.ofCallRet ha hc) = f.1 then
                      some (and (.letter a 0) (.letter c 3))
                    else none
                  else none
                else none))))
          (and (ltOfAdd 0 4)
            (.ex (.ex (.ex
              (and (leOfAdd 0 5) (and (ltOfAdd 5 4)
                (and (leOfAdd 2 6) (and (leOfAdd 6 3)
                  (and (.matchRel 5 6)
                    (and (leOfAdd 2 7) (and (leOfAdd 7 3)
                      (and (.matchRel 4 7) (and (ltOfAdd 7 6)
                        (and (all <| .imp (and (ltOfAdd 5 8) (ltOfAdd 8 4))
                            (not (pivotFormula 0 1 2 3 8)))
                          (listOr (Finset.univ.toList.flatMap fun rL : SyntacticR V L =>
                            Finset.univ.toList.flatMap fun rR : SyntacticR V L =>
                              Finset.univ.toList.flatMap fun a : α =>
                                Finset.univ.toList.filterMap fun c : α =>
                                  if ha : V.IsCall a then
                                    if hc : V.IsRet c then
                                      if (syntacticExtAlgebra V L).leftMulElem rL *
                                          (syntacticExtAlgebra V L).rightMulElem rR *
                                          (syntacticHom V L).toFunO (Context.ofCallRet ha hc) = f.1
                                      then
                                        some (and (.letter a 4) (and (.letter c 7)
                                          (and (openEvalFormula V L ηPrev rL 5 4)
                                            (openEvalFormula V L ηPrev rR 7 6))))
                                      else none
                                    else none
                                  else none)))))))))))))))))

theorem isFOWithMatchPlus_tauTwo [Fintype (SyntacticR V L)] [DecidableEq (SyntacticR V L)]
    [DecidableEq (syntacticExtAlgebra V L).O]
    {ηPrev : SyntacticR V L → WordFOFormula α 2} (hη : ∀ r, (ηPrev r).IsFOWithMatchPlus)
    (b : EvalVertAlpha V L) : (tauTwo V L ηPrev b).IsFOWithMatchPlus := by
  cases b with
  | none => exact isFOWithMatchPlus_not (isFOWithMatchPlus_pivotFormula _ _ _ _ _)
  | some f =>
    refine isFOWithMatchPlus_and (isFOWithMatchPlus_pivotFormula _ _ _ _ _)
      (isFOWithMatchPlus_or
        (isFOWithMatchPlus_and (isFOPlus_eqOfAdd _ _).isFOWithMatchPlus
          (isFOWithMatchPlus_listOr ?_))
        (isFOWithMatchPlus_and (isFOPlus_ltOfAdd _ _).isFOWithMatchPlus
          (isFOWithMatchPlus_and (isFOPlus_leOfAdd _ _).isFOWithMatchPlus
            (isFOWithMatchPlus_and (isFOPlus_ltOfAdd _ _).isFOWithMatchPlus
              (isFOWithMatchPlus_and (isFOPlus_leOfAdd _ _).isFOWithMatchPlus
                (isFOWithMatchPlus_and (isFOPlus_leOfAdd _ _).isFOWithMatchPlus
                  (isFOWithMatchPlus_and trivial
                    (isFOWithMatchPlus_and (isFOPlus_leOfAdd _ _).isFOWithMatchPlus
                      (isFOWithMatchPlus_and (isFOPlus_leOfAdd _ _).isFOWithMatchPlus
                        (isFOWithMatchPlus_and trivial
                          (isFOWithMatchPlus_and (isFOPlus_ltOfAdd _ _).isFOWithMatchPlus
                            (isFOWithMatchPlus_and
                              (isFOWithMatchPlus_all
                                ⟨isFOWithMatchPlus_and (isFOPlus_ltOfAdd _ _).isFOWithMatchPlus
                                    (isFOPlus_ltOfAdd _ _).isFOWithMatchPlus,
                                 isFOWithMatchPlus_not (isFOWithMatchPlus_pivotFormula _ _ _ _ _)⟩)
                              (isFOWithMatchPlus_listOr ?_)))))))))))))
    · intro φ hφ
      obtain ⟨a, _, hφ⟩ := List.mem_flatMap.mp hφ
      obtain ⟨c, _, hc⟩ := List.mem_filterMap.mp hφ
      split_ifs at hc
      injection hc with h; subst h; exact isFOWithMatchPlus_and trivial trivial
    · intro φ hφ
      obtain ⟨rL, _, hφ⟩ := List.mem_flatMap.mp hφ
      obtain ⟨rR, _, hφ⟩ := List.mem_flatMap.mp hφ
      obtain ⟨a, _, hφ⟩ := List.mem_flatMap.mp hφ
      obtain ⟨c, _, hc⟩ := List.mem_filterMap.mp hφ
      split_ifs at hc
      injection hc with h; subst h
      exact isFOWithMatchPlus_and trivial (isFOWithMatchPlus_and trivial
        (isFOWithMatchPlus_and (isFOWithMatchPlus_openEvalFormula V L hη rL _ _)
          (isFOWithMatchPlus_openEvalFormula V L hη rR _ _)))

private theorem snoc5_0 {β : Type*} (a b c d e : β) :
    Fin.snoc (α := fun _ => β) ![a, b, c, d] e 0 = a := rfl
private theorem snoc5_1 {β : Type*} (a b c d e : β) :
    Fin.snoc (α := fun _ => β) ![a, b, c, d] e 1 = b := rfl
private theorem snoc5_2 {β : Type*} (a b c d e : β) :
    Fin.snoc (α := fun _ => β) ![a, b, c, d] e 2 = c := rfl
private theorem snoc5_3 {β : Type*} (a b c d e : β) :
    Fin.snoc (α := fun _ => β) ![a, b, c, d] e 3 = d := rfl
private theorem snoc5_4 {β : Type*} (a b c d e : β) :
    Fin.snoc (α := fun _ => β) ![a, b, c, d] e 4 = e := rfl

private theorem snoc8_0 {β : Type*} (a b c d e f g h : β) :
    Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β)
      (Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β) ![a, b, c, d] e) f) g) h 0 = a := rfl
private theorem snoc8_1 {β : Type*} (a b c d e f g h : β) :
    Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β)
      (Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β) ![a, b, c, d] e) f) g) h 1 = b := rfl
private theorem snoc8_2 {β : Type*} (a b c d e f g h : β) :
    Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β)
      (Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β) ![a, b, c, d] e) f) g) h 2 = c := rfl
private theorem snoc8_3 {β : Type*} (a b c d e f g h : β) :
    Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β)
      (Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β) ![a, b, c, d] e) f) g) h 3 = d := rfl
private theorem snoc8_4 {β : Type*} (a b c d e f g h : β) :
    Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β)
      (Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β) ![a, b, c, d] e) f) g) h 4 = e := rfl
private theorem snoc8_5 {β : Type*} (a b c d e f g h : β) :
    Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β)
      (Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β) ![a, b, c, d] e) f) g) h 5 = f := rfl
private theorem snoc8_6 {β : Type*} (a b c d e f g h : β) :
    Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β)
      (Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β) ![a, b, c, d] e) f) g) h 6 = g := rfl
private theorem snoc8_7 {β : Type*} (a b c d e f g h : β) :
    Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β)
      (Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β) ![a, b, c, d] e) f) g) h 7 = h := rfl

private theorem snoc9_0 {β : Type*} (a b c d e f g h i : β) :
    Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β)
      (Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β) ![a, b, c, d] e) f) g) h) i 0 = a :=
  rfl
private theorem snoc9_1 {β : Type*} (a b c d e f g h i : β) :
    Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β)
      (Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β) ![a, b, c, d] e) f) g) h) i 1 = b :=
  rfl
private theorem snoc9_2 {β : Type*} (a b c d e f g h i : β) :
    Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β)
      (Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β) ![a, b, c, d] e) f) g) h) i 2 = c :=
  rfl
private theorem snoc9_3 {β : Type*} (a b c d e f g h i : β) :
    Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β)
      (Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β) ![a, b, c, d] e) f) g) h) i 3 = d :=
  rfl
private theorem snoc9_4 {β : Type*} (a b c d e f g h i : β) :
    Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β)
      (Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β) ![a, b, c, d] e) f) g) h) i 4 = e :=
  rfl
private theorem snoc9_5 {β : Type*} (a b c d e f g h i : β) :
    Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β)
      (Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β) ![a, b, c, d] e) f) g) h) i 5 = f :=
  rfl
private theorem snoc9_8 {β : Type*} (a b c d e f g h i : β) :
    Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β)
      (Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β) ![a, b, c, d] e) f) g) h) i 8 = i :=
  rfl

/-- `FO_{Σ, match}[+]` vertical evaluation formula $\chi_{d, e}(x, x', y', y)$
(`longversion.tex:5405`), parameterized by `ηPrev` (for hills of depth `< d`) and the `FO[+]`
vertical evaluation sentence `vForm e` for `evalVertLang V L e`. -/
noncomputable def chiFormula [Fintype (SyntacticR V L)] [DecidableEq (SyntacticR V L)]
    [Fintype (syntacticExtAlgebra V L).O] [DecidableEq (syntacticExtAlgebra V L).O]
    (vForm : (syntacticExtAlgebra V L).O → WordFOFormula (EvalVertAlpha V L) 0)
    (ηPrev : SyntacticR V L → WordFOFormula α 2) (e : (syntacticExtAlgebra V L).O) :
    WordFOFormula α 4 := by
  classical
  let τ := tauTwo V L ηPrev
  exact and (ctxWMFormula V 0 1 2 3)
    (and (all <| .imp (pivotFormula 0 1 2 3 4)
        (listOr ((Finset.univ.toList.filterMap fun f : EvalVertAlpha V L =>
          match f with | none => none | some _ => some (τ f)))))
      (relativizeInterval (lo := 0) (hi := 1) τ (vForm e)))

theorem isFOWithMatchPlus_chiFormula [Fintype (SyntacticR V L)] [DecidableEq (SyntacticR V L)]
    [Fintype (syntacticExtAlgebra V L).O] [DecidableEq (syntacticExtAlgebra V L).O]
    {vForm : (syntacticExtAlgebra V L).O → WordFOFormula (EvalVertAlpha V L) 0}
    (hv : ∀ e, (vForm e).IsFOPlus)
    {ηPrev : SyntacticR V L → WordFOFormula α 2} (hη : ∀ r, (ηPrev r).IsFOWithMatchPlus)
    (e : (syntacticExtAlgebra V L).O) :
    (chiFormula V L vForm ηPrev e).IsFOWithMatchPlus := by
  classical
  refine isFOWithMatchPlus_and (isFOWithMatchPlus_ctxWMFormula V _ _ _ _)
    (isFOWithMatchPlus_and (isFOWithMatchPlus_all ⟨isFOWithMatchPlus_pivotFormula _ _ _ _ _,
        isFOWithMatchPlus_listOr ?_⟩)
      (isFOWithMatchPlus_relativizeInterval _ _ (isFOWithMatchPlus_tauTwo V L hη) (hv e)))
  intro φ hφ
  obtain ⟨f, _, hf⟩ := List.mem_filterMap.mp hφ
  cases f with
  | none => cases hf
  | some s => injection hf with h; subst h; exact isFOWithMatchPlus_tauTwo V L hη (some s)

/-- Soundness of `tauTwo`: realizing `tauTwo V L ηPrev f` on a position `z ∈ [x, x']` yields
`pivotEvalWord = f` and bounds the nesting depth of the hills immediately preceding `z`. -/
private theorem tauTwo_sound [Fintype (SyntacticR V L)] [DecidableEq (SyntacticR V L)]
    [DecidableEq (syntacticExtAlgebra V L).O]
    {ηPrev : SyntacticR V L → WordFOFormula α 2}
    {w : List α} {M : Fin w.length → Fin w.length → Prop}
    (hM_sub : ∀ p q, M p q → matchingRel V w p q) {d : ℕ}
    (hη_spec : ∀ (a b : Fin w.length) (r : SyntacticR V L),
      ((ηPrev r).Realize (fun k : Fin w.length => w[k]) M ![a, b] →
        ∃ (_ : a.val ≤ b.val) (hwm : WellMatched V ((w.drop a.val).take (b.val - a.val + 1))),
          nestingDepth ⟨(w.drop a.val).take (b.val - a.val + 1), hwm⟩ ≤ d ∧
          (syntacticHom V L).toFunR ⟨(w.drop a.val).take (b.val - a.val + 1), hwm⟩ = r) ∧
      (M = matchingRel V w → a.val ≤ b.val →
        ∀ (hwm : WellMatched V ((w.drop a.val).take (b.val - a.val + 1))),
        nestingDepth ⟨(w.drop a.val).take (b.val - a.val + 1), hwm⟩ ≤ d →
        (syntacticHom V L).toFunR ⟨(w.drop a.val).take (b.val - a.val + 1), hwm⟩ = r →
        (ηPrev r).Realize (fun k : Fin w.length => w[k]) M ![a, b]))
    {x x' y' y : Fin w.length}
    (hxx' : x.val ≤ x'.val) (hx'y' : x'.val < y'.val) (hy'y : y'.val ≤ y.val)
    (hmxy : matchingRel V w x y) (hmx'y' : matchingRel V w x' y')
    (hMeq : ∀ p q : Fin w.length,
      ((x.val ≤ p.val ∧ p.val ≤ x'.val) ∨ (y'.val ≤ p.val ∧ p.val ≤ y.val)) →
      ((x.val ≤ q.val ∧ q.val ≤ x'.val) ∨ (y'.val ≤ q.val ∧ q.val ≤ y.val)) →
      (M p q ↔ matchingRel V w p q))
    (z : Fin w.length) (hz1 : x.val ≤ z.val) (hz2 : z.val ≤ x'.val)
    (f : EvalVertAlpha V L)
    (htf : (tauTwo V L ηPrev f).Realize (fun k : Fin w.length => w[k]) M
      (Fin.snoc ![x, x', y', y] z)) :
    pivotEvalWord V L w x x' y' y ⟨z.val - x.val, by omega⟩ = f ∧
    (∀ p q z' : Fin w.length,
      x.val ≤ p.val → p.val < z.val → y'.val ≤ z'.val → z'.val < q.val → q.val ≤ y.val →
      matchingRel V w p q → matchingRel V w z z' →
      (∀ u : Fin w.length, p.val < u.val → u.val < z.val → ¬ IsPivotIn V w x x' y' y u) →
      ∀ (hwmL : WellMatched V ((w.drop (p.val + 1)).take (z.val - p.val - 1)))
        (hwmR : WellMatched V ((w.drop (z'.val + 1)).take (q.val - z'.val - 1))),
      nestingDepth ⟨(w.drop (p.val + 1)).take (z.val - p.val - 1), hwmL⟩ ≤ d ∧
      nestingDepth ⟨(w.drop (z'.val + 1)).take (q.val - z'.val - 1), hwmR⟩ ≤ d) := by
  let wf : Fin w.length → α := fun k => w[k]
  change (tauTwo V L ηPrev f).Realize wf M (Fin.snoc ![x, x', y', y] z) at htf
  have hpiv_eq : ∀ u : Fin w.length,
      (pivotFormula 0 1 2 3 4).Realize wf M (Fin.snoc ![x, x', y', y] u) ↔
        IsPivotIn V w x x' y' y u := by
    intro u
    rw [realize_pivotFormula]
    simp only [snoc5_0, snoc5_1, snoc5_2, snoc5_3, snoc5_4, isPivotIn_iff]
    constructor
    · rintro ⟨h1, h2, u', h3, h4, hM⟩; exact ⟨h1, h2, u', h3, h4, hM_sub u u' hM⟩
    · rintro ⟨h1, h2, u', h3, h4, hm⟩
      exact ⟨h1, h2, u', h3, h4, (hMeq u u' (.inl ⟨h1, h2⟩) (.inr ⟨h3, h4⟩)).mpr hm⟩
  cases f with
  | none =>
    have hnp : ¬ IsPivotIn V w x x' y' y z := by
      rw [← hpiv_eq z]; simp only [tauTwo, realize_not] at htf; exact htf
    refine ⟨?_, fun p q z' _ _ hz'1 hz'q hq2 _ hmzz' =>
      False.elim (hnp ⟨hz1, hz2, z', hz'1, by omega, hmzz'⟩)⟩
    rw [pivotEvalWord_eq V L w x x' y' y _ z (by dsimp only; omega)]
    simp only [hnp, ↓reduceDIte]
  | some s =>
    simp only [tauTwo, realize_and, realize_or, hpiv_eq z] at htf
    obtain ⟨hpiv, hcases⟩ := htf
    rcases hcases with ⟨hzx, hbase_f⟩ | ⟨hxz, hstep_f⟩
    · have hzx' : z = x := by
        simpa only [realize_eqOfAdd, snoc5_0, snoc5_4] using hzx
      subst hzx'
      simp only [realize_listOr, List.mem_flatMap, List.mem_filterMap, Finset.mem_toList,
        Finset.mem_univ, true_and] at hbase_f
      obtain ⟨_, ⟨a, c, hc_opt⟩, hlet⟩ := hbase_f
      split_ifs at hc_opt with ha hc heq_f
      injection hc_opt with hform; subst hform
      simp only [realize_and, Realize, snoc5_0, snoc5_3] at hlet
      obtain ⟨hwa, hwc⟩ := hlet
      refine ⟨?_, fun p _ _ hp1 hpz => by omega⟩
      rw [pivotEvalWord_eq V L w z x' y' y _ z (by dsimp only; omega)]
      simp only [hpiv, ↓reduceDIte, ↓reduceIte]
      have hz'_y : Classical.choose hpiv.2.2 = y :=
        matchingRel_unique_right (Classical.choose_spec hpiv.2.2).2.2 hmxy
      refine congrArg some (Subtype.ext ?_)
      rw [← heq_f]
      apply congrArg (syntacticHom V L).toFunO
      apply Context.ext
      · simp only [Context.ofCallRet_left
        ]; exact congrArg (fun u => [u]) hwa
      · simp only [Context.ofCallRet_right,
        hz'_y]; exact congrArg (fun u => [u]) hwc
    · simp only [realize_ltOfAdd, Realize, realize_and, realize_leOfAdd, realize_all,
        realize_not, snoc5_0, snoc5_4, snoc8_0, snoc8_2, snoc8_3, snoc8_4, snoc8_5,
        snoc8_6, snoc8_7, snoc9_4, snoc9_5, snoc9_8] at hxz hstep_f
      obtain ⟨p, q, z', hp1, hpz, hq1, hq2, hMpq, hz'1, hz'2, hMzz', hz'q, hno_u, hbig⟩ :=
        hstep_f
      have hmpq := hM_sub p q hMpq
      have hmzz' := hM_sub z z' hMzz'
      have hconsec : ∀ u : Fin w.length, p.val < u.val → u.val < z.val →
          ¬ IsPivotIn V w x x' y' y u := by
        intro u hpu huz hpiv_u
        apply hno_u u ⟨hpu, huz⟩
        have h1 := (hpiv_eq u).mpr hpiv_u
        rw [realize_pivotFormula] at h1 ⊢
        simp only [snoc5_0, snoc5_1, snoc5_2, snoc5_3, snoc5_4] at h1
        simp only [snoc9_0, snoc9_1, snoc9_2, snoc9_3, snoc9_8]
        exact h1
      obtain ⟨_, hwmL, hwmR⟩ := consecutive_pivots_hills_wellMatched hxx' hx'y' hy'y hmxy
        hmx'y' hp1 hpz hz2 hmpq hmzz' hq1 hq2 hz'1 hz'2 hconsec
      rw [realize_listOr] at hbig
      obtain ⟨φ, hφ_mem, hφ_real⟩ := hbig
      simp only [List.mem_flatMap, List.mem_filterMap, Finset.mem_toList, Finset.mem_univ,
        true_and] at hφ_mem
      obtain ⟨rL, rR, a, c, hopt⟩ := hφ_mem
      split_ifs at hopt with ha hc heq_f
      injection hopt with hform; subst hform
      simp only [realize_and, Realize, realize_openEvalFormula, snoc8_4, snoc8_5, snoc8_6,
        snoc8_7] at hφ_real
      obtain ⟨hwa, hwc, hL_ev, hR_ev⟩ := hφ_real
      have hL_spec : nestingDepth ⟨(w.drop (p.val + 1)).take (z.val - p.val - 1), hwmL⟩ ≤ d ∧
          (syntacticHom V L).toFunR
            ⟨(w.drop (p.val + 1)).take (z.val - p.val - 1), hwmL⟩ = rL := by
        rcases hL_ev with ⟨rfl, hadj⟩ | ⟨a', b', ha', hb', hle', hη'⟩
        · have hnil : (w.drop (p.val + 1)).take (z.val - p.val - 1) = [] := by
            rw [show z.val - p.val - 1 = 0 by omega, List.take_zero]
          have h1 : (⟨_, hwmL⟩ : WellMatchedWord V) = 1 := WellMatchedWord.ext hnil
          rw [h1, nestingDepth_one, map_one]; exact ⟨Nat.zero_le d, rfl⟩
        · obtain ⟨_, hwm', hnd', hev'⟩ := (hη_spec a' b' rL).1 hη'
          have heq_sl : (w.drop (p.val + 1)).take (z.val - p.val - 1) =
              (w.drop a'.val).take (b'.val - a'.val + 1) := by
            rw [ha']; congr 1; omega
          have h1 : (⟨_, hwmL⟩ : WellMatchedWord V) = ⟨_, hwm'⟩ :=
            WellMatchedWord.ext heq_sl
          rw [h1]; exact ⟨hnd', hev'⟩
      have hR_spec : nestingDepth ⟨(w.drop (z'.val + 1)).take (q.val - z'.val - 1), hwmR⟩ ≤ d ∧
          (syntacticHom V L).toFunR
            ⟨(w.drop (z'.val + 1)).take (q.val - z'.val - 1), hwmR⟩ = rR := by
        rcases hR_ev with ⟨rfl, hadj⟩ | ⟨a', b', ha', hb', hle', hη'⟩
        · have hnil : (w.drop (z'.val + 1)).take (q.val - z'.val - 1) = [] := by
            rw [show q.val - z'.val - 1 = 0 by omega, List.take_zero]
          have h1 : (⟨_, hwmR⟩ : WellMatchedWord V) = 1 := WellMatchedWord.ext hnil
          rw [h1, nestingDepth_one, map_one]; exact ⟨Nat.zero_le d, rfl⟩
        · obtain ⟨_, hwm', hnd', hev'⟩ := (hη_spec a' b' rR).1 hη'
          have heq_sl : (w.drop (z'.val + 1)).take (q.val - z'.val - 1) =
              (w.drop a'.val).take (b'.val - a'.val + 1) := by
            rw [ha']; congr 1; omega
          have h1 : (⟨_, hwmR⟩ : WellMatchedWord V) = ⟨_, hwm'⟩ :=
            WellMatchedWord.ext heq_sl
          rw [h1]; exact ⟨hnd', hev'⟩
      have hz'_eq : Classical.choose hpiv.2.2 = z' :=
        matchingRel_unique_right (Classical.choose_spec hpiv.2.2).2.2 hmzz'
      have hprev_ex : ∃ p₁ q₁ : Fin w.length, x.val ≤ p₁.val ∧ p₁.val < z.val ∧
          y'.val ≤ q₁.val ∧ q₁.val ≤ y.val ∧ matchingRel V w p₁ q₁ ∧
          (∀ u : Fin w.length, p₁.val < u.val → u.val < z.val →
            ¬ IsPivotIn V w x x' y' y u) ∧
          WellMatched V ((w.drop (p₁.val + 1)).take (z.val - p₁.val - 1)) ∧
          WellMatched V ((w.drop ((Classical.choose hpiv.2.2).val + 1)).take
            (q₁.val - (Classical.choose hpiv.2.2).val - 1)) :=
        ⟨p, q, hp1, hpz, hq1, hq2, hmpq, hconsec, hwmL, by rw [hz'_eq]; exact hwmR⟩
      have hp_uniq : ∀ p₁ q₁ : Fin w.length, x.val ≤ p₁.val → p₁.val < z.val →
          y'.val ≤ q₁.val → q₁.val ≤ y.val → matchingRel V w p₁ q₁ →
          (∀ u : Fin w.length, p₁.val < u.val → u.val < z.val →
            ¬ IsPivotIn V w x x' y' y u) → p₁ = p ∧ q₁ = q := by
        intro p₁ q₁ hp₁1 hp₁z hq₁1 hq₁2 hm₁ hc₁
        have hp_eq : p₁ = p := by
          by_contra hne
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt' | hgt'
          · exact hc₁ p hlt' hpz ⟨hp1, by omega, q, hq1, hq2, hmpq⟩
          · exact hconsec p₁ hgt' hp₁z ⟨hp₁1, by omega, q₁, hq₁1, hq₁2, hm₁⟩
        subst hp_eq
        exact ⟨rfl, matchingRel_unique_right hm₁ hmpq⟩
      refine ⟨?_, fun p₁ q₁ z₁' hp₁1 hp₁z hz₁'1 hz₁'q hq₁2 hm₁ hmz₁ hc₁ hL₁ hR₁ => ?_⟩
      · rw [pivotEvalWord_eq V L w x x' y' y _ z (by dsimp only; omega)]
        have hzne : z ≠ x := fun h => by rw [h] at hxz; exact lt_irrefl _ hxz
        simp only [hpiv, ↓reduceDIte, hzne, ↓reduceIte]
        split_ifs with hprev_g
        swap
        · exact absurd hprev_ex hprev_g
        have hs := Classical.choose_spec (Classical.choose_spec hprev_g)
        obtain ⟨hpeq, hqeq⟩ := hp_uniq _ _ hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1
          hs.2.2.2.2.1 hs.2.2.2.2.2.1
        refine congrArg some (Subtype.ext ?_)
        have hrhs : s.val = (syntacticHom V L).toFunO
            (Context.ofPair ⟨(w.drop (p.val + 1)).take (z.val - p.val - 1), hwmL⟩
              ⟨(w.drop (z'.val + 1)).take (q.val - z'.val - 1), hwmR⟩ *
              Context.ofCallRet ha hc) := by
          rw [← heq_f, ← hL_spec.2, ← hR_spec.2, ← (syntacticHom V L).map_leftMul,
            ← (syntacticHom V L).map_rightMul, ← map_mul, ← map_mul, ← Context.ofPair_eq_mul]
        rw [hrhs]
        apply congrArg (syntacticHom V L).toFunO
        have hpeq_v : (Classical.choose hprev_g).val = p.val := congrArg Fin.val hpeq
        have hqeq_v : (Classical.choose (Classical.choose_spec hprev_g)).val = q.val :=
          congrArg Fin.val hqeq
        have hz'_v : (Classical.choose hpiv.2.2).val = z'.val := congrArg Fin.val hz'_eq
        have hret_eq : [w[Classical.choose hpiv.2.2]] = [c] :=
          (congrArg (fun u : Fin w.length => [w[u]]) hz'_eq).trans (congrArg (fun u => [u]) hwc)
        apply Context.ext
        · simp only [Context.mul_left,
          hpeq_v]
          exact congrArg (_ ++ ·) (congrArg (fun u => [u]) hwa)
        · simp only [Context.mul_right, Context.ofPair_right,
          Context.ofCallRet_right]
          rw [hqeq_v, hz'_v, hret_eq]
      · obtain ⟨rfl, rfl⟩ := hp_uniq p₁ q₁ hp₁1 hp₁z (by omega) hq₁2 hm₁ hc₁
        have hz1_eq : z₁' = z' := matchingRel_unique_right hmz₁ hmzz'
        subst hz1_eq
        exact ⟨hL_spec.1, hR_spec.1⟩

/-- Completeness of `tauTwo` on exact matching: every pivot `z ∈ [x, x']` whose preceding hills
have nesting depth `≤ d` realizes `tauTwo V L ηPrev (some f)` for some `f`. -/
private theorem tauTwo_complete [Fintype (SyntacticR V L)] [DecidableEq (SyntacticR V L)]
    [DecidableEq (syntacticExtAlgebra V L).O]
    {ηPrev : SyntacticR V L → WordFOFormula α 2}
    {w : List α} {d : ℕ}
    (hη_comp : ∀ (a b : Fin w.length) (r : SyntacticR V L), a.val ≤ b.val →
      ∀ (hwm : WellMatched V ((w.drop a.val).take (b.val - a.val + 1))),
      nestingDepth ⟨(w.drop a.val).take (b.val - a.val + 1), hwm⟩ ≤ d →
      (syntacticHom V L).toFunR ⟨(w.drop a.val).take (b.val - a.val + 1), hwm⟩ = r →
      (ηPrev r).Realize (fun k : Fin w.length => w[k]) (matchingRel V w) ![a, b])
    {x x' y' y : Fin w.length}
    (hxx' : x.val ≤ x'.val) (hx'y' : x'.val < y'.val) (hy'y : y'.val ≤ y.val)
    (hmxy : matchingRel V w x y) (hmx'y' : matchingRel V w x' y')
    (hhills : ∀ p q z z' : Fin w.length,
      x.val ≤ p.val → p.val < z.val → z.val ≤ x'.val →
      y'.val ≤ z'.val → z'.val < q.val → q.val ≤ y.val →
      matchingRel V w p q → matchingRel V w z z' →
      (∀ u : Fin w.length, p.val < u.val → u.val < z.val → ¬ IsPivotIn V w x x' y' y u) →
      ∀ (hwmL : WellMatched V ((w.drop (p.val + 1)).take (z.val - p.val - 1)))
        (hwmR : WellMatched V ((w.drop (z'.val + 1)).take (q.val - z'.val - 1))),
      nestingDepth ⟨(w.drop (p.val + 1)).take (z.val - p.val - 1), hwmL⟩ ≤ d ∧
      nestingDepth ⟨(w.drop (z'.val + 1)).take (q.val - z'.val - 1), hwmR⟩ ≤ d)
    (z : Fin w.length) (hpiv : IsPivotIn V w x x' y' y z) :
    ∃ f : { e : (syntacticExtAlgebra V L).O //
        ∃ c : Context V, 0 < c.delta ∧ (syntacticHom V L).toFunO c = e },
      (tauTwo V L ηPrev (some f)).Realize (fun k : Fin w.length => w[k]) (matchingRel V w)
        (Fin.snoc ![x, x', y', y] z) := by
  obtain ⟨hz1, hz2, z', hz'1, hz'2, hmzz'⟩ := hpiv
  by_cases hzx : z = x
  · subst hzx
    have hz'y : z' = y := matchingRel_unique_right hmzz' hmxy
    subst z'
    let c := Context.ofCallRet hmxy.2.1 hmxy.2.2.1
    have hcd : 0 < c.delta := by
      rw [Context.delta_eq]; simp only [c, Context.ofCallRet_left]
      rw [heightDelta_singleton, V.letterDelta_call hmxy.2.1]; omega
    refine ⟨⟨(syntacticHom V L).toFunO c, c, hcd, rfl⟩, ?_⟩
    simp only [tauTwo, realize_and, realize_or, realize_pivotFormula, realize_eqOfAdd,
      snoc5_0, snoc5_1, snoc5_2, snoc5_3, snoc5_4]
    refine ⟨⟨le_rfl, hxx', y, hy'y, le_rfl, hmxy⟩, .inl ⟨trivial, ?_⟩⟩
    rw [realize_listOr]
    refine ⟨and (.letter w[z] 0) (.letter w[y] 3), ?_, by simp [Realize]⟩
    simp only [List.mem_flatMap, List.mem_filterMap, Finset.mem_toList, Finset.mem_univ,
      true_and]
    refine ⟨w[z], w[y], ?_⟩
    simp only [hmxy.2.1, hmxy.2.2.1, ↓reduceDIte, c, ↓reduceIte]
  · classical
    let S : Finset ℕ := (Finset.Ico x.val z.val).filter fun k =>
      ∃ hk : k < w.length, IsPivotIn V w x x' y' y ⟨k, hk⟩
    have hxS : x.val ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨le_rfl, by have := Fin.val_ne_of_ne hzx; omega⟩,
        x.isLt, ⟨le_rfl, hxx', y, hy'y, le_rfl, hmxy⟩⟩
    let pVal := S.max' ⟨x.val, hxS⟩
    have hpS : pVal ∈ S := Finset.max'_mem S ⟨x.val, hxS⟩
    have hp_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hpS).1
    obtain ⟨hp_lt, hp_piv⟩ := (Finset.mem_filter.mp hpS).2
    let p : Fin w.length := ⟨pVal, hp_lt⟩
    have hp_ge_x : x.val ≤ p.val := hp_ico.1
    have hp_lt_z : p.val < z.val := hp_ico.2
    obtain ⟨q, hq1, hq2, hmpq⟩ := hp_piv.2.2
    have hcons : ∀ u : Fin w.length, p.val < u.val → u.val < z.val →
        ¬ IsPivotIn V w x x' y' y u := by
      intro u hpu huz hpiv_u
      have hpu' : pVal < u.val := hpu
      have huS : u.val ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨by omega, huz⟩, u.isLt, hpiv_u⟩
      have := Finset.le_max' S u.val huS; omega
    obtain ⟨hz'q, hwmL, hwmR⟩ := consecutive_pivots_hills_wellMatched hxx' hx'y' hy'y hmxy
      hmx'y' hp_ge_x hp_lt_z hz2 hmpq hmzz' hq1 hq2 hz'1 hz'2 hcons
    obtain ⟨hndL, hndR⟩ := hhills p q z z' hp_ge_x hp_lt_z hz2 hz'1 hz'q hq2 hmpq hmzz'
      hcons hwmL hwmR
    let wL : WellMatchedWord V := ⟨(w.drop (p.val + 1)).take (z.val - p.val - 1), hwmL⟩
    let wR : WellMatchedWord V := ⟨(w.drop (z'.val + 1)).take (q.val - z'.val - 1), hwmR⟩
    let c := Context.ofPair wL wR * Context.ofCallRet hmzz'.2.1 hmzz'.2.2.1
    have hcd : 0 < c.delta := by
      rw [Context.delta_mul, Context.delta_eq, Context.delta_eq]
      simp only [Context.ofPair_left, Context.ofCallRet_left
        ]
      rw [wL.prop.heightDelta_eq_zero, heightDelta_singleton, V.letterDelta_call hmzz'.2.1]
      omega
    refine ⟨⟨(syntacticHom V L).toFunO c, c, hcd, rfl⟩, ?_⟩
    simp only [tauTwo, realize_and, realize_or, realize_pivotFormula, realize_ltOfAdd,
      Realize, realize_leOfAdd, realize_all, realize_not, snoc5_0, snoc5_1, snoc5_2, snoc5_3,
      snoc5_4, snoc8_0, snoc8_2, snoc8_3, snoc8_4, snoc8_5, snoc8_6, snoc8_7,
      snoc9_0, snoc9_1, snoc9_2, snoc9_3, snoc9_4, snoc9_5, snoc9_8]
    refine ⟨⟨hz1, hz2, z', hz'1, hz'2, hmzz'⟩, .inr ⟨by have := Fin.val_ne_of_ne hzx; omega,
      p, q, z', hp_ge_x, hp_lt_z, hq1, hq2, hmpq, hz'1, hz'2, hmzz', hz'q,
      fun u ⟨hpu, huz⟩ hu_piv => hcons u hpu huz hu_piv, ?_⟩⟩
    rw [realize_listOr]
    let rL := (syntacticHom V L).toFunR wL
    let rR := (syntacticHom V L).toFunR wR
    have hmul_c : (syntacticExtAlgebra V L).leftMulElem rL *
        (syntacticExtAlgebra V L).rightMulElem rR *
        (syntacticHom V L).toFunO (Context.ofCallRet hmzz'.2.1 hmzz'.2.2.1) =
        (syntacticHom V L).toFunO c := by
      rw [← (syntacticHom V L).map_leftMul, ← (syntacticHom V L).map_rightMul,
        ← map_mul, ← map_mul, ← Context.ofPair_eq_mul]
    refine ⟨and (.letter w[z] 4) (and (.letter w[z'] 7)
      (and (openEvalFormula V L ηPrev rL 5 4) (openEvalFormula V L ηPrev rR 7 6))), ?_, ?_⟩
    · simp only [List.mem_flatMap, List.mem_filterMap, Finset.mem_toList, Finset.mem_univ,
        true_and]
      refine ⟨rL, rR, w[z], w[z'], ?_⟩
      simp only [hmzz'.2.1, hmzz'.2.2.1, ↓reduceDIte, hmul_c, ↓reduceIte]
    · simp only [realize_and, Realize, realize_openEvalFormula, snoc8_4, snoc8_5, snoc8_6,
        snoc8_7]
      refine ⟨trivial, trivial, ?_, ?_⟩
      · by_cases hadj : z.val = p.val + 1
        · left
          have hnil : wL = 1 := WellMatchedWord.ext (by
            simp only [wL, show z.val - p.val - 1 = 0 by omega, List.take_zero]; rfl)
          exact ⟨by dsimp only [rL]; rw [hnil, map_one], hadj⟩
        · right
          let a' : Fin w.length := ⟨p.val + 1, by omega⟩
          let b' : Fin w.length := ⟨z.val - 1, by omega⟩
          have heq : (w.drop a'.val).take (b'.val - a'.val + 1) = wL.val := by
            dsimp only [a', b', wL]; congr 1; omega
          have hwm' : WellMatched V ((w.drop a'.val).take (b'.val - a'.val + 1)) :=
            heq ▸ wL.prop
          have hEqW : (⟨_, hwm'⟩ : WellMatchedWord V) = wL := WellMatchedWord.ext heq
          exact ⟨a', b', rfl, by dsimp only [b']; omega, by dsimp only [a', b']; omega,
            hη_comp a' b' rL (by dsimp only [a', b']; omega) hwm'
              (by rw [hEqW]; exact hndL) (by rw [hEqW])⟩
      · by_cases hadj : q.val = z'.val + 1
        · left
          have hnil : wR = 1 := WellMatchedWord.ext (by
            simp only [wR, show q.val - z'.val - 1 = 0 by omega, List.take_zero]; rfl)
          exact ⟨by dsimp only [rR]; rw [hnil, map_one], hadj⟩
        · right
          let a' : Fin w.length := ⟨z'.val + 1, by omega⟩
          let b' : Fin w.length := ⟨q.val - 1, by omega⟩
          have heq : (w.drop a'.val).take (b'.val - a'.val + 1) = wR.val := by
            dsimp only [a', b', wR]; congr 1; omega
          have hwm' : WellMatched V ((w.drop a'.val).take (b'.val - a'.val + 1)) :=
            heq ▸ wR.prop
          have hEqW : (⟨_, hwm'⟩ : WellMatchedWord V) = wR := WellMatchedWord.ext heq
          exact ⟨a', b', rfl, by dsimp only [b']; omega, by dsimp only [a', b']; omega,
            hη_comp a' b' rR (by dsimp only [a', b']; omega) hwm'
              (by rw [hEqW]; exact hndR) (by rw [hEqW])⟩

omit [Fintype α] in
private theorem realize_imp {ℓ m : ℕ} {w : Fin ℓ → α} {M : Fin ℓ → Fin ℓ → Prop}
    {φ ψ : WordFOFormula α m} {v : Fin m → Fin ℓ} :
    (WordFOFormula.imp φ ψ).Realize w M v ↔ (φ.Realize w M v → ψ.Realize w M v) :=
  Iff.rfl

/-- Soundness and completeness of `chiFormula` given any 2-variable evaluation family `ηPrev`
that is sound under `M ≤ matchingRel V w` and complete at nesting depth `≤ d` when
`M = matchingRel V w`. -/
theorem realize_chiFormula [Fintype (SyntacticR V L)] [DecidableEq (SyntacticR V L)]
    [Fintype (syntacticExtAlgebra V L).O] [DecidableEq (syntacticExtAlgebra V L).O]
    {vForm : (syntacticExtAlgebra V L).O → WordFOFormula (EvalVertAlpha V L) 0}
    {e : (syntacticExtAlgebra V L).O}
    (hv_fo : (vForm e).IsFOPlus)
    (hv_lang : (vForm e).language = evalVertLang V L e)
    {ηPrev : SyntacticR V L → WordFOFormula α 2}
    {w : List α} {M : Fin w.length → Fin w.length → Prop}
    (hM_sub : ∀ p q, M p q → matchingRel V w p q) {d : ℕ}
    (hη_spec : ∀ (a b : Fin w.length) (r : SyntacticR V L),
      ((ηPrev r).Realize (fun k : Fin w.length => w[k]) M ![a, b] →
        ∃ (_ : a.val ≤ b.val) (hwm : WellMatched V ((w.drop a.val).take (b.val - a.val + 1))),
          nestingDepth ⟨(w.drop a.val).take (b.val - a.val + 1), hwm⟩ ≤ d ∧
          (syntacticHom V L).toFunR ⟨(w.drop a.val).take (b.val - a.val + 1), hwm⟩ = r) ∧
      (M = matchingRel V w → a.val ≤ b.val →
        ∀ (hwm : WellMatched V ((w.drop a.val).take (b.val - a.val + 1))),
        nestingDepth ⟨(w.drop a.val).take (b.val - a.val + 1), hwm⟩ ≤ d →
        (syntacticHom V L).toFunR ⟨(w.drop a.val).take (b.val - a.val + 1), hwm⟩ = r →
        (ηPrev r).Realize (fun k : Fin w.length => w[k]) M ![a, b]))
    (x x' y' y : Fin w.length) :
    ((chiFormula V L vForm ηPrev e).Realize (fun k : Fin w.length => w[k]) M ![x, x', y', y] →
      ∃ (_ : x.val ≤ x'.val) (_ : x'.val < y'.val) (_ : y'.val ≤ y.val)
        (_ : matchingRel V w x y) (_ : matchingRel V w x' y')
        (hwm_ctx : WellMatched V ((w.drop x.val).take (x'.val - x.val + 1) ++
          (w.drop y'.val).take (y.val - y'.val + 1))),
        (syntacticHom V L).toFunO ⟨_, _, hwm_ctx⟩ = e ∧
        (∀ p q z z' : Fin w.length,
          x.val ≤ p.val → p.val < z.val → z.val ≤ x'.val →
          y'.val ≤ z'.val → z'.val < q.val → q.val ≤ y.val →
          matchingRel V w p q → matchingRel V w z z' →
          (∀ u : Fin w.length, p.val < u.val → u.val < z.val → ¬ IsPivotIn V w x x' y' y u) →
          ∀ (hwmL : WellMatched V ((w.drop (p.val + 1)).take (z.val - p.val - 1)))
            (hwmR : WellMatched V ((w.drop (z'.val + 1)).take (q.val - z'.val - 1))),
          nestingDepth ⟨(w.drop (p.val + 1)).take (z.val - p.val - 1), hwmL⟩ ≤ d ∧
          nestingDepth ⟨(w.drop (z'.val + 1)).take (q.val - z'.val - 1), hwmR⟩ ≤ d)) ∧
    (M = matchingRel V w →
      x.val ≤ x'.val → x'.val < y'.val → y'.val ≤ y.val →
      matchingRel V w x y → matchingRel V w x' y' →
      ∀ (hwm_ctx : WellMatched V ((w.drop x.val).take (x'.val - x.val + 1) ++
          (w.drop y'.val).take (y.val - y'.val + 1))),
        (syntacticHom V L).toFunO ⟨_, _, hwm_ctx⟩ = e →
        (∀ p q z z' : Fin w.length,
          x.val ≤ p.val → p.val < z.val → z.val ≤ x'.val →
          y'.val ≤ z'.val → z'.val < q.val → q.val ≤ y.val →
          matchingRel V w p q → matchingRel V w z z' →
          (∀ u : Fin w.length, p.val < u.val → u.val < z.val → ¬ IsPivotIn V w x x' y' y u) →
          ∀ (hwmL : WellMatched V ((w.drop (p.val + 1)).take (z.val - p.val - 1)))
            (hwmR : WellMatched V ((w.drop (z'.val + 1)).take (q.val - z'.val - 1))),
          nestingDepth ⟨(w.drop (p.val + 1)).take (z.val - p.val - 1), hwmL⟩ ≤ d ∧
          nestingDepth ⟨(w.drop (z'.val + 1)).take (q.val - z'.val - 1), hwmR⟩ ≤ d) →
        (chiFormula V L vForm ηPrev e).Realize
          (fun k : Fin w.length => w[k]) M ![x, x', y', y]) := by
  let wf : Fin w.length → α := fun k => w[k]
  constructor
  · intro hchi_r
    simp only [chiFormula, realize_and, realize_ctxWMFormula, realize_all, realize_imp,
      realize_listOr, List.mem_filterMap, Finset.mem_toList, Finset.mem_univ, true_and,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hchi_r
    obtain ⟨⟨hxx', hx'y', hy'y, hMxy, hMx'y', hcall_ctx⟩, hpiv_ok, hrel⟩ := hchi_r
    obtain ⟨hwm_ctx, _, hMeq⟩ := matchingRel_eq_on_ctx hM_sub hxx' hx'y' hy'y hMxy hMx'y'
      hcall_ctx
    have hmxy := hM_sub x y hMxy
    have hmx'y' := hM_sub x' y' hMx'y'
    have htau2_iff : ∀ (z : Fin w.length) (hz1 : x.val ≤ z.val) (hz2 : z.val ≤ x'.val)
        (f : EvalVertAlpha V L),
        (tauTwo V L ηPrev f).Realize wf M (Fin.snoc ![x, x', y', y] z) ↔
          pivotEvalWord V L w x x' y' y ⟨z.val - x.val, by omega⟩ = f := by
      intro z hz1 hz2 f
      refine ⟨fun h => (tauTwo_sound V L hM_sub hη_spec hxx' hx'y' hy'y hmxy hmx'y' hMeq
          z hz1 hz2 f h).1, fun h => ?_⟩
      by_cases hpiv : IsPivotIn V w x x' y' y z
      · have hpiv_r : (pivotFormula 0 1 2 3 4).Realize wf M (Fin.snoc ![x, x', y', y] z) := by
          rw [realize_pivotFormula]
          simp only [snoc5_0, snoc5_1, snoc5_2, snoc5_3, snoc5_4]
          obtain ⟨_, _, z', h1, h2, hmz⟩ := hpiv
          exact ⟨hz1, hz2, z', h1, h2, (hMeq z z' (.inl ⟨hz1, hz2⟩) (.inr ⟨h1, h2⟩)).mpr hmz⟩
        obtain ⟨_, ⟨f', hf'_opt⟩, htf'⟩ := hpiv_ok z hpiv_r
        cases f' with
        | none => cases hf'_opt
        | some s' =>
          injection hf'_opt with hform; subst hform
          have hfeq := (tauTwo_sound V L hM_sub hη_spec hxx' hx'y' hy'y hmxy hmx'y' hMeq
            z hz1 hz2 (some s') htf').1
          rw [← h, hfeq]; exact htf'
      · have hnone : pivotEvalWord V L w x x' y' y ⟨z.val - x.val, by omega⟩ = none := by
          rw [pivotEvalWord_eq V L w x x' y' y _ z (by dsimp only; omega)]
          simp only [hpiv, ↓reduceDIte]
        rw [← h, hnone]
        simp only [tauTwo, realize_not, realize_pivotFormula, snoc5_0, snoc5_1, snoc5_2, snoc5_3,
          snoc5_4]
        rintro ⟨_, _, z', h1, h2, hM⟩
        exact hpiv ⟨hz1, hz2, z', h1, h2, hM_sub z z' hM⟩
    have hmem := (realize_relativizeInterval_sentence (lo := (0 : Fin 4)) (hi := (1 : Fin 4))
      (ctx := ![x, x', y', y]) hxx' htau2_iff (vForm e) hv_fo).mp hrel
    rw [hv_lang] at hmem
    have hspec := pivotEvalWord_spec (L := L) w x x' y' y hxx' hx'y' hy'y hmxy hmx'y' hwm_ctx
    have hev : evalVertHom V L (FreeMonoid.ofList (List.ofFn
        (pivotEvalWord V L w x x' y' y))) = e := hmem.2
    rw [hspec.2] at hev
    refine ⟨hxx', hx'y', hy'y, hmxy, hmx'y', hwm_ctx, hev, fun p q z z' hp1 hpz hz2 hz'1 hz'q
        hq2 hmpq hmzz' hcons hwmL hwmR => ?_⟩
    have hpiv_r : (pivotFormula 0 1 2 3 4).Realize wf M (Fin.snoc ![x, x', y', y] z) := by
      rw [realize_pivotFormula]
      simp only [snoc5_0, snoc5_1, snoc5_2, snoc5_3, snoc5_4]
      exact ⟨by omega, hz2, z', hz'1, by omega,
        (hMeq z z' (.inl ⟨by omega, hz2⟩) (.inr ⟨hz'1, by omega⟩)).mpr hmzz'⟩
    obtain ⟨_, ⟨f', hf'_opt⟩, htf'⟩ := hpiv_ok z hpiv_r
    cases f' with
    | none => cases hf'_opt
    | some s' =>
      injection hf'_opt with hform; subst hform
      exact (tauTwo_sound V L hM_sub hη_spec hxx' hx'y' hy'y hmxy hmx'y' hMeq
        z (by omega) hz2 (some s') htf').2 p q z' hp1 hpz hz'1 hz'q hq2 hmpq hmzz' hcons
        hwmL hwmR
  · intro hMeq_all hxx' hx'y' hy'y hmxy hmx'y' hwm_ctx hev hhills
    subst hMeq_all
    have hpiv_real : ∀ (z : Fin w.length), IsPivotIn V w x x' y' y z →
        ∃ f : { e : (syntacticExtAlgebra V L).O //
            ∃ c : Context V, 0 < c.delta ∧ (syntacticHom V L).toFunO c = e },
          (tauTwo V L ηPrev (some f)).Realize wf (matchingRel V w)
            (Fin.snoc ![x, x', y', y] z) :=
      fun z hpiv => tauTwo_complete V L (fun a b r => (hη_spec a b r).2 rfl)
        hxx' hx'y' hy'y hmxy hmx'y' hhills z hpiv
    have htau2_iff : ∀ (z : Fin w.length) (hz1 : x.val ≤ z.val) (hz2 : z.val ≤ x'.val)
        (f : EvalVertAlpha V L),
        (tauTwo V L ηPrev f).Realize wf (matchingRel V w) (Fin.snoc ![x, x', y', y] z) ↔
          pivotEvalWord V L w x x' y' y ⟨z.val - x.val, by omega⟩ = f := by
      intro z hz1 hz2 f
      refine ⟨fun h => (tauTwo_sound V L hM_sub hη_spec hxx' hx'y' hy'y hmxy hmx'y'
          (fun _ _ _ _ => Iff.rfl) z hz1 hz2 f h).1, fun h => ?_⟩
      by_cases hpiv : IsPivotIn V w x x' y' y z
      · obtain ⟨f', htf'⟩ := hpiv_real z hpiv
        have heq := (tauTwo_sound V L hM_sub hη_spec hxx' hx'y' hy'y hmxy hmx'y'
          (fun _ _ _ _ => Iff.rfl) z hz1 hz2 (some f') htf').1
        rw [← h, heq]; exact htf'
      · have hnone : pivotEvalWord V L w x x' y' y ⟨z.val - x.val, by omega⟩ = none := by
          rw [pivotEvalWord_eq V L w x x' y' y _ z (by dsimp only; omega)]
          simp only [hpiv, ↓reduceDIte]
        rw [← h, hnone]
        simp only [tauTwo, realize_not, realize_pivotFormula, snoc5_0, snoc5_1, snoc5_2, snoc5_3,
          snoc5_4]
        exact hpiv
    simp only [chiFormula, realize_and, realize_ctxWMFormula, realize_all, realize_imp,
      realize_listOr, List.mem_filterMap, Finset.mem_toList, Finset.mem_univ, true_and,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨⟨hxx', hx'y', hy'y, hmxy, hmx'y',
        matchingRel_ctx_partners hxx' hx'y' hy'y hmxy hmx'y'⟩, fun z hz_piv => ?_, ?_⟩
    · rw [realize_pivotFormula] at hz_piv
      simp only [snoc5_0, snoc5_1, snoc5_2, snoc5_3, snoc5_4] at hz_piv
      obtain ⟨f', htf'⟩ := hpiv_real z hz_piv
      exact ⟨tauTwo V L ηPrev (some f'), ⟨some f', rfl⟩, htf'⟩
    · refine (realize_relativizeInterval_sentence (lo := (0 : Fin 4)) (hi := (1 : Fin 4))
        (ctx := ![x, x', y', y]) hxx' htau2_iff (vForm e) hv_fo).mpr ?_
      rw [hv_lang]
      have hspec := pivotEvalWord_spec (L := L) w x x' y' y hxx' hx'y' hy'y hmxy hmx'y' hwm_ctx
      exact ⟨hspec.1, hspec.2.trans hev⟩

end FOChi

end Papers.arxiv_2302_13116
