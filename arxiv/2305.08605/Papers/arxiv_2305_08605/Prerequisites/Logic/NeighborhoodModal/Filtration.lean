module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Kirill
Kopnev, "The Finite Model Property of Some Non-normal Modal Logics with the Transitivity Axiom",
arXiv:2305.08605 (arXiv:2305.08605v1), https://arxiv.org/abs/2305.08605. Original paper copyright
(c) 2023 Kirill Kopnev, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Logic.NeighborhoodModal.Defs
public import PaperLib.Logic.Modal.Correspondence

/-!
# Neighborhood Filtrations and Finite Quotients

This module develops Scott–Montague neighborhood filtrations over an arbitrary propositional
variable type $K$ and world carrier $W$, reusing `ModalFormula.IsSubformulaClosed` from
`PaperLib.Logic.Modal.Correspondence`:

- **Filtration quotient**: the equivalence relation $w \sim_\Sigma v \iff \forall \varphi \in
  \Sigma,\; ((F, V), w \models \varphi \iff (F, V), v \models \varphi)$
  (`NeighborhoodFrame.filtrationSetoid`), the quotient world type
  `NeighborhoodFrame.FiltrationQuotient`, projection `NeighborhoodFrame.filtrationProj`, subset
  image $\widetilde{X}_\Sigma = \pi_\Sigma '' X$ (`NeighborhoodFrame.filtrationImage`), quotient
  valuation `NeighborhoodFrame.filtrationVal`, and finite cardinality bound
  $|W / {\sim_\Sigma}| \le 2^{|\Sigma|}$ (`NeighborhoodFrame.card_filtrationQuotient_le`).
- **General filtrations and the Filtration Theorem**: `NeighborhoodFrame.IsFiltration`, the
  Filtration Theorem `NeighborhoodFrame.IsFiltration.truthSet_eq`
  ($|\varphi|_{M_f} = \widetilde{|\varphi|}_M$ for every $\varphi \in \Sigma$), and the
  subformula-agreement technical lemmas (`NeighborhoodFrame.filtrationImage_truthSet_subset_iff`,
  `NeighborhoodFrame.filtrationImage_truthSet_eq_iff`,
  `NeighborhoodFrame.IsFiltration.filtrationImage_box_eq_of_eq`).
- **Minimal filtration**: `NeighborhoodFrame.minFiltration` ($F^-_f$), its well-definedness
  and evaluation lemmas `NeighborhoodFrame.minFiltration_wellDefined_box` and
  `NeighborhoodFrame.minFiltration_box_truthSet`, and proof that
  `NeighborhoodFrame.minFiltration` is a filtration
  (`NeighborhoodFrame.isFiltration_minFiltration`).

## Main declarations

- `NeighborhoodFrame.filtrationSetoid`, `NeighborhoodFrame.FiltrationQuotient`,
  `NeighborhoodFrame.filtrationProj`, `NeighborhoodFrame.filtrationImage`,
  `NeighborhoodFrame.filtrationVal`: neighborhood filtration quotient and valuation.
- `NeighborhoodFrame.IsFiltration`, `NeighborhoodFrame.IsFiltration.truthSet_eq`,
  `NeighborhoodFrame.IsFiltration.satisfies_iff`: general neighborhood filtrations and the
  Filtration Theorem.
- `NeighborhoodFrame.filtrationImage_truthSet_subset_iff`,
  `NeighborhoodFrame.filtrationImage_truthSet_eq_iff`,
  `NeighborhoodFrame.IsFiltration.filtrationImage_box_eq_of_eq`: technical lemmas relating truth
  sets and their quotient images on subformula-closed sets.
- `NeighborhoodFrame.finite_filtrationQuotient_of_finite`,
  `NeighborhoodFrame.card_filtrationQuotient_le`: finiteness and $2^{|\Sigma|}$ cardinality bound.
- `NeighborhoodFrame.minFiltration`, `NeighborhoodFrame.minFiltration_wellDefined_box`,
  `NeighborhoodFrame.minFiltration_box_truthSet`,
  `NeighborhoodFrame.isFiltration_minFiltration`: minimal neighborhood filtration.
-/

@[expose] public section

universe u w

namespace NeighborhoodFrame

variable {K : Type u} {W : Type w}

/-- Equivalence setoid $w \sim_S v \iff \forall \varphi \in S,\,
((F, V), w \models \varphi \iff (F, V), v \models \varphi)$ on `W`. -/
def filtrationSetoid (F : NeighborhoodFrame W) (V : K → Set W) (S : Set (ModalFormula K)) :
    Setoid W where
  r w v := ∀ φ ∈ S, φ.NbhdSatisfies F V w ↔ φ.NbhdSatisfies F V v
  iseqv := ⟨fun _ _ _ ↦ Iff.rfl, fun h φ hφ ↦ (h φ hφ).symm,
    fun h1 h2 φ hφ ↦ (h1 φ hφ).trans (h2 φ hφ)⟩

/-- Characterization of `NeighborhoodFrame.filtrationSetoid`. -/
theorem filtrationSetoid_r_iff {F : NeighborhoodFrame W} {V : K → Set W}
    {S : Set (ModalFormula K)} {w v : W} :
    (F.filtrationSetoid V S).r w v ↔ ∀ φ ∈ S, φ.NbhdSatisfies F V w ↔ φ.NbhdSatisfies F V v :=
  Iff.rfl

/-- Quotient carrier $W / {\sim_S}$ of a neighborhood model modulo agreement on `S`. -/
def FiltrationQuotient (F : NeighborhoodFrame W) (V : K → Set W) (S : Set (ModalFormula K)) :
    Type w := Quotient (F.filtrationSetoid V S)

/-- Canonical quotient projection $w \mapsto \widetilde{w}_S$. -/
def filtrationProj (F : NeighborhoodFrame W) (V : K → Set W) (S : Set (ModalFormula K)) (w : W) :
    F.FiltrationQuotient V S := Quotient.mk (F.filtrationSetoid V S) w

/-- Definitional expansion of `NeighborhoodFrame.filtrationProj`. -/
lemma filtrationProj_def (F : NeighborhoodFrame W) (V : K → Set W) (S : Set (ModalFormula K))
    (w : W) : F.filtrationProj V S w = Quotient.mk (F.filtrationSetoid V S) w := rfl

/-- Two worlds have equal quotient projections iff they satisfy the same formulas in `S`. -/
theorem filtrationProj_eq_iff {F : NeighborhoodFrame W} {V : K → Set W}
    {S : Set (ModalFormula K)} {w v : W} :
    F.filtrationProj V S w = F.filtrationProj V S v ↔
      ∀ φ ∈ S, φ.NbhdSatisfies F V w ↔ φ.NbhdSatisfies F V v := Quotient.eq

/-- Surjectivity of `NeighborhoodFrame.filtrationProj`. -/
theorem filtrationProj_surjective (F : NeighborhoodFrame W) (V : K → Set W)
    (S : Set (ModalFormula K)) : Function.Surjective (F.filtrationProj V S) :=
  Quotient.mk_surjective

/-- Whenever `W` is nonempty, `F.FiltrationQuotient V S` is nonempty. -/
instance instNonemptyFiltrationQuotient [Nonempty W] (F : NeighborhoodFrame W) (V : K → Set W)
    (S : Set (ModalFormula K)) : Nonempty (F.FiltrationQuotient V S) :=
  Nonempty.map (F.filtrationProj V S) inferInstance

/-- Image $\widetilde{X}_S = \{\widetilde{w}_S \mid w \in X\}$ of a subset
$X \subseteq W$ in the filtration quotient. -/
def filtrationImage (F : NeighborhoodFrame W) (V : K → Set W) (S : Set (ModalFormula K))
    (X : Set W) : Set (F.FiltrationQuotient V S) := F.filtrationProj V S '' X

/-- Definitional expansion of `NeighborhoodFrame.filtrationImage`. -/
lemma filtrationImage_def (F : NeighborhoodFrame W) (V : K → Set W) (S : Set (ModalFormula K))
    (X : Set W) : F.filtrationImage V S X = F.filtrationProj V S '' X := rfl

/-- Membership characterization for `NeighborhoodFrame.filtrationImage`. -/
theorem mem_filtrationImage_iff {F : NeighborhoodFrame W} {V : K → Set W}
    {S : Set (ModalFormula K)} {X : Set W} {q : F.FiltrationQuotient V S} :
    q ∈ F.filtrationImage V S X ↔ ∃ w ∈ X, F.filtrationProj V S w = q := Iff.rfl

/-- Quotient valuation $V_f(p) = \widetilde{|p|}_M$ on the filtration quotient. -/
def filtrationVal (F : NeighborhoodFrame W) (V : K → Set W) (S : Set (ModalFormula K)) (k : K) :
    Set (F.FiltrationQuotient V S) := F.filtrationImage V S (V k)

/-- Definitional expansion of `NeighborhoodFrame.filtrationVal`. -/
lemma filtrationVal_def (F : NeighborhoodFrame W) (V : K → Set W) (S : Set (ModalFormula K))
    (k : K) : F.filtrationVal V S k = F.filtrationImage V S (V k) := rfl

/-- For every $\varphi \in S$, $\widetilde{w} \in \widetilde{|\varphi|}_M \iff
w \in |\varphi|_M$. -/
theorem filtrationProj_mem_filtrationImage_truthSet_iff {F : NeighborhoodFrame W} {V : K → Set W}
    {S : Set (ModalFormula K)} {φ : ModalFormula K} (hφ : φ ∈ S) (w : W) :
    F.filtrationProj V S w ∈ F.filtrationImage V S (φ.nbhdTruthSet F V) ↔
      w ∈ φ.nbhdTruthSet F V := by
  constructor
  · rintro ⟨v, hv, hqv⟩
    exact ((filtrationProj_eq_iff.mp hqv) φ hφ).mp hv
  · intro hw
    exact ⟨w, hw, rfl⟩

/-- Subset reflection for truth-set images of formulas in `S`: for $\varphi, \psi \in S$,
$|\varphi|_M \subseteq |\psi|_M \iff \widetilde{|\varphi|}_M \subseteq \widetilde{|\psi|}_M$. -/
theorem filtrationImage_truthSet_subset_iff {F : NeighborhoodFrame W} {V : K → Set W}
    {S : Set (ModalFormula K)} {φ ψ : ModalFormula K} (_hφ : φ ∈ S) (hψ : ψ ∈ S) :
    φ.nbhdTruthSet F V ⊆ ψ.nbhdTruthSet F V ↔
      F.filtrationImage V S (φ.nbhdTruthSet F V) ⊆ F.filtrationImage V S (ψ.nbhdTruthSet F V) := by
  constructor
  · exact Set.image_mono
  · intro hsub w hw
    have hmem : F.filtrationProj V S w ∈ F.filtrationImage V S (ψ.nbhdTruthSet F V) :=
      hsub ⟨w, hw, rfl⟩
    exact (filtrationProj_mem_filtrationImage_truthSet_iff hψ w).mp hmem

/-- Equality reflection for truth-set images of formulas in `S`: for $\varphi, \psi \in S$,
$|\varphi|_M = |\psi|_M \iff \widetilde{|\varphi|}_M = \widetilde{|\psi|}_M$. -/
theorem filtrationImage_truthSet_eq_iff {F : NeighborhoodFrame W} {V : K → Set W}
    {S : Set (ModalFormula K)} {φ ψ : ModalFormula K} (hφ : φ ∈ S) (hψ : ψ ∈ S) :
    φ.nbhdTruthSet F V = ψ.nbhdTruthSet F V ↔
      F.filtrationImage V S (φ.nbhdTruthSet F V) =
        F.filtrationImage V S (ψ.nbhdTruthSet F V) := by
  rw [Set.Subset.antisymm_iff, Set.Subset.antisymm_iff,
    filtrationImage_truthSet_subset_iff hφ hψ, filtrationImage_truthSet_subset_iff hψ hφ]

/-- A neighborhood frame `Ff` on `F.FiltrationQuotient V S` forms a *filtration* of `(F, V)`
through `S` (with valuation `F.filtrationVal V S`) if for every $\varphi$ with
$\Box \varphi \in S$, $\bm{\Box}_f \widetilde{|\varphi|}_M = \widetilde{\bm{\Box}|\varphi|}_M$
(and dually for $\Diamond \varphi \in S$, $\bm{\Box}_f \widetilde{|\varphi|_M^c} =
\widetilde{\bm{\Box} |\varphi|_M^c}$ when $\Diamond$ is present in `S`). -/
def IsFiltration (F : NeighborhoodFrame W) (V : K → Set W) (S : Set (ModalFormula K))
    (Ff : NeighborhoodFrame (F.FiltrationQuotient V S)) : Prop :=
  (∀ φ : ModalFormula K, φ.box ∈ S →
    Ff.box (F.filtrationImage V S (φ.nbhdTruthSet F V)) =
      F.filtrationImage V S (F.box (φ.nbhdTruthSet F V))) ∧
  (∀ φ : ModalFormula K, φ.dia ∈ S →
    Ff.box (F.filtrationImage V S (φ.nbhdTruthSet F V)ᶜ) =
      F.filtrationImage V S (F.box (φ.nbhdTruthSet F V)ᶜ))

/-- Definitional expansion of `NeighborhoodFrame.IsFiltration`. -/
lemma isFiltration_def (F : NeighborhoodFrame W) (V : K → Set W) (S : Set (ModalFormula K))
    (Ff : NeighborhoodFrame (F.FiltrationQuotient V S)) :
    F.IsFiltration V S Ff =
      ((∀ φ : ModalFormula K, φ.box ∈ S →
        Ff.box (F.filtrationImage V S (φ.nbhdTruthSet F V)) =
          F.filtrationImage V S (F.box (φ.nbhdTruthSet F V))) ∧
      (∀ φ : ModalFormula K, φ.dia ∈ S →
        Ff.box (F.filtrationImage V S (φ.nbhdTruthSet F V)ᶜ) =
          F.filtrationImage V S (F.box (φ.nbhdTruthSet F V)ᶜ))) := rfl

/-- Characterization of `NeighborhoodFrame.IsFiltration`. -/
theorem isFiltration_iff {F : NeighborhoodFrame W} {V : K → Set W}
    {S : Set (ModalFormula K)} {Ff : NeighborhoodFrame (F.FiltrationQuotient V S)} :
    F.IsFiltration V S Ff ↔
      (∀ φ : ModalFormula K, φ.box ∈ S →
        Ff.box (F.filtrationImage V S (φ.nbhdTruthSet F V)) =
          F.filtrationImage V S (F.box (φ.nbhdTruthSet F V))) ∧
      (∀ φ : ModalFormula K, φ.dia ∈ S →
        Ff.box (F.filtrationImage V S (φ.nbhdTruthSet F V)ᶜ) =
          F.filtrationImage V S (F.box (φ.nbhdTruthSet F V)ᶜ)) := Iff.rfl

/-- Auxiliary predicate indicating a formula uses no primitive `ModalFormula.dia` constructor
(as in languages where $\Diamond \varphi := \neg \Box \neg \varphi$ is an abbreviation). -/
def _root_.ModalFormula.IsDiaFree : ModalFormula K → Prop
  | .var _ => True
  | .top => True
  | .bot => True
  | .and φ ψ => φ.IsDiaFree ∧ ψ.IsDiaFree
  | .or φ ψ => φ.IsDiaFree ∧ ψ.IsDiaFree
  | .neg φ => φ.IsDiaFree
  | .box φ => φ.IsDiaFree
  | .dia _ => False

/-- `IsDiaFree` holds for propositional variables. -/
@[simp] theorem _root_.ModalFormula.isDiaFree_var (k : K) :
    (ModalFormula.var k).IsDiaFree := trivial

/-- `IsDiaFree` holds for $\top$. -/
@[simp] theorem _root_.ModalFormula.isDiaFree_top :
    (ModalFormula.top : ModalFormula K).IsDiaFree := trivial

/-- `IsDiaFree` holds for $\bot$. -/
@[simp] theorem _root_.ModalFormula.isDiaFree_bot :
    (ModalFormula.bot : ModalFormula K).IsDiaFree := trivial

/-- `IsDiaFree` for conjunction. -/
@[simp] theorem _root_.ModalFormula.isDiaFree_and {φ ψ : ModalFormula K} :
    (φ.and ψ).IsDiaFree ↔ φ.IsDiaFree ∧ ψ.IsDiaFree := Iff.rfl

/-- `IsDiaFree` for disjunction. -/
@[simp] theorem _root_.ModalFormula.isDiaFree_or {φ ψ : ModalFormula K} :
    (φ.or ψ).IsDiaFree ↔ φ.IsDiaFree ∧ ψ.IsDiaFree := Iff.rfl

/-- `IsDiaFree` for negation. -/
@[simp] theorem _root_.ModalFormula.isDiaFree_neg {φ : ModalFormula K} :
    φ.neg.IsDiaFree ↔ φ.IsDiaFree := Iff.rfl

/-- `IsDiaFree` for necessity. -/
@[simp] theorem _root_.ModalFormula.isDiaFree_box {φ : ModalFormula K} :
    φ.box.IsDiaFree ↔ φ.IsDiaFree := Iff.rfl

/-- `IsDiaFree` fails for primitive `dia`. -/
@[simp] theorem _root_.ModalFormula.not_isDiaFree_dia {φ : ModalFormula K} :
    ¬ φ.dia.IsDiaFree := id

/-- On a $\Diamond$-free set `S`, the $\Box$-clause alone suffices for `IsFiltration`. -/
theorem isFiltration_of_diaFree {F : NeighborhoodFrame W} {V : K → Set W}
    {S : Set (ModalFormula K)} (hdia : ∀ φ ∈ S, φ.IsDiaFree)
    {Ff : NeighborhoodFrame (F.FiltrationQuotient V S)}
    (hbox : ∀ φ : ModalFormula K, φ.box ∈ S →
      Ff.box (F.filtrationImage V S (φ.nbhdTruthSet F V)) =
        F.filtrationImage V S (F.box (φ.nbhdTruthSet F V))) :
    F.IsFiltration V S Ff :=
  ⟨hbox, fun φ hφ ↦ False.elim (hdia φ.dia hφ)⟩

/-- Filtration Theorem: if `S` is subformula-closed and `Ff` is a filtration of `(F, V)`
through `S`, then for every $\varphi \in S$,
$|\varphi|_{M_f} = \widetilde{|\varphi|}_M$. -/
theorem IsFiltration.truthSet_eq {F : NeighborhoodFrame W} {V : K → Set W}
    {S : Set (ModalFormula K)} {Ff : NeighborhoodFrame (F.FiltrationQuotient V S)}
    (hS : ModalFormula.IsSubformulaClosed S) (hFf : F.IsFiltration V S Ff)
    {φ : ModalFormula K} (hφ : φ ∈ S) :
    φ.nbhdTruthSet Ff (F.filtrationVal V S) = F.filtrationImage V S (φ.nbhdTruthSet F V) := by
  induction φ with
  | var k => rfl
  | top =>
    ext q
    obtain ⟨w, rfl⟩ := F.filtrationProj_surjective V S q
    simp only [ModalFormula.nbhdTruthSet_top, Set.mem_univ, mem_filtrationImage_iff, true_iff]
    exact ⟨w, Set.mem_univ w, rfl⟩
  | bot => simp [filtrationImage]
  | and ψ χ ih₁ ih₂ =>
    have hψ : ψ ∈ S := hS.and_left hφ
    have hχ : χ ∈ S := hS.and_right hφ
    rw [ModalFormula.nbhdTruthSet_and, ih₁ hψ, ih₂ hχ]
    ext q
    obtain ⟨w, rfl⟩ := F.filtrationProj_surjective V S q
    rw [Set.mem_inter_iff, filtrationProj_mem_filtrationImage_truthSet_iff hψ,
      filtrationProj_mem_filtrationImage_truthSet_iff hχ,
      filtrationProj_mem_filtrationImage_truthSet_iff hφ]
    rfl
  | or ψ χ ih₁ ih₂ =>
    have hψ : ψ ∈ S := hS.or_left hφ
    have hχ : χ ∈ S := hS.or_right hφ
    rw [ModalFormula.nbhdTruthSet_or, ih₁ hψ, ih₂ hχ]
    ext q
    obtain ⟨w, rfl⟩ := F.filtrationProj_surjective V S q
    rw [Set.mem_union, filtrationProj_mem_filtrationImage_truthSet_iff hψ,
      filtrationProj_mem_filtrationImage_truthSet_iff hχ,
      filtrationProj_mem_filtrationImage_truthSet_iff hφ]
    rfl
  | neg ψ ih =>
    have hψ : ψ ∈ S := hS.of_neg hφ
    rw [ModalFormula.nbhdTruthSet_neg, ih hψ]
    ext q
    obtain ⟨w, rfl⟩ := F.filtrationProj_surjective V S q
    rw [Set.mem_compl_iff, filtrationProj_mem_filtrationImage_truthSet_iff hψ,
      ← Set.mem_compl_iff, ← ModalFormula.nbhdTruthSet_neg,
      ← filtrationProj_mem_filtrationImage_truthSet_iff hφ]
  | box ψ ih =>
    have hψ : ψ ∈ S := hS.of_box hφ
    rw [ModalFormula.nbhdTruthSet_box, ih hψ, hFf.1 ψ hφ]
    rfl
  | dia ψ ih =>
    have hψ : ψ ∈ S := hS.of_dia hφ
    have hcompl : (F.filtrationImage V S (ψ.nbhdTruthSet F V))ᶜ =
        F.filtrationImage V S (ψ.nbhdTruthSet F V)ᶜ := by
      ext q
      obtain ⟨w, rfl⟩ := F.filtrationProj_surjective V S q
      simp only [Set.mem_compl_iff, filtrationProj_mem_filtrationImage_truthSet_iff hψ]
      constructor
      · intro hw; exact ⟨w, hw, rfl⟩
      · rintro ⟨v, hv, heq⟩; exact fun hw ↦ hv (((filtrationProj_eq_iff.mp heq) ψ hψ).mpr hw)
    rw [ModalFormula.nbhdTruthSet_dia, ih hψ, hcompl, hFf.2 ψ hφ]
    ext q
    obtain ⟨w, rfl⟩ := F.filtrationProj_surjective V S q
    rw [Set.mem_compl_iff, filtrationProj_mem_filtrationImage_truthSet_iff hφ]
    simp only [ModalFormula.nbhdTruthSet_dia, mem_filtrationImage_iff, Set.mem_compl_iff]
    constructor
    · intro hnot hbox
      exact hnot ⟨w, hbox, rfl⟩
    · rintro hnot ⟨v, hv_box, heq⟩
      have hv_dia : ¬ ψ.dia.NbhdSatisfies F V v := by
        simpa [ModalFormula.nbhdSatisfies_dia] using hv_box
      exact hv_dia (((filtrationProj_eq_iff.mp heq) ψ.dia hφ).mpr hnot)

/-- Pointwise form of the Filtration Theorem: for $\varphi \in S$ and $w \in W$,
$M_f, \widetilde{w} \models \varphi \iff M, w \models \varphi$. -/
theorem IsFiltration.satisfies_iff {F : NeighborhoodFrame W} {V : K → Set W}
    {S : Set (ModalFormula K)} {Ff : NeighborhoodFrame (F.FiltrationQuotient V S)}
    (hS : ModalFormula.IsSubformulaClosed S) (hFf : F.IsFiltration V S Ff)
    {φ : ModalFormula K} (hφ : φ ∈ S) (w : W) :
    φ.NbhdSatisfies Ff (F.filtrationVal V S) (F.filtrationProj V S w) ↔
      φ.NbhdSatisfies F V w := by
  rw [ModalFormula.nbhdSatisfies_iff, hFf.truthSet_eq hS hφ,
    filtrationProj_mem_filtrationImage_truthSet_iff hφ w, ModalFormula.nbhdSatisfies_iff]

/-- Technical lemma for filtrations: if $\widetilde{|\varphi|}_M = \bm{\Box}_f \widetilde{|\psi|}_M$
with $\varphi \in S$ and $\Box \psi \in S$, then
$\widetilde{|\Box \varphi|}_M = \widetilde{|\Box \Box \psi|}_M$. -/
theorem IsFiltration.filtrationImage_box_eq_of_eq {F : NeighborhoodFrame W} {V : K → Set W}
    {S : Set (ModalFormula K)} {Ff : NeighborhoodFrame (F.FiltrationQuotient V S)}
    (hFf : F.IsFiltration V S Ff) {φ ψ : ModalFormula K} (hφ : φ ∈ S) (hψ : ψ.box ∈ S)
    (heq : F.filtrationImage V S (φ.nbhdTruthSet F V) =
      Ff.box (F.filtrationImage V S (ψ.nbhdTruthSet F V))) :
    F.filtrationImage V S (φ.box.nbhdTruthSet F V) =
      F.filtrationImage V S (ψ.box.box.nbhdTruthSet F V) := by
  rw [hFf.1 ψ hψ] at heq
  have htruth : φ.nbhdTruthSet F V = ψ.box.nbhdTruthSet F V :=
    (filtrationImage_truthSet_eq_iff hφ hψ).mpr heq
  rw [ModalFormula.nbhdTruthSet_box, ModalFormula.nbhdTruthSet_box, htruth]

/-! ### Finiteness and Cardinality Bound of the Filtration Quotient -/

/-- Truth-assignment map $W / {\sim_S} \to \mathcal{P}(S)$ sending $\widetilde{w}_S$
to $\{\varphi \in S \mid (F, V), w \models \varphi\}$. -/
def filtrationTruthAssignment (F : NeighborhoodFrame W) (V : K → Set W)
    (S : Set (ModalFormula K)) : F.FiltrationQuotient V S → Set S :=
  Quotient.lift (fun w ↦ {φ : S | φ.1.NbhdSatisfies F V w}) fun _ _ h ↦ by
    ext φ; exact h φ.1 φ.2

/-- Evaluating `filtrationTruthAssignment` at `F.filtrationProj V S w`. -/
@[simp, grind =] theorem filtrationTruthAssignment_proj (F : NeighborhoodFrame W) (V : K → Set W)
    (S : Set (ModalFormula K)) (w : W) :
    F.filtrationTruthAssignment V S (F.filtrationProj V S w) =
      {φ : S | φ.1.NbhdSatisfies F V w} := rfl

/-- Injectivity of `NeighborhoodFrame.filtrationTruthAssignment`. -/
theorem filtrationTruthAssignment_injective (F : NeighborhoodFrame W) (V : K → Set W)
    (S : Set (ModalFormula K)) : Function.Injective (F.filtrationTruthAssignment V S) := by
  intro q₁ q₂ heq
  obtain ⟨w₁, rfl⟩ := F.filtrationProj_surjective V S q₁
  obtain ⟨w₂, rfl⟩ := F.filtrationProj_surjective V S q₂
  refine filtrationProj_eq_iff.mpr fun φ hφ ↦ ?_
  have := Set.ext_iff.mp heq ⟨φ, hφ⟩
  simpa [filtrationTruthAssignment, filtrationProj] using this

/-- Whenever `S` is finite, `F.FiltrationQuotient V S` is finite. -/
theorem finite_filtrationQuotient_of_finite (F : NeighborhoodFrame W) (V : K → Set W)
    {S : Set (ModalFormula K)} (hS : S.Finite) : Finite (F.FiltrationQuotient V S) := by
  have : Finite S := hS.to_subtype
  exact Finite.of_injective (F.filtrationTruthAssignment V S)
    (F.filtrationTruthAssignment_injective V S)

/-- Cardinality bound $|W / {\sim_S}| \le 2^{|S|}$ for finite `S`. -/
theorem card_filtrationQuotient_le (F : NeighborhoodFrame W) (V : K → Set W)
    {S : Set (ModalFormula K)} (hS : S.Finite) :
    Nat.card (F.FiltrationQuotient V S) ≤ 2 ^ S.ncard := by
  classical
  let _ : Fintype S := hS.fintype
  have hle : Nat.card (F.FiltrationQuotient V S) ≤ Nat.card (Set S) :=
    Nat.card_le_card_of_injective (F.filtrationTruthAssignment V S)
      (F.filtrationTruthAssignment_injective V S)
  have hset : Nat.card (Set S) = 2 ^ S.ncard := by
    rw [Nat.card_eq_fintype_card, Fintype.card_set, Set.fintypeCard_eq_ncard]
  exact hle.trans_eq hset

/-! ### Minimal Neighborhood Filtration -/

/-- The minimal filtration $F^-_f = (W_f, \bm{\Box}^-_f)$ of a neighborhood model `(F, V)` through
`S`:
$\bm{\Box}^-_f X = \widetilde{|\Box \varphi|}_M$ if $X = \widetilde{|\varphi|}_M$ for some
$\Box \varphi \in S$, $\bm{\Box}^-_f X = \widetilde{\bm{\Box}(|\varphi|_M^c)}$ if
$X = \widetilde{|\varphi|_M^c}$ for some $\Diamond \varphi \in S$, and $\emptyset$ otherwise.
(For $\Diamond$-free `S`, only the $\Box \varphi \in S$ branch is active.) -/
noncomputable def minFiltration (F : NeighborhoodFrame W) (V : K → Set W)
    (S : Set (ModalFormula K)) : NeighborhoodFrame (F.FiltrationQuotient V S) where
  box X := by
    classical
    exact
      if h₁ : ∃ φ : ModalFormula K, φ.box ∈ S ∧ F.filtrationImage V S (φ.nbhdTruthSet F V) = X
      then F.filtrationImage V S (F.box ((Classical.choose h₁).nbhdTruthSet F V))
      else if h₂ : ∃ φ : ModalFormula K, φ.dia ∈ S ∧
          F.filtrationImage V S (φ.nbhdTruthSet F V)ᶜ = X
      then F.filtrationImage V S (F.box ((Classical.choose h₂).nbhdTruthSet F V)ᶜ)
      else ∅

/-- Well-definedness of minimal filtration on $\Box \varphi, \Box \psi \in S$: if
$\widetilde{|\psi|}_M = \widetilde{|\varphi|}_M$, then
$\widetilde{|\Box \psi|}_M = \widetilde{|\Box \varphi|}_M$. -/
theorem minFiltration_wellDefined_box {F : NeighborhoodFrame W} {V : K → Set W}
    {S : Set (ModalFormula K)} (hS : ModalFormula.IsSubformulaClosed S)
    {φ ψ : ModalFormula K} (hφ : φ.box ∈ S) (hψ : ψ.box ∈ S)
    (heq : F.filtrationImage V S (ψ.nbhdTruthSet F V) =
      F.filtrationImage V S (φ.nbhdTruthSet F V)) :
    F.filtrationImage V S (ψ.box.nbhdTruthSet F V) =
      F.filtrationImage V S (φ.box.nbhdTruthSet F V) := by
  have htruth : ψ.nbhdTruthSet F V = φ.nbhdTruthSet F V :=
    (filtrationImage_truthSet_eq_iff (hS.of_box hψ) (hS.of_box hφ)).mpr heq
  rw [ModalFormula.nbhdTruthSet_box, ModalFormula.nbhdTruthSet_box, htruth]

/-- Evaluating `(F.minFiltration V S).box` on $\widetilde{|\varphi|}_M$ when $\Box \varphi \in S$
and `S` is subformula-closed yields $\widetilde{|\Box \varphi|}_M$. -/
theorem minFiltration_box_truthSet {F : NeighborhoodFrame W} {V : K → Set W}
    {S : Set (ModalFormula K)} (hS : ModalFormula.IsSubformulaClosed S)
    {φ : ModalFormula K} (hφ : φ.box ∈ S) :
    (F.minFiltration V S).box (F.filtrationImage V S (φ.nbhdTruthSet F V)) =
      F.filtrationImage V S (F.box (φ.nbhdTruthSet F V)) := by
  classical
  have hex : ∃ ψ : ModalFormula K, ψ.box ∈ S ∧
      F.filtrationImage V S (ψ.nbhdTruthSet F V) =
        F.filtrationImage V S (φ.nbhdTruthSet F V) := ⟨φ, hφ, rfl⟩
  have hdef : (F.minFiltration V S).box (F.filtrationImage V S (φ.nbhdTruthSet F V)) =
      F.filtrationImage V S (F.box ((Classical.choose hex).nbhdTruthSet F V)) := by
    simp only [minFiltration, hex, ↓reduceDIte]
  rw [hdef]
  rcases Classical.choose_spec hex with ⟨hψ_mem, hψ_eq⟩
  exact minFiltration_wellDefined_box hS hφ hψ_mem hψ_eq

/-- Congruence of `(F.minFiltration V S).box` on equal truth-set images of $\Box \varphi,
\Box \psi \in S$ (see `minFiltration_wellDefined_box` and `minFiltration_box_truthSet` for the
substantive well-definedness and evaluation lemmas). -/
theorem minFiltration_box_eq_of_image_eq {F : NeighborhoodFrame W} {V : K → Set W}
    {S : Set (ModalFormula K)} (hS : ModalFormula.IsSubformulaClosed S)
    {φ ψ : ModalFormula K} (hφ : φ.box ∈ S) (hψ : ψ.box ∈ S)
    (heq : F.filtrationImage V S (ψ.nbhdTruthSet F V) =
      F.filtrationImage V S (φ.nbhdTruthSet F V)) :
    (F.minFiltration V S).box (F.filtrationImage V S (ψ.nbhdTruthSet F V)) =
      (F.minFiltration V S).box (F.filtrationImage V S (φ.nbhdTruthSet F V)) := by
  rw [minFiltration_box_truthSet hS hψ, minFiltration_box_truthSet hS hφ]
  exact minFiltration_wellDefined_box hS hφ hψ heq

/-- Evaluating `(F.minFiltration V S).box` on $\widetilde{|\varphi|_M^c}$ when
$\Diamond \varphi \in S$ and `S` is subformula-closed yields
$\widetilde{\bm{\Box}(|\varphi|_M^c)}$. -/
theorem minFiltration_box_compl_truthSet {F : NeighborhoodFrame W} {V : K → Set W}
    {S : Set (ModalFormula K)} (hS : ModalFormula.IsSubformulaClosed S)
    {φ : ModalFormula K} (hφ : φ.dia ∈ S) :
    (F.minFiltration V S).box (F.filtrationImage V S (φ.nbhdTruthSet F V)ᶜ) =
      F.filtrationImage V S (F.box (φ.nbhdTruthSet F V)ᶜ) := by
  classical
  have hφ_mem : φ ∈ S := hS.of_dia hφ
  have hcompl_eq : ∀ (ψ : ModalFormula K), ψ ∈ S →
      F.filtrationImage V S (ψ.nbhdTruthSet F V) =
        F.filtrationImage V S (φ.nbhdTruthSet F V)ᶜ →
      ψ.nbhdTruthSet F V = (φ.nbhdTruthSet F V)ᶜ := by
    intro ψ hψ heq
    ext w
    rw [← filtrationProj_mem_filtrationImage_truthSet_iff hψ w, heq]
    constructor
    · rintro ⟨v, hv, hqv⟩ hw
      exact hv (((filtrationProj_eq_iff.mp hqv) φ hφ_mem).mpr hw)
    · intro hw
      exact ⟨w, hw, rfl⟩
  have hcompl_eq₂ : ∀ (ψ : ModalFormula K), ψ ∈ S →
      F.filtrationImage V S (ψ.nbhdTruthSet F V)ᶜ =
        F.filtrationImage V S (φ.nbhdTruthSet F V)ᶜ →
      (ψ.nbhdTruthSet F V)ᶜ = (φ.nbhdTruthSet F V)ᶜ := by
    intro ψ hψ heq
    ext w
    constructor
    · intro hw hφw
      have hmem : F.filtrationProj V S w ∈ F.filtrationImage V S (φ.nbhdTruthSet F V)ᶜ :=
        heq ▸ ⟨w, hw, rfl⟩
      rcases hmem with ⟨v, hv, hqv⟩
      exact hv (((filtrationProj_eq_iff.mp hqv) φ hφ_mem).mpr hφw)
    · intro hw hψw
      have hmem : F.filtrationProj V S w ∈ F.filtrationImage V S (ψ.nbhdTruthSet F V)ᶜ :=
        heq.symm ▸ ⟨w, hw, rfl⟩
      rcases hmem with ⟨v, hv, hqv⟩
      exact hv (((filtrationProj_eq_iff.mp hqv) ψ hψ).mpr hψw)
  by_cases h₁ : ∃ ψ : ModalFormula K, ψ.box ∈ S ∧
      F.filtrationImage V S (ψ.nbhdTruthSet F V) =
        F.filtrationImage V S (φ.nbhdTruthSet F V)ᶜ
  · have hdef : (F.minFiltration V S).box (F.filtrationImage V S (φ.nbhdTruthSet F V)ᶜ) =
        F.filtrationImage V S (F.box ((Classical.choose h₁).nbhdTruthSet F V)) := by
      simp only [minFiltration, h₁, ↓reduceDIte]
    rw [hdef]
    rcases Classical.choose_spec h₁ with ⟨hψ_box, hψ_eq⟩
    rw [hcompl_eq _ (hS.of_box hψ_box) hψ_eq]
  · have h₂ : ∃ ψ : ModalFormula K, ψ.dia ∈ S ∧
        F.filtrationImage V S (ψ.nbhdTruthSet F V)ᶜ =
          F.filtrationImage V S (φ.nbhdTruthSet F V)ᶜ := ⟨φ, hφ, rfl⟩
    have hdef : (F.minFiltration V S).box (F.filtrationImage V S (φ.nbhdTruthSet F V)ᶜ) =
        F.filtrationImage V S (F.box ((Classical.choose h₂).nbhdTruthSet F V)ᶜ) := by
      simp only [minFiltration, h₁, h₂, ↓reduceDIte]
    rw [hdef]
    rcases Classical.choose_spec h₂ with ⟨hψ_dia, hψ_eq⟩
    rw [hcompl_eq₂ _ (hS.of_dia hψ_dia) hψ_eq]

/-- For every subformula-closed set `S`, the minimal filtration `F.minFiltration V S` is a
filtration of `(F, V)` through `S`. -/
theorem isFiltration_minFiltration {F : NeighborhoodFrame W} {V : K → Set W}
    {S : Set (ModalFormula K)} (hS : ModalFormula.IsSubformulaClosed S) :
    F.IsFiltration V S (F.minFiltration V S) :=
  ⟨fun _ hφ ↦ minFiltration_box_truthSet hS hφ,
   fun _ hφ ↦ minFiltration_box_compl_truthSet hS hφ⟩

/-- Characterization of membership in `(F.minFiltration V S).box X` for a $\Diamond$-free
subformula-closed set `S`. -/
theorem mem_minFiltration_box_iff_of_diaFree {F : NeighborhoodFrame W} {V : K → Set W}
    {S : Set (ModalFormula K)} (hS : ModalFormula.IsSubformulaClosed S)
    (hdia : ∀ φ ∈ S, φ.IsDiaFree)
    {X : Set (F.FiltrationQuotient V S)} {q : F.FiltrationQuotient V S} :
    q ∈ (F.minFiltration V S).box X ↔
      ∃ φ : ModalFormula K, φ.box ∈ S ∧
        X = F.filtrationImage V S (φ.nbhdTruthSet F V) ∧
        q ∈ F.filtrationImage V S (F.box (φ.nbhdTruthSet F V)) := by
  classical
  constructor
  · intro h
    by_cases h₁ : ∃ φ : ModalFormula K, φ.box ∈ S ∧
        F.filtrationImage V S (φ.nbhdTruthSet F V) = X
    · simp only [minFiltration, h₁, ↓reduceDIte] at h
      rcases Classical.choose_spec h₁ with ⟨hmem, heq⟩
      exact ⟨Classical.choose h₁, hmem, heq.symm, h⟩
    · have h₂ : ¬ ∃ φ : ModalFormula K, φ.dia ∈ S ∧
          F.filtrationImage V S (φ.nbhdTruthSet F V)ᶜ = X := by
        rintro ⟨φ, hφ, _⟩; exact hdia φ.dia hφ
      simp only [minFiltration, h₁, h₂, ↓reduceDIte] at h
      exact False.elim h
  · rintro ⟨φ, hφ, rfl, hq⟩
    rwa [minFiltration_box_truthSet hS hφ]

/-- Characterization of membership in `(F.minFiltration V S).box X` for an arbitrary
subformula-closed set `S`. -/
theorem mem_minFiltration_box_iff {F : NeighborhoodFrame W} {V : K → Set W}
    {S : Set (ModalFormula K)} (hS : ModalFormula.IsSubformulaClosed S)
    {X : Set (F.FiltrationQuotient V S)} {q : F.FiltrationQuotient V S} :
    q ∈ (F.minFiltration V S).box X ↔
      (∃ φ : ModalFormula K, φ.box ∈ S ∧
        X = F.filtrationImage V S (φ.nbhdTruthSet F V) ∧
        q ∈ F.filtrationImage V S (F.box (φ.nbhdTruthSet F V))) ∨
      (∃ φ : ModalFormula K, φ.dia ∈ S ∧
        X = F.filtrationImage V S (φ.nbhdTruthSet F V)ᶜ ∧
        q ∈ F.filtrationImage V S (F.box (φ.nbhdTruthSet F V)ᶜ)) := by
  classical
  constructor
  · intro h
    by_cases h₁ : ∃ φ : ModalFormula K, φ.box ∈ S ∧
        F.filtrationImage V S (φ.nbhdTruthSet F V) = X
    · left
      simp only [minFiltration, h₁, ↓reduceDIte] at h
      rcases Classical.choose_spec h₁ with ⟨hmem, heq⟩
      exact ⟨Classical.choose h₁, hmem, heq.symm, h⟩
    · by_cases h₂ : ∃ φ : ModalFormula K, φ.dia ∈ S ∧
          F.filtrationImage V S (φ.nbhdTruthSet F V)ᶜ = X
      · right
        simp only [minFiltration, h₁, h₂, ↓reduceDIte] at h
        rcases Classical.choose_spec h₂ with ⟨hmem, heq⟩
        exact ⟨Classical.choose h₂, hmem, heq.symm, h⟩
      · simp only [minFiltration, h₁, h₂, ↓reduceDIte] at h
        exact False.elim h
  · rintro (⟨φ, hφ, rfl, hq⟩ | ⟨φ, hφ, rfl, hq⟩)
    · rwa [minFiltration_box_truthSet hS hφ]
    · rwa [minFiltration_box_compl_truthSet hS hφ]

end NeighborhoodFrame
