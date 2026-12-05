module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steffen Lewitzka, Vinícius Pinto, "Belief,
   knowledge and evidence", arXiv:2304.01283, https://arxiv.org/abs/2304.01283. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01283.Completeness

import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BooleanAlgebra.Set

/-!
# Frame-Based Semantics, Stone Representation, and Completeness of `S5BKE`

Formalization of the relational, frame-based semantics (Definitions 3.9–3.10), recursive
valuation extension (Remark 3.11), algebraic-to-frame
Stone representation (Theorem 3.13), frame completeness (Corollary 3.14), frame soundness, and
the non-collapsing introspective knowledge witness
(Remark 3.12) from Section 3 of Steffen Lewitzka and Vinícius Pinto,
*"Belief, knowledge and evidence"* (`arXiv:2304.01283`).

## Main definitions

* `Papers.arxiv_2304_01283.Frame`: frames `F = (W, P, E_K, E_B, w_T)` (Definition 3.9).
* `Papers.arxiv_2304_01283.FrameModel`, `Papers.arxiv_2304_01283.FrameModel.SatisfiesAt`,
  `Papers.arxiv_2304_01283.FrameModel.Satisfies`, and
  `Papers.arxiv_2304_01283.FrameConseq`: frame-based models, satisfaction, and frame consequence
  `Φ ⊩_f φ` (Definition 3.10).
* `Papers.arxiv_2304_01283.FrameModel.eval`: recursive valuation extension `g : Fm → P`
  (Remark 3.11).
* `Papers.arxiv_2304_01283.Model.toFrame` and `Papers.arxiv_2304_01283.Model.toFrameModel`:
  ultrafilter (Stone) frame representation of an algebraic model.
* `Papers.arxiv_2304_01283.Frame.toModel`: algebraic model induced by a frame on its
  propositional algebra `P`.

## Main results

* `Papers.arxiv_2304_01283.FrameModel.satisfiesAt_iff_mem_eval` and
  `Papers.arxiv_2304_01283.FrameModel.eval_eq_truthSet`: Remark 3.11.
* `Papers.arxiv_2304_01283.exists_frameModel_equiv`: every algebraic interpretation has a
  propositionally equivalent frame-based model (Theorem 3.13).
* `Papers.arxiv_2304_01283.frame_completeness`: completeness w.r.t. frame-based semantics
  `Φ ⊩_f φ → Φ ⊢ φ` (Corollary 3.14).
* `Papers.arxiv_2304_01283.frame_soundness` and
  `Papers.arxiv_2304_01283.derivable_iff_frameConseq`: soundness and completeness w.r.t.
  frame-based semantics.
* `Papers.arxiv_2304_01283.introspective_non_collapse` and
  `not_provable_know_imp_box`: explicit 3-world witness for Remark 3.12 showing introspective
  knowledge does not collapse into evidence.
-/

public section

namespace Papers.arxiv_2304_01283

universe u

/-- **Definition 3.9**: A frame `F = (W, P, E_K, E_B, w_T)` for `S5BKE`,
where `P ⊆ Pow(W)` is a Boolean algebra of propositions closed under `K` and `B`, and `E_K(w)`
and `E_B(w)` are filters of known and believed propositions at each world `w`. -/
structure Frame : Type (u + 1) where
  /-- Nonempty type `W` of worlds. -/
  World : Type u
  /-- Designated actual world `w_T ∈ W` (witnessing nonemptiness of `W`). -/
  designated : World
  /-- Set `P ⊆ Pow(W)` of propositions. -/
  props : Set (Set World)
  /-- Knowledge neighborhood function `E_K : W → Pow(P)`. -/
  knowSet : World → Set (Set World)
  /-- Belief neighborhood function `E_B : W → Pow(P)`. -/
  belSet : World → Set (Set World)
  /-- `∅ ∈ P`. -/
  empty_mem_props : ∅ ∈ props
  /-- `W ∈ P`. -/
  univ_mem_props : Set.univ ∈ props
  /-- Closure of `P` under binary intersection. -/
  inter_mem_props : ∀ {A B : Set World}, A ∈ props → B ∈ props → A ∩ B ∈ props
  /-- Closure of `P` under binary union. -/
  union_mem_props : ∀ {A B : Set World}, A ∈ props → B ∈ props → A ∪ B ∈ props
  /-- Closure of `P` under complement in `W` (`W \ A`). -/
  compl_mem_props : ∀ {A : Set World}, A ∈ props → Aᶜ ∈ props
  /-- Closure of `P` under the knowledge operator `KA = {w ∈ W | A ∈ E_K(w)}`. -/
  knowOp_mem_props : ∀ {A : Set World}, A ∈ props → {w : World | A ∈ knowSet w} ∈ props
  /-- Closure of `P` under the belief operator `BA = {w ∈ W | A ∈ E_B(w)}`. -/
  belOp_mem_props : ∀ {A : Set World}, A ∈ props → {w : World | A ∈ belSet w} ∈ props
  /-- `E_K(w) ⊆ P` for every world `w`. -/
  knowSet_subset_props : ∀ w : World, knowSet w ⊆ props
  /-- `E_K(w)` is nonempty for every world `w`. -/
  knowSet_nonempty : ∀ w : World, (knowSet w).Nonempty
  /-- `E_K(w)` is closed under finite intersection. -/
  knowSet_inter : ∀ {w : World} {A B : Set World},
    A ∈ knowSet w → B ∈ knowSet w → A ∩ B ∈ knowSet w
  /-- `E_K(w)` is upward closed in `P`. -/
  knowSet_upward : ∀ {w : World} {A B : Set World},
    A ∈ knowSet w → A ⊆ B → B ∈ props → B ∈ knowSet w
  /-- Factivity of knowledge: `A ∈ E_K(w)` implies `w ∈ A`. -/
  knowSet_factive : ∀ {w : World} {A : Set World}, A ∈ knowSet w → w ∈ A
  /-- `E_B(w) ⊆ P` for every world `w`. -/
  belSet_subset_props : ∀ w : World, belSet w ⊆ props
  /-- `E_B(w)` is nonempty for every world `w`. -/
  belSet_nonempty : ∀ w : World, (belSet w).Nonempty
  /-- `E_B(w)` is closed under finite intersection. -/
  belSet_inter : ∀ {w : World} {A B : Set World},
    A ∈ belSet w → B ∈ belSet w → A ∩ B ∈ belSet w
  /-- `E_B(w)` is upward closed in `P`. -/
  belSet_upward : ∀ {w : World} {A B : Set World},
    A ∈ belSet w → A ⊆ B → B ∈ props → B ∈ belSet w
  /-- `E_B(w)` is proper: `∅ ∉ E_B(w)`. -/
  belSet_proper : ∀ w : World, ∅ ∉ belSet w
  /-- Knowledge implies belief: `E_K(w) ⊆ E_B(w)`. -/
  knowSet_subset_belSet : ∀ w : World, knowSet w ⊆ belSet w

namespace Frame

/-- The proposition `KA := {w ∈ W | A ∈ E_K(w)}` saying "`A` is known". -/
@[expose] def knowOp (F : Frame.{u}) (A : Set F.World) : Set F.World :=
  {w : F.World | A ∈ F.knowSet w}

/-- The proposition `BA := {w ∈ W | A ∈ E_B(w)}` saying "`A` is believed". -/
@[expose] def belOp (F : Frame.{u}) (A : Set F.World) : Set F.World :=
  {w : F.World | A ∈ F.belSet w}

/-- `W ∈ E_K(w)` for every world `w` of a frame. -/
theorem univ_mem_knowSet (F : Frame.{u}) (w : F.World) : Set.univ ∈ F.knowSet w := by
  rcases F.knowSet_nonempty w with ⟨A, hA⟩
  exact F.knowSet_upward hA (Set.subset_univ A) F.univ_mem_props

/-- `W ∈ E_B(w)` for every world `w` of a frame. -/
theorem univ_mem_belSet (F : Frame.{u}) (w : F.World) : Set.univ ∈ F.belSet w :=
  F.knowSet_subset_belSet w (F.univ_mem_knowSet w)

end Frame

/-- **Definition 3.10**: A frame-based model `K = (F, g)` consisting of a frame
`F` and a valuation `g : V → P`. -/
structure FrameModel : Type (u + 1) where
  /-- Underlying frame `F`. -/
  frame : Frame.{u}
  /-- Propositional variable assignment `g : ℕ → Pow(W)`. -/
  val : ℕ → Set frame.World
  /-- Every variable is assigned a proposition in `P`. -/
  val_mem : ∀ n : ℕ, val n ∈ frame.props

namespace FrameModel

/-- World-level satisfaction `w ⊨ φ` in a frame-based model `K`
(Definition 3.10). -/
@[expose] def SatisfiesAt (K : FrameModel.{u}) : K.frame.World → Formula → Prop
  | w, .var n => w ∈ K.val n
  | w, .neg φ => ¬ K.SatisfiesAt w φ
  | w, .imp φ ψ => K.SatisfiesAt w φ → K.SatisfiesAt w ψ
  | _, .box φ => ∀ w' : K.frame.World, K.SatisfiesAt w' φ
  | w, .know φ => {w' : K.frame.World | K.SatisfiesAt w' φ} ∈ K.frame.knowSet w
  | w, .bel φ => {w' : K.frame.World | K.SatisfiesAt w' φ} ∈ K.frame.belSet w

/-- The truth set `φ* := {w ∈ W | w ⊨ φ}` of a formula `φ` in `K` (Definition 3.10). -/
def truthSet (K : FrameModel.{u}) (φ : Formula) : Set K.frame.World :=
  {w : K.frame.World | K.SatisfiesAt w φ}

/-- Model satisfaction `K ⊨ φ :⇔ w_T ⊨ φ` (Definition 3.10). -/
def Satisfies (K : FrameModel.{u}) (φ : Formula) : Prop :=
  K.SatisfiesAt K.frame.designated φ

/-- Model satisfaction of a set of formulas `K ⊨ Φ` (Definition 3.10). -/
def SatisfiesSet (K : FrameModel.{u}) (Φ : Set Formula) : Prop :=
  ∀ φ ∈ Φ, K.Satisfies φ

/-- Characterization of frame-based model satisfaction `K ⊨ φ`. -/
theorem satisfies_iff (K : FrameModel.{u}) (φ : Formula) :
    K.Satisfies φ ↔ K.SatisfiesAt K.frame.designated φ :=
  Iff.rfl

/-- Characterization of frame-based set satisfaction `K ⊨ Φ`. -/
theorem satisfiesSet_iff (K : FrameModel.{u}) (Φ : Set Formula) :
    K.SatisfiesSet Φ ↔ ∀ φ ∈ Φ, K.Satisfies φ :=
  Iff.rfl

/-- **Remark 3.11**: Recursive extension of the valuation `g : V → P` to all
formulas `g : Fm → P`. -/
noncomputable def eval (K : FrameModel.{u}) : Formula → Set K.frame.World
  | .var n => K.val n
  | .neg φ => (K.eval φ)ᶜ
  | .imp φ ψ => (K.eval φ)ᶜ ∪ K.eval ψ
  | .box φ => by classical exact if K.eval φ = Set.univ then Set.univ else ∅
  | .know φ => K.frame.knowOp (K.eval φ)
  | .bel φ => K.frame.belOp (K.eval φ)

/-- **Remark 3.11**: The recursive extension `g(φ)` always belongs to `P`. -/
theorem eval_mem_props (K : FrameModel.{u}) (φ : Formula) :
    K.eval φ ∈ K.frame.props := by
  induction φ with
  | var n => exact K.val_mem n
  | neg φ ih => exact K.frame.compl_mem_props ih
  | imp φ ψ ih₁ ih₂ => exact K.frame.union_mem_props (K.frame.compl_mem_props ih₁) ih₂
  | box φ _ =>
    classical
    change (if K.eval φ = Set.univ then Set.univ else ∅) ∈ K.frame.props
    split_ifs
    · exact K.frame.univ_mem_props
    · exact K.frame.empty_mem_props
  | know φ ih => exact K.frame.knowOp_mem_props ih
  | bel φ ih => exact K.frame.belOp_mem_props ih

/-- **Remark 3.11**: Simultaneous induction over all worlds showing
`w ⊨ φ ↔ w ∈ g(φ)`. -/
theorem satisfiesAt_iff_mem_eval (K : FrameModel.{u}) (φ : Formula) (w : K.frame.World) :
    K.SatisfiesAt w φ ↔ w ∈ K.eval φ := by
  induction φ generalizing w with
  | var n => rfl
  | neg φ ih =>
    change ¬ K.SatisfiesAt w φ ↔ w ∈ (K.eval φ)ᶜ
    rw [ih w, Set.mem_compl_iff]
  | imp φ ψ ih₁ ih₂ =>
    change (K.SatisfiesAt w φ → K.SatisfiesAt w ψ) ↔ w ∈ (K.eval φ)ᶜ ∪ K.eval ψ
    rw [ih₁ w, ih₂ w, Set.mem_union, Set.mem_compl_iff]
    tauto
  | box φ ih =>
    classical
    change (∀ w', K.SatisfiesAt w' φ) ↔
      w ∈ (if K.eval φ = Set.univ then Set.univ else (∅ : Set K.frame.World))
    have hall : (∀ w', K.SatisfiesAt w' φ) ↔ K.eval φ = Set.univ := by
      simp_rw [ih]
      exact Set.eq_univ_iff_forall.symm
    rw [hall]
    split_ifs with h
    · exact iff_of_true h (Set.mem_univ w)
    · exact iff_of_false h (Set.notMem_empty w)
  | know φ ih =>
    change {w' | K.SatisfiesAt w' φ} ∈ K.frame.knowSet w ↔ K.eval φ ∈ K.frame.knowSet w
    have hset : {w' | K.SatisfiesAt w' φ} = K.eval φ := Set.ext fun w' => ih w'
    rw [hset]
  | bel φ ih =>
    change {w' | K.SatisfiesAt w' φ} ∈ K.frame.belSet w ↔ K.eval φ ∈ K.frame.belSet w
    have hset : {w' | K.SatisfiesAt w' φ} = K.eval φ := Set.ext fun w' => ih w'
    rw [hset]

/-- **Remark 3.11**: `g(φ) = {w ∈ W | w ⊨ φ} = φ*`. -/
theorem eval_eq_truthSet (K : FrameModel.{u}) (φ : Formula) :
    K.eval φ = K.truthSet φ :=
  Set.ext fun w => (K.satisfiesAt_iff_mem_eval φ w).symm

/-- **Remark 3.11**: Every formula's truth set `φ*` belongs to `P`. -/
theorem truthSet_mem_props (K : FrameModel.{u}) (φ : Formula) :
    K.truthSet φ ∈ K.frame.props := by
  rw [← K.eval_eq_truthSet φ]
  exact K.eval_mem_props φ

end FrameModel

/-- **Definition 3.10**: Frame-based logical consequence `Φ ⊩_f φ` across
frame-based models in universe `u`. -/
def FrameConseq (Φ : Set Formula) (φ : Formula) : Prop :=
  ∀ K : FrameModel.{u}, K.SatisfiesSet Φ → K.Satisfies φ

/-- Characterization of frame-based logical consequence `Φ ⊩_f φ`. -/
theorem frameConseq_iff {Φ : Set Formula} {φ : Formula} :
    FrameConseq.{u} Φ φ ↔ ∀ K : FrameModel.{u}, K.SatisfiesSet Φ → K.Satisfies φ :=
  Iff.rfl

/-! ### Stone Representation of Algebraic Models (Theorem 3.13) -/

namespace Model

/-- Stone map `m⁺ := {w ∈ W | m ∈ w}` sending an algebraic proposition `m` to the set of
ultrafilters containing it (proof of Theorem 3.13, `main.tex:361`). -/
def stoneSet (M : Model.{u}) (m : M.Carrier) : Set (BoolUltrafilter M.Carrier) :=
  {U : BoolUltrafilter M.Carrier | m ∈ U}

@[simp]
theorem mem_stoneSet {M : Model.{u}} {m : M.Carrier} {U : BoolUltrafilter M.Carrier} :
    U ∈ M.stoneSet m ↔ m ∈ U :=
  Iff.rfl

/-- `m⁺ ⊆ m'⁺ ↔ m ≤ m'` (from Fact 3.3(ii)). -/
theorem stoneSet_subset_iff (M : Model.{u}) {m m' : M.Carrier} :
    M.stoneSet m ⊆ M.stoneSet m' ↔ m ≤ m' :=
  le_iff_forall_ultrafilter.symm

/-- Injectivity of the Stone map `m ↦ m⁺`. -/
theorem stoneSet_injective (M : Model.{u}) : Function.Injective M.stoneSet := by
  intro m m' heq
  apply le_antisymm
  · exact (M.stoneSet_subset_iff).mp (le_of_eq heq)
  · exact (M.stoneSet_subset_iff).mp (le_of_eq heq.symm)

/-- `m⁺ ∩ m'⁺ = (m ∧ m')⁺` (`main.tex:377`). -/
theorem stoneSet_inf (M : Model.{u}) (m m' : M.Carrier) :
    M.stoneSet m ∩ M.stoneSet m' = M.stoneSet (m ⊓ m') := by
  ext U
  simp [BoolUltrafilter.inf_mem_iff]

/-- `m⁺ ∪ m'⁺ = (m ∨ m')⁺` (`main.tex:378`). -/
theorem stoneSet_sup (M : Model.{u}) (m m' : M.Carrier) :
    M.stoneSet m ∪ M.stoneSet m' = M.stoneSet (m ⊔ m') := by
  ext U
  simp [BoolUltrafilter.sup_mem_iff]

/-- `(m⁺)ᶜ = (¬m)⁺` (`main.tex:379`). -/
theorem stoneSet_compl (M : Model.{u}) (m : M.Carrier) :
    (M.stoneSet m)ᶜ = M.stoneSet mᶜ := by
  ext U
  simp [BoolUltrafilter.compl_mem_iff]

/-- `W = 1⁺` (`main.tex:382`). -/
theorem stoneSet_top (M : Model.{u}) :
    (Set.univ : Set (BoolUltrafilter M.Carrier)) = M.stoneSet ⊤ := by
  ext U
  simp

/-- `∅ = 0⁺` (`main.tex:383`). -/
theorem stoneSet_bot (M : Model.{u}) :
    (∅ : Set (BoolUltrafilter M.Carrier)) = M.stoneSet ⊥ := by
  ext U
  simp

/-- Frame associated with an algebraic model `M` via ultrafilter Stone representation
(proof of Theorem 3.13, `main.tex:359-386`). -/
@[expose] def toFrame (M : Model.{u}) : Frame.{u} where
  World := BoolUltrafilter M.Carrier
  designated := M.trueFilter
  props := Set.range M.stoneSet
  knowSet w := M.stoneSet '' M.knowSet w
  belSet w := M.stoneSet '' M.belSet w
  empty_mem_props := ⟨⊥, M.stoneSet_bot.symm⟩
  univ_mem_props := ⟨⊤, M.stoneSet_top.symm⟩
  inter_mem_props := by
    rintro _ _ ⟨m, rfl⟩ ⟨m', rfl⟩
    exact ⟨m ⊓ m', (M.stoneSet_inf m m').symm⟩
  union_mem_props := by
    rintro _ _ ⟨m, rfl⟩ ⟨m', rfl⟩
    exact ⟨m ⊔ m', (M.stoneSet_sup m m').symm⟩
  compl_mem_props := by
    rintro _ ⟨m, rfl⟩
    exact ⟨mᶜ, (M.stoneSet_compl m).symm⟩
  knowOp_mem_props := by
    rintro _ ⟨m, rfl⟩
    refine ⟨M.knowOp m, ?_⟩
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_image, mem_stoneSet, mem_knowSet]
    constructor
    · intro hKm
      exact ⟨m, hKm, rfl⟩
    · rintro ⟨m', hKm', heq⟩
      rwa [← M.stoneSet_injective heq]
  belOp_mem_props := by
    rintro _ ⟨m, rfl⟩
    refine ⟨M.belOp m, ?_⟩
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_image, mem_stoneSet, mem_belSet]
    constructor
    · intro hBm
      exact ⟨m, hBm, rfl⟩
    · rintro ⟨m', hBm', heq⟩
      rwa [← M.stoneSet_injective heq]
  knowSet_subset_props := by
    rintro _ _ ⟨m, _, rfl⟩
    exact ⟨m, rfl⟩
  knowSet_nonempty := fun w =>
    ⟨M.stoneSet ⊤, ⊤, M.mem_knowSet.mpr (M.mem_knowFilter.mp (M.knowFilter w).top_mem), rfl⟩
  knowSet_inter := by
    rintro w _ _ ⟨m, hm, rfl⟩ ⟨m', hm', rfl⟩
    have hmF : m ∈ M.knowFilter w := M.mem_knowFilter.mpr (M.mem_knowSet.mp hm)
    have hm'F : m' ∈ M.knowFilter w := M.mem_knowFilter.mpr (M.mem_knowSet.mp hm')
    have hinf : m ⊓ m' ∈ M.knowSet w :=
      M.mem_knowSet.mpr (M.mem_knowFilter.mp (Order.PFilter.inf_mem hmF hm'F))
    exact ⟨m ⊓ m', hinf, (M.stoneSet_inf m m').symm⟩
  knowSet_upward := by
    rintro w _ _ ⟨m, hm, rfl⟩ hsub ⟨m', rfl⟩
    have hle : m ≤ m' := (M.stoneSet_subset_iff).mp hsub
    have hmF : m ∈ M.knowFilter w := M.mem_knowFilter.mpr (M.mem_knowSet.mp hm)
    have hm' : m' ∈ M.knowSet w :=
      M.mem_knowSet.mpr (M.mem_knowFilter.mp ((M.knowFilter w).mem_of_le hle hmF))
    exact ⟨m', hm', rfl⟩
  knowSet_factive := by
    rintro w _ ⟨m, hm, rfl⟩
    exact M.knowSet_subset_self w (M.mem_knowSet.mp hm)
  belSet_subset_props := by
    rintro _ _ ⟨m, _, rfl⟩
    exact ⟨m, rfl⟩
  belSet_nonempty := fun w =>
    ⟨M.stoneSet ⊤, ⊤, M.mem_belSet.mpr (M.mem_belFilter.mp (M.belFilter w).top_mem), rfl⟩
  belSet_inter := by
    rintro w _ _ ⟨m, hm, rfl⟩ ⟨m', hm', rfl⟩
    have hmF : m ∈ M.belFilter w := M.mem_belFilter.mpr (M.mem_belSet.mp hm)
    have hm'F : m' ∈ M.belFilter w := M.mem_belFilter.mpr (M.mem_belSet.mp hm')
    have hinf : m ⊓ m' ∈ M.belSet w :=
      M.mem_belSet.mpr (M.mem_belFilter.mp (Order.PFilter.inf_mem hmF hm'F))
    exact ⟨m ⊓ m', hinf, (M.stoneSet_inf m m').symm⟩
  belSet_upward := by
    rintro w _ _ ⟨m, hm, rfl⟩ hsub ⟨m', rfl⟩
    have hle : m ≤ m' := (M.stoneSet_subset_iff).mp hsub
    have hmF : m ∈ M.belFilter w := M.mem_belFilter.mpr (M.mem_belSet.mp hm)
    have hm' : m' ∈ M.belSet w :=
      M.mem_belSet.mpr (M.mem_belFilter.mp ((M.belFilter w).mem_of_le hle hmF))
    exact ⟨m', hm', rfl⟩
  belSet_proper := by
    rintro w ⟨m, hm, heq⟩
    have hmbot : m = ⊥ := M.stoneSet_injective (heq.trans M.stoneSet_bot)
    rw [hmbot] at hm
    exact M.belSet_proper w (M.mem_belSet.mp hm)
  knowSet_subset_belSet := by
    rintro w _ ⟨m, hm, rfl⟩
    exact ⟨m, M.mem_belSet.mpr (M.knowSet_subset_belSet w (M.mem_knowSet.mp hm)), rfl⟩

/-- `K(m⁺) = (Km)⁺` (`main.tex:380`). -/
theorem stoneSet_know (M : Model.{u}) (m : M.Carrier) :
    M.toFrame.knowOp (M.stoneSet m) = M.stoneSet (M.knowOp m) := by
  refine Set.ext fun (w : BoolUltrafilter M.Carrier) => ?_
  change M.stoneSet m ∈ M.stoneSet '' M.knowSet w ↔ M.knowOp m ∈ w
  constructor
  · rintro ⟨m', hm', heq⟩
    have hEq := M.stoneSet_injective heq
    rw [← hEq]
    exact M.mem_knowSet.mp hm'
  · intro hKm
    exact ⟨m, M.mem_knowSet.mpr hKm, rfl⟩

/-- `B(m⁺) = (Bm)⁺` (`main.tex:381`). -/
theorem stoneSet_bel (M : Model.{u}) (m : M.Carrier) :
    M.toFrame.belOp (M.stoneSet m) = M.stoneSet (M.belOp m) := by
  refine Set.ext fun (w : BoolUltrafilter M.Carrier) => ?_
  change M.stoneSet m ∈ M.stoneSet '' M.belSet w ↔ M.belOp m ∈ w
  constructor
  · rintro ⟨m', hm', heq⟩
    have hEq := M.stoneSet_injective heq
    rw [← hEq]
    exact M.mem_belSet.mp hm'
  · intro hBm
    exact ⟨m, M.mem_belSet.mpr hBm, rfl⟩

/-- Frame-based model `(F, g)` associated with an algebraic interpretation `(M, γ)`, with
`g(x) := γ(x)⁺` (proof of Theorem 3.13, `main.tex:386`). -/
@[expose] def toFrameModel (M : Model.{u}) (γ : ℕ → M.Carrier) : FrameModel.{u} where
  frame := M.toFrame
  val n := M.stoneSet (γ n)
  val_mem n := ⟨γ n, rfl⟩

/-- Inductive identity `g(φ) = γ(φ)⁺` for the Stone frame model (`main.tex:388`). -/
theorem toFrameModel_eval (M : Model.{u}) (γ : ℕ → M.Carrier) (φ : Formula) :
    (M.toFrameModel γ).eval φ = M.stoneSet (M.eval γ φ) := by
  induction φ with
  | var n => rfl
  | neg φ ih =>
    refine Set.ext fun (w : BoolUltrafilter M.Carrier) => ?_
    change w ∉ (M.toFrameModel γ).eval φ ↔ w ∈ M.stoneSet (M.eval γ φ)ᶜ
    rw [ih, Model.mem_stoneSet, BoolUltrafilter.compl_mem_iff]
    rfl
  | imp φ ψ ih₁ ih₂ =>
    refine Set.ext fun (w : BoolUltrafilter M.Carrier) => ?_
    change (w ∉ (M.toFrameModel γ).eval φ ∨ w ∈ (M.toFrameModel γ).eval ψ) ↔
      w ∈ M.stoneSet (M.eval γ φ ⇨ M.eval γ ψ)
    rw [ih₁, ih₂, Model.mem_stoneSet, BoolUltrafilter.himp_mem_iff, imp_iff_not_or]
    rfl
  | box φ ih =>
    classical
    refine Set.ext fun (w : BoolUltrafilter M.Carrier) => ?_
    change w ∈ (if (M.toFrameModel γ).eval φ = Set.univ then Set.univ else ∅) ↔
      w ∈ M.stoneSet (M.boxOp (M.eval γ φ))
    have heq : ((M.toFrameModel γ).eval φ = Set.univ) ↔ M.eval γ φ = ⊤ := by
      rw [ih]
      constructor
      · intro h
        exact M.stoneSet_injective (h.trans M.stoneSet_top)
      · intro h
        rw [h]
        exact M.stoneSet_top.symm
    by_cases htop : M.eval γ φ = ⊤
    · have huniv : (M.toFrameModel γ).eval φ = Set.univ := heq.mpr htop
      simp [huniv, htop, M.boxOp_top]
    · have hne : (M.toFrameModel γ).eval φ ≠ Set.univ := fun h => htop (heq.mp h)
      simp [hne, M.boxOp_eq_bot_of_ne_top htop]
  | know φ ih =>
    have h : ((M.toFrameModel γ).eval (.know φ) : Set (BoolUltrafilter M.Carrier)) =
        M.toFrame.knowOp ((M.toFrameModel γ).eval φ) := rfl
    rw [h, ih, M.stoneSet_know, Model.eval_know]
  | bel φ ih =>
    have h : ((M.toFrameModel γ).eval (.bel φ) : Set (BoolUltrafilter M.Carrier)) =
        M.toFrame.belOp ((M.toFrameModel γ).eval φ) := rfl
    rw [h, ih, M.stoneSet_bel, Model.eval_bel]

/-- The Stone frame model `(F, g)` satisfies exactly the same formulas as `(M, γ)`
(`main.tex:396`). -/
theorem satisfies_iff_toFrameModel (M : Model.{u}) (γ : ℕ → M.Carrier) (φ : Formula) :
    M.Satisfies γ φ ↔ (M.toFrameModel γ).Satisfies φ := by
  rw [Model.satisfies_iff, FrameModel.satisfies_iff,
    (M.toFrameModel γ).satisfiesAt_iff_mem_eval, M.toFrameModel_eval]
  rfl

end Model

/-- **Theorem 3.13**: For every algebraic model `M` and every assignment
`γ : V → M`, there exists a frame-based model `K = (F, g)` such that
`(M, γ) ⊨ φ ↔ K ⊨ φ` for all formulas `φ`. -/
theorem exists_frameModel_equiv (M : Model.{u}) (γ : ℕ → M.Carrier) :
    ∃ K : FrameModel.{u}, ∀ φ : Formula, M.Satisfies γ φ ↔ K.Satisfies φ :=
  ⟨M.toFrameModel γ, M.satisfies_iff_toFrameModel γ⟩

/-- **Corollary 3.14 (`\label{1300}`, Frame Completeness)**: `S5BKE` is complete with respect to
frame-based semantics: `Φ ⊩_f φ` implies `Φ ⊢ φ`. -/
theorem frame_completeness {Φ : Set Formula} {φ : Formula} (h : FrameConseq.{u} Φ φ) :
    Derivable Φ φ := by
  apply completeness.{u}
  rw [semConseq_iff]
  intro M γ hΦ
  rcases exists_frameModel_equiv M γ with ⟨K, hequiv⟩
  rw [Model.satisfiesSet_iff] at hΦ
  have hKΦ : K.SatisfiesSet Φ :=
    (FrameModel.satisfiesSet_iff K Φ).mpr fun ψ hψ => (hequiv ψ).mp (hΦ ψ hψ)
  exact (hequiv φ).mpr ((frameConseq_iff.mp h) K hKΦ)

/-! ### Algebraic Model Induced by a Frame and Frame Soundness -/

namespace Frame

/-- Elements of the Boolean algebra `P` of propositions of a frame `F`. -/
@[ext]
structure PropElem (F : Frame.{u}) : Type u where
  /-- Underlying subset of worlds. -/
  val : Set F.World
  /-- Proof that `val` is a proposition in `F.props`. -/
  mem : val ∈ F.props

/-- The Boolean algebra structure on the propositions `P` of a frame `F`. -/
instance instBooleanAlgebraPropElem (F : Frame.{u}) : BooleanAlgebra (PropElem F) where
  le A B := A.val ⊆ B.val
  lt A B := A.val ⊂ B.val
  sup A B := ⟨A.val ∪ B.val, F.union_mem_props A.mem B.mem⟩
  inf A B := ⟨A.val ∩ B.val, F.inter_mem_props A.mem B.mem⟩
  compl A := ⟨A.valᶜ, F.compl_mem_props A.mem⟩
  sdiff A B := ⟨A.val \ B.val, F.inter_mem_props A.mem (F.compl_mem_props B.mem)⟩
  himp A B := ⟨A.valᶜ ∪ B.val, F.union_mem_props (F.compl_mem_props A.mem) B.mem⟩
  top := ⟨Set.univ, F.univ_mem_props⟩
  bot := ⟨∅, F.empty_mem_props⟩
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  lt_iff_le_not_ge _ _ := Set.ssubset_iff_subset_ne.trans
    (by constructor <;> intro h; · exact ⟨h.1, fun hba => h.2 (Set.Subset.antisymm h.1 hba)⟩
        · exact ⟨h.1, fun heq => h.2 (heq ▸ Set.Subset.rfl)⟩)
  le_antisymm _ _ h₁ h₂ := PropElem.ext (Set.Subset.antisymm h₁ h₂)
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ := Set.union_subset
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter
  le_sup_inf _ _ _ := by
    intro w hw
    rcases hw with ⟨hw₁, hw₂⟩
    rcases hw₁ with h | h
    · exact Or.inl h
    · rcases hw₂ with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨h, h'⟩
  inf_compl_le_bot _ _ h := h.2 h.1
  top_le_sup_compl _ w _ := Classical.em (w ∈ _)
  le_top _ := Set.subset_univ _
  bot_le _ := Set.empty_subset _
  sdiff_eq _ _ := PropElem.ext rfl
  himp_eq _ _ := PropElem.ext (Set.union_comm _ _)

private lemma PropElem.le_iff {F : Frame.{u}} {A B : PropElem F} :
    A ≤ B ↔ A.val ⊆ B.val :=
  Iff.rfl

private lemma PropElem.val_top (F : Frame.{u}) : (⊤ : PropElem F).val = Set.univ := rfl

private lemma PropElem.val_bot (F : Frame.{u}) : (⊥ : PropElem F).val = ∅ := rfl

private lemma PropElem.val_compl {F : Frame.{u}} (A : PropElem F) :
    Aᶜ.val = A.valᶜ :=
  rfl

private lemma PropElem.val_himp {F : Frame.{u}} (A B : PropElem F) :
    (A ⇨ B).val = A.valᶜ ∪ B.val :=
  rfl

/-- The algebraic model induced by a frame `F` on its Boolean algebra `P` of propositions, with
designated ultrafilter `{A ∈ P | w_T ∈ A}`. -/
@[expose] noncomputable def toModel (F : Frame.{u}) : Model.{u} where
  Carrier := PropElem F
  boolAlg := instBooleanAlgebraPropElem F
  trueFilter :=
    let S : Set (PropElem F) := {A | F.designated ∈ A.val}
    have hS : Order.IsPFilter S :=
      Order.IsPFilter.of_def
        ⟨⊤, Set.mem_univ F.designated⟩
        (fun A hA B hB => ⟨A ⊓ B, ⟨hA, hB⟩, inf_le_left, inf_le_right⟩)
        (fun hAB hA => hAB hA)
    BoolUltrafilter.ofMemOrComplMem hS.toPFilter
      (fun h => h)
      (fun A => by
        by_cases h : F.designated ∈ A.val
        · exact Or.inl h
        · exact Or.inr h)
  boxOp A := by classical exact if A = ⊤ then ⊤ else ⊥
  belOp A := ⟨F.belOp A.val, F.belOp_mem_props A.mem⟩
  knowOp A := ⟨F.knowOp A.val, F.knowOp_mem_props A.mem⟩
  boxOp_top := by classical simp
  boxOp_eq_bot_of_ne_top := fun h => by classical simp [h]
  knowSet_isPFilter := fun U => by
    refine Order.IsPFilter.of_def ?_ ?_ ?_
    · refine ⟨⊤, ?_⟩
      have hKtop : (⟨F.knowOp (⊤ : PropElem F).val, F.knowOp_mem_props (⊤ : PropElem F).mem⟩ :
          PropElem F) = ⊤ := by
        apply PropElem.ext
        ext w
        exact iff_of_true (F.univ_mem_knowSet w) (Set.mem_univ w)
      change (⟨F.knowOp (⊤ : PropElem F).val, F.knowOp_mem_props (⊤ : PropElem F).mem⟩ :
        PropElem F) ∈ U
      rw [hKtop]
      exact U.top_mem
    · intro A hA B hB
      refine ⟨A ⊓ B, ?_, inf_le_left, inf_le_right⟩
      have hKinf :
          (⟨F.knowOp A.val, F.knowOp_mem_props A.mem⟩ : PropElem F) ⊓
            ⟨F.knowOp B.val, F.knowOp_mem_props B.mem⟩ ≤
          ⟨F.knowOp (A ⊓ B).val, F.knowOp_mem_props (A ⊓ B).mem⟩ :=
        PropElem.le_iff.mpr fun _ ⟨hwA, hwB⟩ => F.knowSet_inter hwA hwB
      exact U.mem_of_le hKinf (U.inf_mem_iff.mpr ⟨hA, hB⟩)
    · intro A B hAB hA
      have hKle :
          (⟨F.knowOp A.val, F.knowOp_mem_props A.mem⟩ : PropElem F) ≤
            ⟨F.knowOp B.val, F.knowOp_mem_props B.mem⟩ :=
        PropElem.le_iff.mpr fun _ hwA => F.knowSet_upward hwA hAB B.mem
      exact U.mem_of_le hKle hA
  belSet_isPFilter := fun U => by
    refine Order.IsPFilter.of_def ?_ ?_ ?_
    · refine ⟨⊤, ?_⟩
      have hBtop : (⟨F.belOp (⊤ : PropElem F).val, F.belOp_mem_props (⊤ : PropElem F).mem⟩ :
          PropElem F) = ⊤ := by
        apply PropElem.ext
        ext w
        exact iff_of_true (F.univ_mem_belSet w) (Set.mem_univ w)
      change (⟨F.belOp (⊤ : PropElem F).val, F.belOp_mem_props (⊤ : PropElem F).mem⟩ :
        PropElem F) ∈ U
      rw [hBtop]
      exact U.top_mem
    · intro A hA B hB
      refine ⟨A ⊓ B, ?_, inf_le_left, inf_le_right⟩
      have hBinf :
          (⟨F.belOp A.val, F.belOp_mem_props A.mem⟩ : PropElem F) ⊓
            ⟨F.belOp B.val, F.belOp_mem_props B.mem⟩ ≤
          ⟨F.belOp (A ⊓ B).val, F.belOp_mem_props (A ⊓ B).mem⟩ :=
        PropElem.le_iff.mpr fun _ ⟨hwA, hwB⟩ => F.belSet_inter hwA hwB
      exact U.mem_of_le hBinf (U.inf_mem_iff.mpr ⟨hA, hB⟩)
    · intro A B hAB hA
      have hBle :
          (⟨F.belOp A.val, F.belOp_mem_props A.mem⟩ : PropElem F) ≤
            ⟨F.belOp B.val, F.belOp_mem_props B.mem⟩ :=
        PropElem.le_iff.mpr fun _ hwA => F.belSet_upward hwA hAB B.mem
      exact U.mem_of_le hBle hA
  belSet_proper := fun U hbot => by
    have hBbot : (⟨F.belOp (⊥ : PropElem F).val, F.belOp_mem_props (⊥ : PropElem F).mem⟩ :
        PropElem F) = ⊥ := by
      apply PropElem.ext
      ext w
      exact iff_of_false (F.belSet_proper w) (Set.notMem_empty w)
    change (⟨F.belOp (⊥ : PropElem F).val, F.belOp_mem_props (⊥ : PropElem F).mem⟩ :
      PropElem F) ∈ U at hbot
    rw [hBbot] at hbot
    exact U.bot_notMem hbot
  knowSet_subset_self := fun U A hA => by
    have hle : (⟨F.knowOp A.val, F.knowOp_mem_props A.mem⟩ : PropElem F) ≤ A :=
      PropElem.le_iff.mpr fun _ hwA => F.knowSet_factive hwA
    exact U.mem_of_le hle hA
  knowSet_subset_belSet := fun U A hA => by
    have hle : (⟨F.knowOp A.val, F.knowOp_mem_props A.mem⟩ : PropElem F) ≤
        ⟨F.belOp A.val, F.belOp_mem_props A.mem⟩ :=
      PropElem.le_iff.mpr fun w hwA => F.knowSet_subset_belSet w hwA
    exact U.mem_of_le hle hA

/-- Membership in the designated ultrafilter of `F.toModel` is membership of `F.designated`. -/
theorem mem_toModel_trueFilter {F : Frame.{u}} {A : PropElem F} :
    (A : F.toModel.Carrier) ∈ F.toModel.trueFilter ↔ F.designated ∈ A.val :=
  BoolUltrafilter.mem_ofMemOrComplMem _ _ _

end Frame

/-- Every frame-based model `K` has an equivalent algebraic interpretation on `K.frame.toModel`. -/
theorem FrameModel.exists_model_equiv (K : FrameModel.{u}) :
    ∃ (M : Model.{u}) (γ : ℕ → M.Carrier), ∀ φ : Formula, K.Satisfies φ ↔ M.Satisfies γ φ := by
  let γ : ℕ → K.frame.toModel.Carrier := fun n => ⟨K.val n, K.val_mem n⟩
  have heval : ∀ φ : Formula,
      ((K.frame.toModel.eval γ φ : Frame.PropElem K.frame).val) = K.eval φ := by
    intro φ
    induction φ with
    | var n => rfl
    | neg φ ih =>
      have h : (K.frame.toModel.eval γ (.neg φ) : Frame.PropElem K.frame).val =
          ((K.frame.toModel.eval γ φ : Frame.PropElem K.frame).val)ᶜ := rfl
      rw [h, ih]
      rfl
    | imp φ ψ ih₁ ih₂ =>
      have h : (K.frame.toModel.eval γ (.imp φ ψ) : Frame.PropElem K.frame).val =
          ((K.frame.toModel.eval γ φ : Frame.PropElem K.frame).val)ᶜ ∪
            (K.frame.toModel.eval γ ψ : Frame.PropElem K.frame).val := rfl
      rw [h, ih₁, ih₂]
      rfl
    | box φ ih =>
      classical
      have h : (K.frame.toModel.eval γ (.box φ) : Frame.PropElem K.frame).val =
          (if (K.frame.toModel.eval γ φ : Frame.PropElem K.frame) = ⊤
            then (⊤ : Frame.PropElem K.frame) else ⊥).val := rfl
      rw [h]
      change (if (K.frame.toModel.eval γ φ : Frame.PropElem K.frame) = ⊤
          then (⊤ : Frame.PropElem K.frame) else ⊥).val =
        if K.eval φ = Set.univ then Set.univ else ∅
      have heq : ((K.frame.toModel.eval γ φ : Frame.PropElem K.frame) = ⊤) ↔
          (K.eval φ = Set.univ) := by
        rw [← ih]
        exact ⟨fun h => congrArg Frame.PropElem.val h, fun h => Frame.PropElem.ext h⟩
      split_ifs with h₁ h₂ h₃
      · exact Frame.PropElem.val_top K.frame
      · exact False.elim (h₂ (heq.mp h₁))
      · exact False.elim (h₁ (heq.mpr h₃))
      · exact Frame.PropElem.val_bot K.frame
    | know φ ih =>
      have h : (K.frame.toModel.eval γ (.know φ) : Frame.PropElem K.frame).val =
          K.frame.knowOp (K.frame.toModel.eval γ φ : Frame.PropElem K.frame).val := rfl
      rw [h, ih]
      rfl
    | bel φ ih =>
      have h : (K.frame.toModel.eval γ (.bel φ) : Frame.PropElem K.frame).val =
          K.frame.belOp (K.frame.toModel.eval γ φ : Frame.PropElem K.frame).val := rfl
      rw [h, ih]
      rfl
  refine ⟨K.frame.toModel, γ, fun φ => ?_⟩
  rw [FrameModel.satisfies_iff, K.satisfiesAt_iff_mem_eval, Model.satisfies_iff, ← heval φ]
  exact Frame.mem_toModel_trueFilter.symm

/-- Soundness of `S5BKE` with respect to frame-based semantics: `Φ ⊢ φ` implies `Φ ⊩_f φ`. -/
theorem frame_soundness {Φ : Set Formula} {φ : Formula} (h : Derivable Φ φ) :
    FrameConseq.{u} Φ φ := by
  rw [frameConseq_iff]
  intro K hKΦ
  rcases K.exists_model_equiv with ⟨M, γ, hequiv⟩
  rw [FrameModel.satisfiesSet_iff] at hKΦ
  have hMΦ : M.SatisfiesSet γ Φ :=
    (Model.satisfiesSet_iff M γ Φ).mpr fun ψ hψ => (hequiv ψ).mp (hKΦ ψ hψ)
  exact (hequiv φ).mpr ((semConseq_iff.mp (soundness.{u} h)) M γ hMΦ)

/-- Soundness and completeness of `S5BKE` with respect to frame-based semantics:
`Φ ⊢ φ ↔ Φ ⊩_f φ`. -/
theorem derivable_iff_frameConseq {Φ : Set Formula} {φ : Formula} :
    Derivable Φ φ ↔ FrameConseq.{u} Φ φ :=
  ⟨frame_soundness, frame_completeness⟩

/-! ### Non-Collapsing Introspective Knowledge Witness (Remark 3.12) -/

/-- A concrete 3-world frame on `Fin 3` with partition `{{0, 1}, {2}}` for knowledge and fallible
belief at the designated world `0`. Witnesses non-vacuity of `Frame` and `Model`, strict separation
of `□`, `K`, `B`, and truth, and Remark 3.12. -/
@[expose] def introspectiveFrame : Frame where
  World := Fin 3
  designated := 0
  props := Set.univ
  knowSet w :=
    if w = 2 then {A : Set (Fin 3) | (2 : Fin 3) ∈ A}
    else {A : Set (Fin 3) | (0 : Fin 3) ∈ A ∧ (1 : Fin 3) ∈ A}
  belSet w :=
    if w = 0 then {A : Set (Fin 3) | (1 : Fin 3) ∈ A}
    else if w = 2 then {A : Set (Fin 3) | (2 : Fin 3) ∈ A}
    else {A : Set (Fin 3) | (0 : Fin 3) ∈ A ∧ (1 : Fin 3) ∈ A}
  empty_mem_props := Set.mem_univ _
  univ_mem_props := Set.mem_univ _
  inter_mem_props _ _ := Set.mem_univ _
  union_mem_props _ _ := Set.mem_univ _
  compl_mem_props _ := Set.mem_univ _
  knowOp_mem_props _ := Set.mem_univ _
  belOp_mem_props _ := Set.mem_univ _
  knowSet_subset_props _ _ _ := Set.mem_univ _
  knowSet_nonempty w := by
    refine ⟨Set.univ, ?_⟩
    split_ifs <;> simp
  knowSet_inter {w A B} hA hB := by
    split_ifs at hA hB ⊢
    · exact ⟨hA, hB⟩
    · exact ⟨⟨hA.1, hB.1⟩, ⟨hA.2, hB.2⟩⟩
  knowSet_upward {w A B} hA hAB _ := by
    split_ifs at hA ⊢
    · exact hAB hA
    · exact ⟨hAB hA.1, hAB hA.2⟩
  knowSet_factive {w A} hA := by
    match w with
    | ⟨0, _⟩ => exact hA.1
    | ⟨1, _⟩ => exact hA.2
    | ⟨2, _⟩ => exact hA
  belSet_subset_props _ _ _ := Set.mem_univ _
  belSet_nonempty w := by
    refine ⟨Set.univ, ?_⟩
    split_ifs <;> simp
  belSet_inter {w A B} hA hB := by
    split_ifs at hA hB ⊢
    · exact ⟨hA, hB⟩
    · exact ⟨hA, hB⟩
    · exact ⟨⟨hA.1, hB.1⟩, ⟨hA.2, hB.2⟩⟩
  belSet_upward {w A B} hA hAB _ := by
    split_ifs at hA ⊢
    · exact hAB hA
    · exact hAB hA
    · exact ⟨hAB hA.1, hAB hA.2⟩
  belSet_proper w h := by
    match w with
    | ⟨0, _⟩ => exact h
    | ⟨1, _⟩ => exact h.1
    | ⟨2, _⟩ => exact h
  knowSet_subset_belSet w A hA := by
    match w with
    | ⟨0, _⟩ => exact hA.2
    | ⟨1, _⟩ => exact hA
    | ⟨2, _⟩ => exact hA

/-- Frame-based model over `introspectiveFrame` assigning `x_0 ↦ {0, 1}`, `x_1 ↦ {0}`,
and `x_2 ↦ {1}`. -/
@[expose] def introspectiveFrameModel : FrameModel where
  frame := introspectiveFrame
  val
    | 0 => {(0 : Fin 3), (1 : Fin 3)}
    | 1 => {(0 : Fin 3)}
    | 2 => {(1 : Fin 3)}
    | _ => ∅
  val_mem _ := Set.mem_univ _

/-- **Remark 3.12**: `introspectiveFrameModel` satisfies positive and negative
introspection of knowledge (`Kφ → KKφ` and `¬Kφ → K¬Kφ`) at every world, while knowledge does
not collapse into evidence (`K x_0` holds at `w_T` whereas `□ x_0` fails). -/
theorem introspective_non_collapse :
    (∀ (w : introspectiveFrameModel.frame.World) (φ : Formula),
      introspectiveFrameModel.SatisfiesAt w (.imp (.know φ) (.know (.know φ)))) ∧
    (∀ (w : introspectiveFrameModel.frame.World) (φ : Formula),
      introspectiveFrameModel.SatisfiesAt w
        (.imp (.neg (.know φ)) (.know (.neg (.know φ))))) ∧
    introspectiveFrameModel.Satisfies (.know (.var 0)) ∧
    ¬ introspectiveFrameModel.Satisfies (.box (.var 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w φ hK
    match w with
    | ⟨0, _⟩ => exact ⟨hK, hK⟩
    | ⟨1, _⟩ => exact ⟨hK, hK⟩
    | ⟨2, _⟩ => exact hK
  · intro w φ hnotK
    match w with
    | ⟨0, _⟩ => exact ⟨hnotK, hnotK⟩
    | ⟨1, _⟩ => exact ⟨hnotK, hnotK⟩
    | ⟨2, _⟩ => exact hnotK
  · change (0 : Fin 3) ∈ ({(0 : Fin 3), 1} : Set (Fin 3)) ∧
      (1 : Fin 3) ∈ ({(0 : Fin 3), 1} : Set (Fin 3))
    simp
  · intro hbox
    have h2 : (2 : Fin 3) ∈ ({(0 : Fin 3), 1} : Set (Fin 3)) := hbox (2 : Fin 3)
    simp at h2

/-- **Remark 3.12**: Knowledge does not imply evidence in `S5BKE`:
`K x_0 → □ x_0` is not provable. -/
theorem not_provable_know_imp_box :
    ¬ Provable (.imp (.know (.var 0)) (.box (.var 0))) := by
  intro hthm
  have hcons := frame_soundness hthm
  have hsat : introspectiveFrameModel.Satisfies (.imp (.know (.var 0)) (.box (.var 0))) :=
    (frameConseq_iff.mp hcons) introspectiveFrameModel
      ((FrameModel.satisfiesSet_iff _ _).mpr fun _ h => False.elim h)
  rcases introspective_non_collapse with ⟨_, _, hK, hnotBox⟩
  exact hnotBox (hsat hK)

/-- Concrete non-degenerate separation witness on `introspectiveFrameModel`:
evidence (`□ ⊤`), knowledge (`K x_0`, not `□ x_0`), truth (`x_1`, not `K x_1`), and fallible
belief (`B x_2`, not `x_2`, not `K x_2`) are all pairwise distinct. -/
theorem modal_operators_strictly_separated :
    introspectiveFrameModel.Satisfies (.box .top) ∧
    introspectiveFrameModel.Satisfies (.know (.var 0)) ∧
    ¬ introspectiveFrameModel.Satisfies (.box (.var 0)) ∧
    introspectiveFrameModel.Satisfies (.var 1) ∧
    ¬ introspectiveFrameModel.Satisfies (.know (.var 1)) ∧
    introspectiveFrameModel.Satisfies (.bel (.var 2)) ∧
    ¬ introspectiveFrameModel.Satisfies (.var 2) ∧
    ¬ introspectiveFrameModel.Satisfies (.know (.var 2)) := by
  refine ⟨?_, introspective_non_collapse.2.2.1, introspective_non_collapse.2.2.2,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro _ h; exact h
  · change (0 : Fin 3) ∈ ({(0 : Fin 3)} : Set (Fin 3)); simp
  · intro hK
    have h1 : (1 : Fin 3) ∈ ({(0 : Fin 3)} : Set (Fin 3)) := hK.2
    simp at h1
  · change (1 : Fin 3) ∈ ({(1 : Fin 3)} : Set (Fin 3)); simp
  · intro h0
    change (0 : Fin 3) ∈ ({(1 : Fin 3)} : Set (Fin 3)) at h0
    simp at h0
  · intro hK
    have h0 : (0 : Fin 3) ∈ ({(1 : Fin 3)} : Set (Fin 3)) := hK.1
    simp at h0

end Papers.arxiv_2304_01283
